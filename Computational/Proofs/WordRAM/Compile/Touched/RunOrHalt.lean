/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.RestrictSupport  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompGen  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.GenOKCAt  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar: halt-aware region execution (`runInOrHalt`) and answer-restricted `Comp` contracts

Untrusted, strictly additive sidecar (`Compile/Touched/RunOrHalt.lean`).

`RamLib.Run.runIn` maps `RAMStep.halt out c'` inside a region to `pure none` so `AGuardOK` blocks
can signal rejected answers via `.halt` (e.g. `LenGuard.lenGuardBlk`'s `.halt d d` on oversize
answers, or early `.halt rZ rZ` guards rejecting non-fitting answers within `ansBudget`). On an
early `.halt` path inside a phase body, `ramRunWithin` / `ramRunPhase` halts cleanly with
`some (out, c_halt)`, so the linker requires `∀ a ∈ c_halt.touched, a < bankSize` on that path too.

This file introduces `runInOrHalt`, which distinguishes normal region exits (`Sum.inl c'`) from
internal `.halt` exits (`Sum.inr (out, c')`), parameterized over `Form1.RestrictSupport.supportWhere P`:

* **Exact projection (`runIn_eq_map_runInOrHalt`)**: `runIn = projInl <$> runInOrHalt`, immediately
  relating `some (.inl c')` to `some c' ∈ supportWhere P (runIn ...)` and ruling out `some (.inr _)`
  on any block whose `CodeSpec` model avoids `none` on `supportWhere P` (all `Expr`, `Templates/*`,
  `Inline/*`, `SampOK`, `SerFOK`, `DesFOK`, `DesFOKN` blocks — zero changes needed to `Basic.lean`,
  T2, or T3!).
* **Deadline monotonicity (`runInOrHalt_some_supportWhere_mono_T`)** and **sub-region factorization
  (`runInOrHalt_sub`)**, plus single-instruction control steps (`runInOrHalt_jump`,
  `runInOrHalt_branch`) and simple straight-line tails (`simple_blockExitsHaltTouchedWhere`).
* **Unconditional `ramRunWithin` split (`mem_ramRunWithin_split_runInOrHalt`)**: splits any halting
  phase execution across `[lo, hi)` without `NoInternalHalt` or `none ∉ support` hypotheses.
* **Answer-restricted `Comp` touched contracts**: `CompHaltTouchedWhere P`, `CompOKGHT P`,
  `GenOKCHT P`, `GenOKCFHT P`, `PrimOKCHT P`, `QueryCodeOKOnT P U`, `ExtOKCHT P`, and `ExtOKCAtHT P`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMStep RAMInstr RAMCond
  Fits wordsFor packBits ramStep ramInstrPreCost ramStepWithin ramRunWithin)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some obind_pure_none obind_congr
  mem_support_obind runIn runInK InR runIn_out runIn_step runIn_eq_ite runIn_sub runIn_some
  runIn_congr_prog ramStepWithin_congr ramRunWithin_succ ramRunWithin_zero
  mem_support_ramStep_of_ramStepWithin ramInstrPreCost_le_of_next)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt blockAt_append)
open Computational.Proofs.WordRAM.RamLib.Instr (adv goto goto_pc goto_time goto_data condHolds
  ramStep_jump ramStep_branch)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr
  FrameDiscipline exprFitsW wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll ramStep_simple)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec CompOKG CompOKG.mono_time CompOKG_ret)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode loopX foldrX)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC GenOKC)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere implWhere
  supportWhere_eq_support_simulateQ supportWhere_subset_support supportWhere_mono
  supportWhere_true mem_supportWhere_bind)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (GenOKCF)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimple isSimpleAll
  isSimpleAll_cons InstrTouchedBelow InstrsTouchedBelow execs_touchedBelow ramStep_simple_unsafe
  RunTouched BlockTouched BlockExitsTouched ExprTouched ExprOKT GenOKT)

/-! ## 1. `runInOrHalt` and its exact projection to `runIn` -/

/-- Outcome of `runInOrHalt`: `.inl c'` on normal region exit (`c'.pc ∉ [lo, hi)`), or
`.inr (out, c')` on an internal `.halt` instruction inside `[lo, hi)`. -/
abbrev HaltOrExit (r : Nat) : Type := RAMCfg r ⊕ (List Bool × RAMCfg r)

/-- Underlying exit/halt configuration of a `HaltOrExit`. -/
@[expose] def outCfg {r : Nat} : HaltOrExit r → RAMCfg r
  | .inl c' => c'
  | .inr (_, c') => c'

@[simp] theorem outCfg_inl {r : Nat} (c' : RAMCfg r) : outCfg (.inl c') = c' := rfl
@[simp] theorem outCfg_inr {r : Nat} (out : List Bool) (c' : RAMCfg r) :
    outCfg (.inr (out, c')) = c' := rfl

/-- Projection forgetting internal `.halt` outcomes (`Sum.inr _ ↦ none`), matching `runIn`. -/
@[expose] def projInl {r : Nat} : Option (HaltOrExit r) → Option (RAMCfg r)
  | some (.inl c') => some c'
  | _ => none

section SupportWhereHelpers

variable {ι : Type} {spec : OracleSpec ι} (P : ∀ q : spec.Domain, spec.Range q → Prop)

theorem mem_supportWhere_map {α β : Type} (f : α → β) (oa : OracleComp (unifSpec + spec) α)
    (y : β) :
    y ∈ supportWhere P (f <$> oa) ↔ ∃ x ∈ supportWhere P oa, f x = y := by
  simp only [supportWhere_eq_support_simulateQ, simulateQ_map, support_map, Set.mem_image]

theorem mem_supportWhere_obind {α β : Type} {x : OracleComp (unifSpec + spec) (Option α)}
    {g : α → OracleComp (unifSpec + spec) (Option β)} {b : β} :
    some b ∈ supportWhere P (obind x g) ↔
      ∃ a, some a ∈ supportWhere P x ∧ some b ∈ supportWhere P (g a) := by
  unfold obind
  rw [mem_supportWhere_bind]
  constructor
  · rintro ⟨o, ho, hb⟩
    cases o with
    | none => simp at hb
    | some a => exact ⟨a, ho, hb⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨some a, ha, hb⟩

end SupportWhereHelpers

section Core

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-- Run `p` from `c` while `pc ∈ [lo, hi)` and `time < T`:
* `some (.inl c')` once control leaves `[lo, hi)`;
* `some (.inr (out, c'))` if an instruction inside `[lo, hi)` halts within `T`;
* `none` on fault or exceeding/reaching deadline `T`. -/
@[expose] def runInOrHalt (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat)
    (c : RAMCfg r) : OracleComp (unifSpec + spec) (Option (HaltOrExit r)) :=
  if lo ≤ c.pc ∧ c.pc < hi then
    if c.time < T then
      ramStepWithin w M T p c >>= fun s => match s with
        | .next c' => if c.time < c'.time then runInOrHalt w M p lo hi T c' else pure none
        | .halt out c' => pure (some (.inr (out, c')))
        | .fault => pure none
    else pure none
  else pure (some (.inl c))
termination_by T - c.time
decreasing_by omega

/-- Continuation of `runInOrHalt` after one `ramStepWithin`. -/
@[expose] def runInOrHaltK (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat)
    (c : RAMCfg r) (s : RAMStep r) : OracleComp (unifSpec + spec) (Option (HaltOrExit r)) :=
  match s with
  | .next c' => if c.time < c'.time then runInOrHalt w M p lo hi T c' else pure none
  | .halt out c' => pure (some (.inr (out, c')))
  | .fault => pure none

theorem runInOrHalt_out (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat)
    (c : RAMCfg r) (h : ¬ InR lo hi c.pc) :
    runInOrHalt (spec := spec) w M p lo hi T c = pure (some (.inl c)) := by
  rw [runInOrHalt, ite_eq_right h]

theorem runInOrHalt_deadline (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat)
    (c : RAMCfg r) (h : InR lo hi c.pc) (hT : ¬ c.time < T) :
    runInOrHalt (spec := spec) w M p lo hi T c = pure none := by
  rw [runInOrHalt, ite_eq_left h, ite_eq_right hT]

theorem runInOrHalt_step (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat)
    (c : RAMCfg r) (h : InR lo hi c.pc) (hT : c.time < T) :
    runInOrHalt (spec := spec) w M p lo hi T c =
      ramStepWithin w M T p c >>= runInOrHaltK w M p lo hi T c := by
  rw [runInOrHalt, ite_eq_left h, ite_eq_left hT]
  rfl

theorem runInOrHalt_eq_ite (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat)
    (c : RAMCfg r) :
    runInOrHalt (spec := spec) w M p lo hi T c =
      if InR lo hi c.pc then
        (if c.time < T then ramStepWithin w M T p c >>= runInOrHaltK w M p lo hi T c
         else pure none)
      else pure (some (.inl c)) := by
  by_cases h : InR lo hi c.pc
  · by_cases hT : c.time < T
    · rw [runInOrHalt_step w M p lo hi T c h hT, ite_eq_left h, ite_eq_left hT]
    · rw [runInOrHalt_deadline w M p lo hi T c h hT, ite_eq_left h, ite_eq_right hT]
  · rw [runInOrHalt_out w M p lo hi T c h, ite_eq_right h]

/-- **Exact projection**: `runIn` is `projInl <$> runInOrHalt` at the `OracleComp` level. -/
theorem runIn_eq_map_runInOrHalt (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat) :
    ∀ c : RAMCfg r,
      runIn (spec := spec) w M p lo hi T c =
        projInl <$> runInOrHalt (spec := spec) w M p lo hi T c := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    rw [runIn_eq_ite, runInOrHalt_eq_ite]
    by_cases hR : InR lo hi c.pc
    · rw [ite_eq_left hR, ite_eq_left hR]
      by_cases hT : c.time < T
      · rw [ite_eq_left hT, ite_eq_left hT, map_bind]
        congr 1; funext s
        cases s with
        | next c₁ =>
          simp only [runInK, runInOrHaltK]
          by_cases ht : c.time < c₁.time
          · rw [ite_eq_left ht, ite_eq_left ht]
            exact ih (T - c₁.time) (by omega) c₁ rfl
          · rw [ite_eq_right ht, ite_eq_right ht]; simp [projInl]
        | halt out c₁ => simp [runInK, runInOrHaltK, projInl]
        | fault => simp [runInK, runInOrHaltK, projInl]
      · rw [ite_eq_right hT, ite_eq_right hT]; simp [projInl]
    · rw [ite_eq_right hR, ite_eq_right hR]; simp [projInl]

theorem mem_supportWhere_runInOrHalt_inl_iff
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat) (c c' : RAMCfg r) :
    some (.inl c') ∈ supportWhere P (runInOrHalt (spec := spec) w M p lo hi T c) ↔
      some c' ∈ supportWhere P (runIn (spec := spec) w M p lo hi T c) := by
  rw [runIn_eq_map_runInOrHalt, mem_supportWhere_map]
  constructor
  · intro h; exact ⟨some (.inl c'), h, rfl⟩
  · rintro ⟨o, ho, he⟩
    rcases o with _ | (c'' | _) <;> simp [projInl] at he
    cases he; exact ho

theorem mem_runInOrHalt_inl_iff (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat)
    (c c' : RAMCfg r) :
    some (.inl c') ∈ support (runInOrHalt (spec := spec) w M p lo hi T c) ↔
      some c' ∈ support (runIn (spec := spec) w M p lo hi T c) := by
  rw [← supportWhere_true (runInOrHalt w M p lo hi T c),
    ← supportWhere_true (runIn w M p lo hi T c)]
  exact mem_supportWhere_runInOrHalt_inl_iff _ w M p lo hi T c c'

theorem none_mem_supportWhere_runIn_of_inr
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat) (c : RAMCfg r)
    {oc : List Bool × RAMCfg r}
    (h : some (.inr oc) ∈ supportWhere P (runInOrHalt (spec := spec) w M p lo hi T c)) :
    none ∈ supportWhere P (runIn (spec := spec) w M p lo hi T c) := by
  rw [runIn_eq_map_runInOrHalt, mem_supportWhere_map]
  exact ⟨some (.inr oc), h, rfl⟩

theorem none_mem_runIn_of_inr (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat)
    (c : RAMCfg r) {oc : List Bool × RAMCfg r}
    (h : some (.inr oc) ∈ support (runInOrHalt (spec := spec) w M p lo hi T c)) :
    none ∈ support (runIn (spec := spec) w M p lo hi T c) := by
  rw [← supportWhere_true (runIn w M p lo hi T c)]
  exact none_mem_supportWhere_runIn_of_inr _ w M p lo hi T c
    (by rwa [supportWhere_true])

/-- Program congruence: `runInOrHalt` reads `p` only inside `[lo, hi)`. -/
theorem runInOrHalt_congr_prog (w : Nat) (M : RAMMacros) {p p' : RAMProgram r} {lo hi : Nat}
    (T : Nat) (hp : ∀ i, lo ≤ i → i < hi → p[i]? = p'[i]?) :
    ∀ c : RAMCfg r,
      runInOrHalt (spec := spec) w M p lo hi T c = runInOrHalt w M p' lo hi T c := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases hR : InR lo hi c.pc
    · by_cases hT : c.time < T
      · rw [runInOrHalt_step w M p lo hi T c hR hT, runInOrHalt_step w M p' lo hi T c hR hT,
          ramStepWithin_congr w M T (hp c.pc hR.1 hR.2)]
        congr 1; funext s
        cases s with
        | next c₁ =>
          simp only [runInOrHaltK]
          split_ifs with ht
          · exact ih (T - c₁.time) (by omega) c₁ rfl
          · rfl
        | halt _ _ => rfl
        | fault => rfl
      · rw [runInOrHalt_deadline w M p lo hi T c hR hT,
          runInOrHalt_deadline w M p' lo hi T c hR hT]
    · rw [runInOrHalt_out w M p lo hi T c hR, runInOrHalt_out w M p' lo hi T c hR]

/-- Raising `maxTime` preserves every non-faulting (`next` or `halt`) outcome of `ramStepWithin`
under `supportWhere P`. -/
theorem mem_supportWhere_ramStepWithin_mono_T
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : Nat) (M : RAMMacros) {T T' : Nat} (hTT' : T ≤ T') (p : RAMProgram r) (c : RAMCfg r)
    {s : RAMStep r} (hne : s ≠ .fault)
    (hs : s ∈ supportWhere P (ramStepWithin (spec := spec) w M T p c)) :
    s ∈ supportWhere P (ramStepWithin (spec := spec) w M T' p c) := by
  unfold ramStepWithin at hs ⊢
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hs; exact absurd hs hne
  · simp only [hp] at hs ⊢
    split_ifs at hs with hpre
    · obtain ⟨s0, hs0, hs1⟩ := (mem_supportWhere_bind P).1 hs
      have hpre' : c.time + ramInstrPreCost w M instr c.data.regs ≤ T' := by omega
      rw [ite_eq_left hpre']
      cases s0 with
      | next c₁ =>
        dsimp only at hs1
        split_ifs at hs1 with hc₁
        · simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff] at hs1
          cases hs1
          exact (mem_supportWhere_bind P).2
            ⟨.next c₁, hs0, by dsimp only; rw [ite_eq_left (by omega)]; simp⟩
        · simp at hs1; exact absurd hs1 hne
      | halt out c₁ =>
        dsimp only at hs1
        split_ifs at hs1 with hc₁
        · simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff] at hs1
          cases hs1
          exact (mem_supportWhere_bind P).2
            ⟨.halt out c₁, hs0, by dsimp only; rw [ite_eq_left (by omega)]; simp⟩
        · simp at hs1; exact absurd hs1 hne
      | fault => simp at hs1; exact absurd hs1 hne
    · simp at hs; exact absurd hs hne

/-- **Deadline monotonicity of `runInOrHalt` under `supportWhere P`**: every `some res`
(`.inl` exit OR `.inr` internal halt) reachable against deadline `T` is also reachable against
every `T' ≥ T`. -/
theorem runInOrHalt_some_supportWhere_mono_T
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi : Nat) {T T' : Nat} (hTT' : T ≤ T') :
    ∀ (c : RAMCfg r) (res : HaltOrExit r),
      some res ∈ supportWhere P (runInOrHalt (spec := spec) w M p lo hi T c) →
      some res ∈ supportWhere P (runInOrHalt (spec := spec) w M p lo hi T' c) := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro res hres
    rw [runInOrHalt_eq_ite] at hres
    split_ifs at hres with hR hT
    · obtain ⟨s, hs, hk⟩ := (mem_supportWhere_bind P).1 hres
      cases s with
      | next c₁ =>
        simp only [runInOrHaltK] at hk
        split_ifs at hk with ht
        · have hs' := mem_supportWhere_ramStepWithin_mono_T P w M hTT' p c (by simp) hs
          have hk' := ih (T - c₁.time) (by omega) c₁ rfl res hk
          rw [runInOrHalt_step w M p lo hi T' c hR (by omega)]
          exact (mem_supportWhere_bind P).2
            ⟨.next c₁, hs', by simp only [runInOrHaltK, ite_eq_left ht]; exact hk'⟩
        · simp at hk
      | halt out c₁ =>
        simp only [runInOrHaltK, Form1.RestrictSupport.supportWhere_pure,
          Set.mem_singleton_iff, Option.some.injEq] at hk
        cases hk
        have hs' := mem_supportWhere_ramStepWithin_mono_T P w M hTT' p c (by simp) hs
        rw [runInOrHalt_step w M p lo hi T' c hR (by omega)]
        exact (mem_supportWhere_bind P).2 ⟨.halt out c₁, hs', by simp [runInOrHaltK]⟩
      | fault => simp [runInOrHaltK] at hk
    · simp at hres
    · simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
        Option.some.injEq] at hres
      cases hres
      rw [runInOrHalt_out w M p lo hi T' c hR]
      simp

theorem runIn_some_supportWhere_mono_T
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi : Nat) {T T' : Nat} (hTT' : T ≤ T')
    (c c' : RAMCfg r)
    (hc' : some c' ∈ supportWhere P (runIn (spec := spec) w M p lo hi T c)) :
    some c' ∈ supportWhere P (runIn (spec := spec) w M p lo hi T' c) := by
  rw [← mem_supportWhere_runInOrHalt_inl_iff] at hc' ⊢
  exact runInOrHalt_some_supportWhere_mono_T P w M p lo hi hTT' c (.inl c') hc'

/-- **Sub-region factorization for `runInOrHalt`**: running `[lo, hi)` equals running
`[a, b) ⊆ [lo, hi)` first, propagating `.inr` halts immediately and continuing in `[lo, hi)` from
normal `.inl c₁` exits. -/
theorem runInOrHalt_sub (w : Nat) (M : RAMMacros) (p : RAMProgram r) {lo hi a b : Nat} (T : Nat)
    (hsub : lo ≤ a ∧ b ≤ hi) :
    ∀ c : RAMCfg r, runInOrHalt (spec := spec) w M p lo hi T c =
      obind (runInOrHalt w M p a b T c) (fun res => match res with
        | .inl c₁ => runInOrHalt w M p lo hi T c₁
        | .inr oc => pure (some (.inr oc))) := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases hab : InR a b c.pc
    · have hR : InR lo hi c.pc := ⟨by omega, by omega⟩
      by_cases hT : c.time < T
      · rw [runInOrHalt_step w M p lo hi T c hR hT, runInOrHalt_step w M p a b T c hab hT]
        unfold obind; rw [bind_assoc]
        congr 1; funext s
        cases s with
        | next c₁ =>
          simp only [runInOrHaltK]
          split_ifs with ht
          · exact ih (T - c₁.time) (by omega) c₁ rfl
          · simp
        | halt out c₁ => simp [runInOrHaltK]
        | fault => simp [runInOrHaltK]
      · rw [runInOrHalt_deadline w M p lo hi T c hR hT,
          runInOrHalt_deadline w M p a b T c hab hT]; simp
    · rw [runInOrHalt_out w M p a b T c hab]; simp

/-- Single-step `.jump` rewrite for `runInOrHalt`. -/
theorem runInOrHalt_jump (w : Nat) (M : RAMMacros) (p : RAMProgram r) {lo hi T : Nat}
    {c : RAMCfg r} {tgt : Nat} (hR : InR lo hi c.pc) (hT : c.time < T)
    (hp : p[c.pc]? = some (.jump tgt)) :
    runInOrHalt (spec := spec) w M p lo hi T c = runInOrHalt w M p lo hi T (goto c tgt) := by
  rw [runInOrHalt_step w M p lo hi T c hR hT]
  unfold ramStepWithin
  rw [hp]
  dsimp only
  have hpre : c.time + ramInstrPreCost w M (.jump tgt) c.data.regs ≤ T := by
    simp [ramInstrPreCost]; omega
  rw [ite_eq_left hpre, ramStep_jump w M p c tgt hp, pure_bind]
  dsimp only
  have hpost : (goto c tgt).time ≤ T := by simp [goto]; omega
  rw [ite_eq_left hpost, pure_bind]
  simp only [runInOrHaltK, goto_time, Nat.lt_succ_self, ite_true]

/-- Single-step `.branch` rewrite for `runInOrHalt`. -/
theorem runInOrHalt_branch (w : Nat) (M : RAMMacros) (p : RAMProgram r) {lo hi T : Nat}
    {c : RAMCfg r} {cnd : RAMCond r} {tgt : Nat} (hR : InR lo hi c.pc) (hT : c.time < T)
    (hp : p[c.pc]? = some (.branch cnd tgt)) :
    runInOrHalt (spec := spec) w M p lo hi T c =
      runInOrHalt w M p lo hi T (goto c (if condHolds c cnd then tgt else c.pc + 1)) := by
  rw [runInOrHalt_step w M p lo hi T c hR hT]
  unfold ramStepWithin
  rw [hp]
  dsimp only
  have hpre : c.time + ramInstrPreCost w M (.branch cnd tgt) c.data.regs ≤ T := by
    simp [ramInstrPreCost]; omega
  rw [ite_eq_left hpre, ramStep_branch w M p c cnd tgt hp, pure_bind]
  dsimp only
  have hpost : (goto c (if condHolds c cnd then tgt else c.pc + 1)).time ≤ T := by
    simp [goto]; omega
  rw [ite_eq_left hpost, pure_bind]
  simp only [runInOrHaltK, goto_time, Nat.lt_succ_self, ite_true]

/-- Simple straight-line tail for `runInOrHalt`: simple instructions never `.halt`, so any
`some res` outcome of `[lo, o' + fin.length)` from `c₁.pc = o'` (`lo ≤ o'`) has `SafeAll w fin c₁`
and `res = .inl (execs fin c₁)`. -/
theorem runInOrHalt_simple_tail (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo T : Nat) :
    ∀ (fin : List (RAMInstr r)) (o' : Nat) (c₁ : RAMCfg r) (res : HaltOrExit r),
      lo ≤ o' → c₁.pc = o' → BlockAt p o' fin → isSimpleAll fin = true →
      some res ∈ support (runInOrHalt (spec := spec) w M p lo (o' + fin.length) T c₁) →
      SafeAll w fin c₁ ∧ res = .inl (execs fin c₁)
  | [], o', c₁, res, _, hpc, _, _, hres => by
    simp only [List.length_nil, Nat.add_zero] at hres
    rw [runInOrHalt_out w M p lo o' T c₁ (by simp only [InR]; omega)] at hres
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hres
    exact ⟨trivial, hres⟩
  | i :: is, o', c₁, res, hlo, hpc, hb, hsimp, hres => by
    simp only [isSimpleAll_cons, Bool.and_eq_true] at hsimp
    have hi : p[c₁.pc]? = some i := by rw [hpc]; simpa using hb 0 (by simp)
    have hrest : BlockAt p (o' + 1) is := by
      intro k hk
      have := hb (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
    have hhi : o' + (i :: is).length = (o' + 1) + is.length := by simp; omega
    rw [runInOrHalt_eq_ite] at hres
    have hR : InR lo (o' + (i :: is).length) c₁.pc := by
      simp only [InR, List.length_cons]; omega
    rw [ite_eq_left hR] at hres
    split_ifs at hres with hT
    · by_cases hs : Safe w i c₁
      · have hst := ramStep_simple (spec := spec) w M p c₁ i hi hs
        unfold ramStepWithin at hres
        rw [hi] at hres
        dsimp only at hres
        split_ifs at hres with hpre
        · rw [hst, pure_bind] at hres
          dsimp only at hres
          split_ifs at hres with hpost
          · rw [pure_bind] at hres
            simp only [runInOrHaltK, Computational.Proofs.WordRAM.Compile.Prims.exec_time,
              Nat.lt_succ_self, ite_true] at hres
            rw [hhi] at hres
            obtain ⟨hs_rest, hres'⟩ := runInOrHalt_simple_tail w M p lo T is (o' + 1) (exec i c₁)
              res (by omega) (by simp [hpc]) hrest hsimp.2 hres
            exact ⟨⟨hs, hs_rest⟩, hres'⟩
          · simp [runInOrHaltK] at hres
        · simp [runInOrHaltK] at hres
      · have hfl := ramStep_simple_unsafe (spec := spec) w M p c₁ i hi hsimp.1 hs
        unfold ramStepWithin at hres
        rw [hi] at hres
        dsimp only at hres
        split_ifs at hres with hpre
        · rw [hfl, pure_bind] at hres
          simp [runInOrHaltK] at hres
        · simp [runInOrHaltK] at hres
    · simp at hres

/-! ## 2. Unconditional `ramRunWithin` split across `runInOrHalt` -/

theorem ramInstrPreCost_pos (w : Nat) (M : RAMMacros) (i : RAMInstr r) (regs : Fin r → Nat) :
    1 ≤ ramInstrPreCost w M i regs := by
  cases i <;> (simp [ramInstrPreCost]; try omega)

theorem ramStepWithin_ge_maxTime (w : Nat) (M : RAMMacros) (maxTime : Nat) (p : RAMProgram r)
    (c : RAMCfg r) (h : ¬ c.time < maxTime) :
    ramStepWithin (spec := spec) w M maxTime p c = pure .fault := by
  unfold ramStepWithin
  rcases p[c.pc]? with _ | instr
  · rfl
  · dsimp only
    have hp : ¬ c.time + ramInstrPreCost w M instr c.data.regs ≤ maxTime := by
      have := ramInstrPreCost_pos w M instr c.data.regs; omega
    rw [ite_eq_right hp]

/-- **Unconditional `ramRunWithin` split across `[lo, hi)`**: whenever `maxTime - c.time ≤ F`,
every `some (out, c_end) ∈ supportWhere P (ramRunWithin w M p maxTime F c)` either:
* halted inside `[lo, hi)` (`some (.inr (out, c_end)) ∈ supportWhere P (runInOrHalt ... maxTime c)`), or
* exited `[lo, hi)` normally at some `c'` with `maxTime - c'.time ≤ F'` and continued from `c'`. -/
theorem mem_ramRunWithin_split_runInOrHalt
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi maxTime : Nat) :
    ∀ (c : RAMCfg r) (F : Nat), maxTime - c.time ≤ F →
      ∀ {out : List Bool} {c_end : RAMCfg r},
        some (out, c_end) ∈ supportWhere P (ramRunWithin (spec := spec) w M p maxTime F c) →
        some (.inr (out, c_end)) ∈
            supportWhere P (runInOrHalt (spec := spec) w M p lo hi maxTime c) ∨
          ∃ c' F', maxTime - c'.time ≤ F' ∧
            some (.inl c') ∈ supportWhere P (runInOrHalt (spec := spec) w M p lo hi maxTime c) ∧
            some (out, c_end) ∈ supportWhere P (ramRunWithin (spec := spec) w M p maxTime F' c') := by
  intro c F
  induction F generalizing c with
  | zero =>
    intro _ _ _ hm
    rw [ramRunWithin_zero] at hm
    simp at hm
  | succ F' ih =>
    intro hF out c_end hm
    by_cases hR : InR lo hi c.pc
    · by_cases hT : c.time < maxTime
      · rw [ramRunWithin_succ] at hm
        obtain ⟨s, hs, hk⟩ := (mem_supportWhere_bind P).1 hm
        cases s with
        | next c₁ =>
          have hs_raw := supportWhere_subset_support P _ hs
          obtain ⟨hst, hc₁M⟩ := mem_support_ramStep_of_ramStepWithin w M maxTime p c c₁ hs_raw
          have hlt : c.time < c₁.time := by
            rcases hp : p[c.pc]? with _ | instr
            · simp [ramStep, hp] at hst
            · have hpre := ramInstrPreCost_le_of_next w M p hp hst
              have hpos := ramInstrPreCost_pos w M instr c.data.regs
              omega
          have hsub := ih c₁ (by omega) hk
          rcases hsub with hinr | ⟨c', F'', hF'', hinl, hcont⟩
          · left
            rw [runInOrHalt_step w M p lo hi maxTime c hR hT]
            exact (mem_supportWhere_bind P).2
              ⟨.next c₁, hs, by simp only [runInOrHaltK, ite_eq_left hlt]; exact hinr⟩
          · right
            refine ⟨c', F'', hF'', ?_, hcont⟩
            rw [runInOrHalt_step w M p lo hi maxTime c hR hT]
            exact (mem_supportWhere_bind P).2
              ⟨.next c₁, hs, by simp only [runInOrHaltK, ite_eq_left hlt]; exact hinl⟩
        | halt out₁ c₁ =>
          simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
            Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨rfl, rfl⟩ := hk
          left
          rw [runInOrHalt_step w M p lo hi maxTime c hR hT]
          exact (mem_supportWhere_bind P).2 ⟨.halt out c_end, hs, by simp [runInOrHaltK]⟩
        | fault => simp at hk
      · rw [ramRunWithin_succ, ramStepWithin_ge_maxTime w M maxTime p c hT, pure_bind] at hm
        simp at hm
    · right
      refine ⟨c, F' + 1, hF, ?_, hm⟩
      rw [runInOrHalt_out w M p lo hi maxTime c hR]
      simp

/-! ## 3. Halt-aware block touched contracts (`RunHaltTouchedWhere`, `BlockHaltTouchedWhere`) -/

/-- Answer-restricted halt-aware region touched contract: every `some res` outcome of
`runInOrHalt w M p lo hi Td c` (both `.inl` exit and `.inr` internal halt) satisfies
`TouchedBelow (B c) c (outCfg res)`. -/
@[expose] def RunHaltTouchedWhere
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi : Nat)
    (Pre : RAMCfg r → Prop) (B : RAMCfg r → Nat) : Prop :=
  ∀ (Td : Nat) (c : RAMCfg r) (res : HaltOrExit r), Pre c →
    some res ∈ supportWhere P (runInOrHalt (spec := spec) w M p lo hi Td c) →
    TouchedBelow (B c) c (outCfg res)

/-- Answer-restricted halt-aware block touched contract on `[o, o + len)` entered at `pc = o`. -/
abbrev BlockHaltTouchedWhere
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat)
    (Pre : RAMCfg r → Prop) (B : RAMCfg r → Nat) : Prop :=
  RunHaltTouchedWhere (spec := spec) P w M p o (o + len) (fun c => c.pc = o ∧ Pre c) B

/-- Halt-aware block contract additionally recording that every normal `.inl c'` exit lands at
`c'.pc = o + len`. -/
@[expose] def BlockExitsHaltTouchedWhere
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat)
    (Pre : RAMCfg r → Prop) (B : RAMCfg r → Nat) : Prop :=
  ∀ (Td : Nat) (c : RAMCfg r) (res : HaltOrExit r), c.pc = o → Pre c →
    some res ∈ supportWhere P (runInOrHalt (spec := spec) w M p o (o + len) Td c) →
    (∀ c', res = .inl c' → c'.pc = o + len) ∧ TouchedBelow (B c) c (outCfg res)

section HaltCombinators

variable {P P' : ∀ q : spec.Domain, spec.Range q → Prop}
  {w : Nat} {M : RAMMacros} {p : RAMProgram r}

theorem BlockExitsHaltTouchedWhere.toBlockHaltTouchedWhere {o len : Nat} {Pre : RAMCfg r → Prop}
    {B : RAMCfg r → Nat} (h : BlockExitsHaltTouchedWhere (spec := spec) P w M p o len Pre B) :
    BlockHaltTouchedWhere (spec := spec) P w M p o len Pre B :=
  fun Td c res hc hres => (h Td c res hc.1 hc.2 hres).2

theorem BlockExitsHaltTouchedWhere.mono {o len : Nat} {Pre₁ Pre₂ : RAMCfg r → Prop}
    {B₁ B₂ : RAMCfg r → Nat}
    (h : BlockExitsHaltTouchedWhere (spec := spec) P w M p o len Pre₁ B₁)
    (hPre : ∀ c, c.pc = o → Pre₂ c → Pre₁ c)
    (hB : ∀ c, c.pc = o → Pre₂ c → B₁ c ≤ B₂ c) :
    BlockExitsHaltTouchedWhere (spec := spec) P w M p o len Pre₂ B₂ := by
  intro Td c res hpc hc hres
  obtain ⟨hex, htch⟩ := h Td c res hpc (hPre c hpc hc) hres
  exact ⟨hex, htch.mono (hB c hpc hc)⟩

theorem BlockExitsHaltTouchedWhere.mono_P (hPP : ∀ q a, P' q a → P q a) {o len : Nat}
    {Pre : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : BlockExitsHaltTouchedWhere (spec := spec) P w M p o len Pre B) :
    BlockExitsHaltTouchedWhere (spec := spec) P' w M p o len Pre B :=
  fun Td c res hpc hc hres => h Td c res hpc hc (supportWhere_mono hPP _ hres)

theorem RunHaltTouchedWhere.mono {lo hi : Nat} {Pre₁ Pre₂ : RAMCfg r → Prop}
    {B₁ B₂ : RAMCfg r → Nat}
    (h : RunHaltTouchedWhere (spec := spec) P w M p lo hi Pre₁ B₁)
    (hPre : ∀ c, Pre₂ c → Pre₁ c) (hB : ∀ c, Pre₂ c → B₁ c ≤ B₂ c) :
    RunHaltTouchedWhere (spec := spec) P w M p lo hi Pre₂ B₂ :=
  fun Td c res hc hres => (h Td c res (hPre c hc) hres).mono (hB c hc)

theorem RunHaltTouchedWhere.mono_P (hPP : ∀ q a, P' q a → P q a) {lo hi : Nat}
    {Pre : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : RunHaltTouchedWhere (spec := spec) P w M p lo hi Pre B) :
    RunHaltTouchedWhere (spec := spec) P' w M p lo hi Pre B :=
  fun Td c res hc hres => h Td c res hc (supportWhere_mono hPP _ hres)

theorem BlockHaltTouchedWhere.mono {o len : Nat} {Pre₁ Pre₂ : RAMCfg r → Prop}
    {B₁ B₂ : RAMCfg r → Nat}
    (h : BlockHaltTouchedWhere (spec := spec) P w M p o len Pre₁ B₁)
    (hPre : ∀ c, c.pc = o → Pre₂ c → Pre₁ c)
    (hB : ∀ c, c.pc = o → Pre₂ c → B₁ c ≤ B₂ c) :
    BlockHaltTouchedWhere (spec := spec) P w M p o len Pre₂ B₂ :=
  RunHaltTouchedWhere.mono h (fun c hc => ⟨hc.1, hPre c hc.1 hc.2⟩)
    (fun c hc => hB c hc.1 hc.2)

theorem BlockHaltTouchedWhere.mono_P (hPP : ∀ q a, P' q a → P q a) {o len : Nat}
    {Pre : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : BlockHaltTouchedWhere (spec := spec) P w M p o len Pre B) :
    BlockHaltTouchedWhere (spec := spec) P' w M p o len Pre B :=
  RunHaltTouchedWhere.mono_P hPP h

/-- Any `BlockSpec` + `BlockHaltTouchedWhere` automatically gives `BlockExitsHaltTouchedWhere`
(normal `.inl c'` exits land in `support (f c)`, hence at `o + len`). -/
theorem BlockHaltTouchedWhere.toExitsOfSpec {o len t : Nat} {Pre Pre' : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    {B : RAMCfg r → Nat}
    (hSpec : BlockSpec (spec := spec) w M p o len Pre' Post t f)
    (hHT : BlockHaltTouchedWhere (spec := spec) P w M p o len Pre B)
    (hPre : ∀ c, c.pc = o → Pre c → Pre' c) :
    BlockExitsHaltTouchedWhere (spec := spec) P w M p o len Pre B := by
  intro Td c res hpc hc hres
  refine ⟨fun c' hr => ?_, hHT Td c res ⟨hpc, hc⟩ hres⟩
  subst hr
  have hc' : some c' ∈ support (runIn (spec := spec) w M p o (o + len) Td c) :=
    supportWhere_subset_support P _
      ((mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + len) Td c c').1 hres)
  have hc'' := Basic.runIn_some_mono_T w M p o (o + len) (le_max_left Td (c.time + t)) c c' hc'
  rw [hSpec.run c ⟨hpc, hPre c hpc hc⟩ _ (le_max_right Td (c.time + t))] at hc''
  exact (hSpec.post c ⟨hpc, hPre c hpc hc⟩ c' hc'').1.1

/-- **Automatic lift from `BlockTouched` + total `BlockSpec`**: if `none ∉ supportWhere P (f c)`,
`runInOrHalt` can never produce `some (.inr _)` at any deadline `Td`, so `BlockTouched` immediately
upgrades to `BlockExitsHaltTouchedWhere P`! -/
theorem blockExitsHaltTouchedWhere_of_blockTouched_total {o len t : Nat}
    {Pre Pre' : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    {B : RAMCfg r → Nat}
    (hSpec : BlockSpec (spec := spec) w M p o len Pre' Post t f)
    (hT : BlockTouched (spec := spec) w M p o len Pre B)
    (hPre : ∀ c, c.pc = o → Pre c → Pre' c ∧ none ∉ supportWhere P (f c)) :
    BlockExitsHaltTouchedWhere (spec := spec) P w M p o len Pre B := by
  intro Td c res hpc hc hres
  obtain ⟨hpre', hnn⟩ := hPre c hpc hc
  cases res with
  | inl c' =>
    have hc'_w := (mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + len) Td c c').1 hres
    have hc' := supportWhere_subset_support P _ hc'_w
    have hc'' := Basic.runIn_some_mono_T w M p o (o + len) (le_max_left Td (c.time + t)) c c' hc'
    rw [hSpec.run c ⟨hpc, hpre'⟩ _ (le_max_right Td (c.time + t))] at hc''
    exact ⟨fun _ h => by cases h; exact (hSpec.post c ⟨hpc, hpre'⟩ c' hc'').1.1,
      hT Td c c' ⟨hpc, hc⟩ hc'⟩
  | inr oc =>
    exfalso
    have hres' := runInOrHalt_some_supportWhere_mono_T P w M p o (o + len)
      (le_max_left Td (c.time + t)) c (.inr oc) hres
    have hnone := none_mem_supportWhere_runIn_of_inr P w M p o (o + len) _ c hres'
    rw [hSpec.run c ⟨hpc, hpre'⟩ _ (le_max_right Td (c.time + t))] at hnone
    exact hnn hnone

theorem blockHaltTouchedWhere_of_blockTouched_total {o len t : Nat}
    {Pre Pre' : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    {B : RAMCfg r → Nat}
    (hSpec : BlockSpec (spec := spec) w M p o len Pre' Post t f)
    (hT : BlockTouched (spec := spec) w M p o len Pre B)
    (hPre : ∀ c, c.pc = o → Pre c → Pre' c ∧ none ∉ supportWhere P (f c)) :
    BlockHaltTouchedWhere (spec := spec) P w M p o len Pre B :=
  (blockExitsHaltTouchedWhere_of_blockTouched_total hSpec hT hPre).toBlockHaltTouchedWhere

/-- **Deterministic `BlockSpec` + `BlockTouched` → `BlockExitsHaltTouchedWhere P`** (holds for
every `P` since `none ∉ support (pure (some (g c)))`). -/
theorem blockExitsHaltTouchedWhere_of_det {o len t : Nat} {Pre Pre' : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r} {B : RAMCfg r → Nat}
    (hSpec : BlockSpec (spec := spec) w M p o len Pre' Post t (fun c => pure (some (g c))))
    (hT : BlockTouched (spec := spec) w M p o len Pre B)
    (hPre : ∀ c, c.pc = o → Pre c → Pre' c) :
    BlockExitsHaltTouchedWhere (spec := spec) P w M p o len Pre B :=
  blockExitsHaltTouchedWhere_of_blockTouched_total hSpec hT
    (fun c hpc hc => ⟨hPre c hpc hc, by simp⟩)

/-- **Simple straight-line block → `BlockExitsHaltTouchedWhere P` (NO `SafeAll` or `BlockSpec`
proof needed!)**. -/
theorem simple_blockExitsHaltTouchedWhere {o : Nat} (is : List (RAMInstr r)) {Pre : RAMCfg r → Prop}
    {B : RAMCfg r → Nat} (hb : BlockAt p o is) (hsimp : isSimpleAll is = true)
    (htch : ∀ c, c.pc = o → Pre c → InstrsTouchedBelow (B c) is c) :
    BlockExitsHaltTouchedWhere (spec := spec) P w M p o is.length Pre B := by
  intro Td c res hpc hc hres
  obtain ⟨-, rfl⟩ := runInOrHalt_simple_tail w M p o Td is o c res le_rfl hpc hb hsimp
    (supportWhere_subset_support P _ hres)
  exact ⟨fun c' h => by cases h; simp [hpc], execs_touchedBelow (htch c hpc hc)⟩

theorem simple_blockHaltTouchedWhere {o : Nat} (is : List (RAMInstr r)) {Pre : RAMCfg r → Prop}
    {B : RAMCfg r → Nat} (hb : BlockAt p o is) (hsimp : isSimpleAll is = true)
    (htch : ∀ c, c.pc = o → Pre c → InstrsTouchedBelow (B c) is c) :
    BlockHaltTouchedWhere (spec := spec) P w M p o is.length Pre B :=
  (simple_blockExitsHaltTouchedWhere is hb hsimp htch).toBlockHaltTouchedWhere

/-- **Sequential composition of `BlockExitsHaltTouchedWhere`**: prefix `A` (`BlockSpec` +
`BlockHaltTouchedWhere`, which MAY `.halt` early!) followed by suffix `B`
(`BlockExitsHaltTouchedWhere`, which MAY ALSO `.halt` early!). Neither block needs `none ∉ support`. -/
theorem blockExitsHaltTouchedWhere_seq {o la lb tA : Nat} {PreA PreA' PreB : RAMCfg r → Prop}
    {PostA : RAMCfg r → RAMCfg r → Prop}
    {fA : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    {BA BB B : RAMCfg r → Nat}
    (hSA : BlockSpec (spec := spec) w M p o la PreA' PostA tA fA)
    (hTA : BlockHaltTouchedWhere (spec := spec) P w M p o la PreA BA)
    (hTB : BlockExitsHaltTouchedWhere (spec := spec) P w M p (o + la) lb PreB BB)
    (hPreA : ∀ c, c.pc = o → PreA c → PreA' c)
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hmid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la →
      some c₁ ∈ supportWhere P (fA c) → PostA c c₁ → PreB c₁ ∧ BB c₁ ≤ B c) :
    BlockExitsHaltTouchedWhere (spec := spec) P w M p o (la + lb) PreA B := by
  intro Td c res hpc hc hres
  rw [runInOrHalt_sub (spec := spec) w M p (a := o) (b := o + la) Td ⟨le_rfl, by omega⟩ c] at hres
  obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_obind P).1 hres
  have t1 := (hTA Td c r₁ ⟨hpc, hc⟩ hr₁).mono (hBA c hpc hc)
  cases r₁ with
  | inr oc =>
    simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
      Option.some.injEq] at hcont
    cases hcont
    exact ⟨fun _ h => (by cases h), t1⟩
  | inl c₁ =>
    dsimp only at hcont t1
    have hc₁_w := (mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + la) Td c c₁).1 hr₁
    have hc₁_f := runIn_some_supportWhere_mono_T P w M p o (o + la)
      (le_max_left Td (c.time + tA)) c c₁ hc₁_w
    rw [hSA.run c ⟨hpc, hPreA c hpc hc⟩ _ (le_max_right Td (c.time + tA))] at hc₁_f
    obtain ⟨⟨hpc₁, hpA⟩, -⟩ :=
      hSA.post c ⟨hpc, hPreA c hpc hc⟩ c₁ (supportWhere_subset_support P _ hc₁_f)
    obtain ⟨hpreB, hBB⟩ := hmid c c₁ hpc hc hpc₁ hc₁_f hpA
    rw [runInOrHalt_sub (spec := spec) w M p (a := o + la) (b := o + la + lb) Td
      ⟨by omega, by omega⟩ c₁] at hcont
    obtain ⟨r₂, hr₂, hcont₂⟩ := (mem_supportWhere_obind P).1 hcont
    obtain ⟨hex₂, t2⟩ := hTB Td c₁ r₂ hpc₁ hpreB hr₂
    cases r₂ with
    | inr oc =>
      simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
        Option.some.injEq] at hcont₂
      cases hcont₂
      exact ⟨fun _ h => (by cases h), t1.trans (t2.mono hBB)⟩
    | inl c₂ =>
      dsimp only at hcont₂ t2
      have hpc₂ := hex₂ c₂ rfl
      rw [runInOrHalt_out w M p o (o + (la + lb)) Td c₂ (by simp only [InR]; omega)] at hcont₂
      simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
        Option.some.injEq] at hcont₂
      cases hcont₂
      exact ⟨fun _ h => by cases h; omega, t1.trans (t2.mono hBB)⟩

theorem blockHaltTouchedWhere_seq {o la lb tA : Nat} {PreA PreA' PreB : RAMCfg r → Prop}
    {PostA : RAMCfg r → RAMCfg r → Prop}
    {fA : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    {BA BB B : RAMCfg r → Nat}
    (hSA : BlockSpec (spec := spec) w M p o la PreA' PostA tA fA)
    (hTA : BlockHaltTouchedWhere (spec := spec) P w M p o la PreA BA)
    (hTB : BlockExitsHaltTouchedWhere (spec := spec) P w M p (o + la) lb PreB BB)
    (hPreA : ∀ c, c.pc = o → PreA c → PreA' c)
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hmid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la →
      some c₁ ∈ supportWhere P (fA c) → PostA c c₁ → PreB c₁ ∧ BB c₁ ≤ B c) :
    BlockHaltTouchedWhere (spec := spec) P w M p o (la + lb) PreA B :=
  (blockExitsHaltTouchedWhere_seq hSA hTA hTB hPreA hBA hmid).toBlockHaltTouchedWhere

/-- **If-then-else combinator (`BlockExitsHaltTouchedWhere`)**: `.branch cnd (o + le + 2)` at `o`,
else arm `[o + 1, o + 1 + le)`, `.jump (o + (le + 2 + lt))` at `o + 1 + le`, then arm
`[o + le + 2, o + (le + 2 + lt))`. Handles internal `.halt` in either arm cleanly. -/
theorem blockExitsHaltTouchedWhere_ite {o le lt : Nat} (cnd : RAMCond r)
    {Pre PreT PreE : RAMCfg r → Prop} {BT BE B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hT : BlockExitsHaltTouchedWhere (spec := spec) P w M p (o + le + 2) lt PreT BT)
    (hE : BlockExitsHaltTouchedWhere (spec := spec) P w M p (o + 1) le PreE BE)
    (hPT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true →
      PreT (goto c (o + le + 2)) ∧ BT (goto c (o + le + 2)) ≤ B c)
    (hPE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false →
      PreE (goto c (o + 1)) ∧ BE (goto c (o + 1)) ≤ B c) :
    BlockExitsHaltTouchedWhere (spec := spec) P w M p o (le + 2 + lt) Pre B := by
  intro Td c res hpc hc hres
  have hR : InR o (o + (le + 2 + lt)) c.pc := by simp only [InR]; omega
  by_cases hTd : c.time < Td
  · have hbr' : p[c.pc]? = some (.branch cnd (o + le + 2)) := by rw [hpc]; exact hbr
    rw [runInOrHalt_branch w M p hR hTd hbr'] at hres
    cases hcnd : condHolds c cnd
    · simp only [hcnd, Bool.false_eq_true, ↓reduceIte, hpc] at hres
      obtain ⟨hpreE, hBE⟩ := hPE c hpc hc hcnd
      rw [runInOrHalt_sub (spec := spec) w M p (a := o + 1) (b := o + 1 + le) Td
        ⟨by omega, by omega⟩ _] at hres
      obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_obind P).1 hres
      obtain ⟨hex₁, t1⟩ := hE Td (goto c (o + 1)) r₁ rfl hpreE hr₁
      rw [Basic.TouchedBelow.goto_left] at t1
      cases r₁ with
      | inr oc =>
        simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
          Option.some.injEq] at hcont
        cases hcont
        exact ⟨fun _ h => (by cases h), t1.mono hBE⟩
      | inl c₁ =>
        dsimp only at hcont t1
        have hpc₁ := hex₁ c₁ rfl
        have hR₁ : InR o (o + (le + 2 + lt)) c₁.pc := by simp only [InR]; omega
        by_cases hTd₁ : c₁.time < Td
        · have hj' : p[c₁.pc]? = some (.jump (o + (le + 2 + lt))) := by rw [hpc₁]; exact hj
          rw [runInOrHalt_jump w M p hR₁ hTd₁ hj',
            runInOrHalt_out w M p o (o + (le + 2 + lt)) Td _
              (by simp only [InR, goto_pc]; omega)] at hcont
          simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
            Option.some.injEq] at hcont
          cases hcont
          exact ⟨fun _ h => (by cases h; rfl), (Basic.TouchedBelow.goto_right.2 t1).mono hBE⟩
        · rw [runInOrHalt_deadline w M p o (o + (le + 2 + lt)) Td c₁ hR₁ hTd₁] at hcont
          simp at hcont
    · simp only [hcnd, ↓reduceIte] at hres
      obtain ⟨hpreT, hBT⟩ := hPT c hpc hc hcnd
      have hhi : o + (le + 2 + lt) = (o + le + 2) + lt := by omega
      rw [hhi] at hres
      rw [runInOrHalt_sub (spec := spec) w M p (a := o + le + 2) (b := (o + le + 2) + lt) Td
        ⟨by omega, le_rfl⟩ _] at hres
      obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_obind P).1 hres
      obtain ⟨hex₁, t1⟩ := hT Td (goto c (o + le + 2)) r₁ rfl hpreT hr₁
      rw [Basic.TouchedBelow.goto_left] at t1
      cases r₁ with
      | inr oc =>
        simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
          Option.some.injEq] at hcont
        cases hcont
        exact ⟨fun _ h => (by cases h), t1.mono hBT⟩
      | inl c₁ =>
        dsimp only at hcont t1
        have hpc₁ := hex₁ c₁ rfl
        rw [runInOrHalt_out w M p o ((o + le + 2) + lt) Td c₁
          (by simp only [InR]; omega)] at hcont
        simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
          Option.some.injEq] at hcont
        cases hcont
        exact ⟨fun _ h => (by cases h; omega), t1.mono hBT⟩
  · rw [runInOrHalt_deadline w M p o (o + (le + 2 + lt)) Td c hR hTd] at hres
    simp at hres

/-- **Counted / guarded loop combinator (`BlockExitsHaltTouchedWhere`)**, matching
`CompLoop.JSpec_loop`: reuses an existing per-round `JSpec` (`hB_spec`) as a black box so zero loop
invariant preservation needs to be re-proved! -/
theorem blockExitsHaltTouchedWhere_loop {σ : Type} {o lb K : Nat} (cnd : RAMCond r)
    {Inv : Nat → σ → RAMCfg r → Prop} {s0 : RAMCfg r → σ} {tB : Nat → Nat}
    {FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))}
    {B : Nat}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hjmp : p[o + lb + 1]? = some (.jump o))
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (h0 : ∀ s c, Inv 0 s c → condHolds c cnd = true)
    (hB_spec : ∀ k s, JSpec (spec := spec) w M p (o + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false)
      (fun _ s' c' => Inv k s' c') (tB k) (FB s))
    (hB_tch : ∀ k s, BlockHaltTouchedWhere (spec := spec) P w M p (o + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false) (fun _ => B)) :
    BlockExitsHaltTouchedWhere (spec := spec) P w M p o (lb + 2)
      (fun c => Inv K (s0 c) c) (fun _ => B) := by
  suffices hcore : ∀ k (s : σ) (Td : Nat) (c : RAMCfg r) (res : HaltOrExit r),
      c.pc = o → Inv k s c →
      some res ∈ supportWhere P (runInOrHalt (spec := spec) w M p o (o + (lb + 2)) Td c) →
      (∀ c', res = .inl c' → c'.pc = o + (lb + 2)) ∧ TouchedBelow B c (outCfg res) by
    intro Td c res hpc hc hres
    exact hcore K (s0 c) Td c res hpc hc hres
  intro k
  induction k with
  | zero =>
    intro s Td c res hpc hI hres
    have hR : InR o (o + (lb + 2)) c.pc := by simp only [InR]; omega
    by_cases hTd : c.time < Td
    · have hbr' : p[c.pc]? = some (.branch cnd (o + lb + 2)) := by rw [hpc]; exact hbr
      rw [runInOrHalt_branch w M p hR hTd hbr', h0 s c hI] at hres
      simp only [↓reduceIte] at hres
      rw [runInOrHalt_out w M p o (o + (lb + 2)) Td _
        (by simp only [InR, goto_pc]; omega)] at hres
      simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
        Option.some.injEq] at hres
      cases hres
      exact ⟨fun _ h => (by cases h; simp [goto]; omega), Basic.TouchedBelow.goto_self B c _⟩
    · rw [runInOrHalt_deadline w M p o (o + (lb + 2)) Td c hR hTd] at hres
      simp at hres
  | succ k ih =>
    intro s Td c res hpc hI hres
    have hR : InR o (o + (lb + 2)) c.pc := by simp only [InR]; omega
    by_cases hTd : c.time < Td
    · have hbr' : p[c.pc]? = some (.branch cnd (o + lb + 2)) := by rw [hpc]; exact hbr
      rw [runInOrHalt_branch w M p hR hTd hbr'] at hres
      cases hcnd : condHolds c cnd
      · simp only [hcnd, Bool.false_eq_true, ↓reduceIte, hpc] at hres
        have hpre : Inv (k + 1) s (goto c (o + 1)) ∧
            condHolds (goto c (o + 1)) cnd = false :=
          ⟨hInvData _ _ c _ rfl hI, by cases cnd <;> exact hcnd⟩
        rw [runInOrHalt_sub (spec := spec) w M p (a := o + 1) (b := o + 1 + lb) Td
          ⟨by omega, by omega⟩ _] at hres
        obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_obind P).1 hres
        have t1 := hB_tch k s Td (goto c (o + 1)) r₁ ⟨rfl, hpre⟩ hr₁
        rw [Basic.TouchedBelow.goto_left] at t1
        cases r₁ with
        | inr oc =>
          simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
            Option.some.injEq] at hcont
          cases hcont
          exact ⟨fun _ h => (by cases h), t1⟩
        | inl c₁ =>
          dsimp only at hcont t1
          have hc₁_r : some c₁ ∈ support (runIn (spec := spec) w M p (o + 1) (o + 1 + lb) Td
              (goto c (o + 1))) :=
            supportWhere_subset_support P _
              ((mem_supportWhere_runInOrHalt_inl_iff P w M p (o + 1) (o + 1 + lb) Td _ c₁).1 hr₁)
          have hc₁_f := Basic.runIn_some_mono_T w M p (o + 1) (o + 1 + lb)
            (le_max_left Td ((goto c (o + 1)).time + tB k)) _ c₁ hc₁_r
          rw [(hB_spec k s).run _ rfl hpre _ (le_max_right _ _), support_map] at hc₁_f
          obtain ⟨o', ho', he⟩ := hc₁_f
          rcases o' with _ | ⟨s', c₁'⟩
          · cases he
          · have heq : c₁' = c₁ := Option.some.inj he; subst c₁'
            obtain ⟨hpc₁, -, hIk⟩ := (hB_spec k s).post _ rfl hpre s' c₁ ho'
            have hR₁ : InR o (o + (lb + 2)) c₁.pc := by simp only [InR]; omega
            by_cases hTd₁ : c₁.time < Td
            · have hj' : p[c₁.pc]? = some (.jump o) := by
                rw [show c₁.pc = o + lb + 1 by omega]; exact hjmp
              rw [runInOrHalt_jump w M p hR₁ hTd₁ hj'] at hcont
              obtain ⟨hex₂, t2⟩ := ih s' Td (goto c₁ o) res rfl
                (hInvData _ _ c₁ _ rfl hIk) hcont
              rw [Basic.TouchedBelow.goto_left] at t2
              exact ⟨hex₂, t1.trans t2⟩
            · rw [runInOrHalt_deadline w M p o (o + (lb + 2)) Td c₁ hR₁ hTd₁] at hcont
              simp at hcont
      · simp only [hcnd, ↓reduceIte] at hres
        rw [runInOrHalt_out w M p o (o + (lb + 2)) Td _
          (by simp only [InR, goto_pc]; omega)] at hres
        simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
          Option.some.injEq] at hres
        cases hres
        exact ⟨fun _ h => (by cases h; simp [goto]; omega), Basic.TouchedBelow.goto_self B c _⟩
    · rw [runInOrHalt_deadline w M p o (o + (lb + 2)) Td c hR hTd] at hres
      simp at hres

/-- **Shared-prefix counted loop combinator (`BlockExitsHaltTouchedWhere`)**, matching
`CompMapM.midLoop_core`. -/
theorem blockExitsHaltTouchedWhere_midLoop {σ : Type} {o lP lb K : Nat} (cnd : RAMCond r)
    {PreJ Inv : Nat → σ → RAMCfg r → Prop} {s0 : RAMCfg r → σ} {gP : RAMCfg r → RAMCfg r}
    {tB : Nat → Nat}
    {FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))}
    {B : Nat}
    (hP_spec : ∀ k s, BlockSpec (spec := spec) w M p o lP (PreJ k s)
      (fun c c' => c' = gP c ∧ Inv k s c') lP (fun c => pure (some (gP c))))
    (hP_tch : ∀ k s, BlockTouched (spec := spec) w M p o lP (PreJ k s) (fun _ => B))
    (hbr : p[o + lP]? = some (.branch cnd (o + (lP + lb + 2))))
    (hjmp : p[o + lP + 1 + lb]? = some (.jump o))
    (hPreData : ∀ k s c c', c.data = c'.data → PreJ k s c → PreJ k s c')
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (h0 : ∀ s c, Inv 0 s c → condHolds c cnd = true)
    (hcnd : ∀ k s c, Inv (k + 1) s c → condHolds c cnd = false)
    (hB_spec : ∀ k s, JSpec (spec := spec) w M p (o + lP + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false)
      (fun _ s' c' => PreJ k s' c') (tB k) (FB s))
    (hB_tch : ∀ k s, BlockHaltTouchedWhere (spec := spec) P w M p (o + lP + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false) (fun _ => B)) :
    BlockExitsHaltTouchedWhere (spec := spec) P w M p o (lP + lb + 2)
      (fun c => PreJ K (s0 c) c) (fun _ => B) := by
  suffices hcore : ∀ k (s : σ) (Td : Nat) (c : RAMCfg r) (res : HaltOrExit r),
      c.pc = o → PreJ k s c →
      some res ∈ supportWhere P (runInOrHalt (spec := spec) w M p o (o + (lP + lb + 2)) Td c) →
      (∀ c', res = .inl c' → c'.pc = o + (lP + lb + 2)) ∧ TouchedBelow B c (outCfg res) by
    intro Td c res hpc hc hres
    exact hcore K (s0 c) Td c res hpc hc hres
  intro k
  induction k with
  | zero =>
    intro s Td c res hpc hPre hres
    have hPT := blockExitsHaltTouchedWhere_of_det (P := P) (hP_spec 0 s) (hP_tch 0 s)
      (fun _ _ h => h)
    rw [runInOrHalt_sub (spec := spec) w M p (a := o) (b := o + lP) Td
      ⟨le_rfl, by omega⟩ c] at hres
    obtain ⟨rP, hrP, hcontP⟩ := (mem_supportWhere_obind P).1 hres
    obtain ⟨hexP, tP⟩ := hPT Td c rP hpc hPre hrP
    cases rP with
    | inr oc =>
      simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
        Option.some.injEq] at hcontP
      cases hcontP
      exact ⟨fun _ h => (by cases h), tP⟩
    | inl cP =>
      dsimp only at hcontP tP
      have hcP_r : some cP ∈ support (runIn (spec := spec) w M p o (o + lP) Td c) :=
        supportWhere_subset_support P _
          ((mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + lP) Td c cP).1 hrP)
      have hcP_f := Basic.runIn_some_mono_T w M p o (o + lP)
        (le_max_left Td (c.time + lP)) c cP hcP_r
      rw [(hP_spec 0 s).run c ⟨hpc, hPre⟩ _ (le_max_right _ _)] at hcP_f
      obtain ⟨⟨hpcP, -, hI⟩, -⟩ := (hP_spec 0 s).post c ⟨hpc, hPre⟩ cP hcP_f
      have hRP : InR o (o + (lP + lb + 2)) cP.pc := by simp only [InR]; omega
      by_cases hTdP : cP.time < Td
      · have hbr' : p[cP.pc]? = some (.branch cnd (o + (lP + lb + 2))) := by
          rw [hpcP]; exact hbr
        rw [runInOrHalt_branch w M p hRP hTdP hbr', h0 s cP hI] at hcontP
        simp only [↓reduceIte] at hcontP
        rw [runInOrHalt_out w M p o (o + (lP + lb + 2)) Td _
          (by simp only [InR, goto_pc]; omega)] at hcontP
        simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
          Option.some.injEq] at hcontP
        cases hcontP
        exact ⟨fun _ h => (by cases h; rfl), Basic.TouchedBelow.goto_right.2 tP⟩
      · rw [runInOrHalt_deadline w M p o (o + (lP + lb + 2)) Td cP hRP hTdP] at hcontP
        simp at hcontP
  | succ k ih =>
    intro s Td c res hpc hPre hres
    have hPT := blockExitsHaltTouchedWhere_of_det (P := P) (hP_spec (k + 1) s) (hP_tch (k + 1) s)
      (fun _ _ h => h)
    rw [runInOrHalt_sub (spec := spec) w M p (a := o) (b := o + lP) Td
      ⟨le_rfl, by omega⟩ c] at hres
    obtain ⟨rP, hrP, hcontP⟩ := (mem_supportWhere_obind P).1 hres
    obtain ⟨hexP, tP⟩ := hPT Td c rP hpc hPre hrP
    cases rP with
    | inr oc =>
      simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
        Option.some.injEq] at hcontP
      cases hcontP
      exact ⟨fun _ h => (by cases h), tP⟩
    | inl cP =>
      dsimp only at hcontP tP
      have hcP_r : some cP ∈ support (runIn (spec := spec) w M p o (o + lP) Td c) :=
        supportWhere_subset_support P _
          ((mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + lP) Td c cP).1 hrP)
      have hcP_f := Basic.runIn_some_mono_T w M p o (o + lP)
        (le_max_left Td (c.time + lP)) c cP hcP_r
      rw [(hP_spec (k + 1) s).run c ⟨hpc, hPre⟩ _ (le_max_right _ _)] at hcP_f
      obtain ⟨⟨hpcP, -, hI⟩, -⟩ := (hP_spec (k + 1) s).post c ⟨hpc, hPre⟩ cP hcP_f
      have hcf := hcnd k s cP hI
      have hRP : InR o (o + (lP + lb + 2)) cP.pc := by simp only [InR]; omega
      by_cases hTdP : cP.time < Td
      · have hbr' : p[cP.pc]? = some (.branch cnd (o + (lP + lb + 2))) := by
          rw [hpcP]; exact hbr
        rw [runInOrHalt_branch w M p hRP hTdP hbr', hcf] at hcontP
        simp only [Bool.false_eq_true, ↓reduceIte, hpcP] at hcontP
        have hpreB : Inv (k + 1) s (goto cP (o + lP + 1)) ∧
            condHolds (goto cP (o + lP + 1)) cnd = false :=
          ⟨hInvData _ _ cP _ rfl hI, by cases cnd <;> exact hcf⟩
        rw [runInOrHalt_sub (spec := spec) w M p (a := o + lP + 1) (b := o + lP + 1 + lb) Td
          ⟨by omega, by omega⟩ _] at hcontP
        obtain ⟨rB, hrB, hcontB⟩ := (mem_supportWhere_obind P).1 hcontP
        have tB1 := hB_tch k s Td (goto cP (o + lP + 1)) rB ⟨rfl, hpreB⟩ hrB
        rw [Basic.TouchedBelow.goto_left] at tB1
        cases rB with
        | inr oc =>
          simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
            Option.some.injEq] at hcontB
          cases hcontB
          exact ⟨fun _ h => (by cases h), tP.trans tB1⟩
        | inl c₁ =>
          dsimp only at hcontB tB1
          have hc₁_r : some c₁ ∈ support (runIn (spec := spec) w M p (o + lP + 1)
              (o + lP + 1 + lb) Td (goto cP (o + lP + 1))) :=
            supportWhere_subset_support P _
              ((mem_supportWhere_runInOrHalt_inl_iff P w M p (o + lP + 1) (o + lP + 1 + lb) Td
                _ c₁).1 hrB)
          have hc₁_f := Basic.runIn_some_mono_T w M p (o + lP + 1) (o + lP + 1 + lb)
            (le_max_left Td ((goto cP (o + lP + 1)).time + tB k)) _ c₁ hc₁_r
          rw [(hB_spec k s).run _ rfl hpreB _ (le_max_right _ _), support_map] at hc₁_f
          obtain ⟨o', ho', he⟩ := hc₁_f
          rcases o' with _ | ⟨s', c₁'⟩
          · cases he
          · have heq : c₁' = c₁ := Option.some.inj he; subst c₁'
            obtain ⟨hpc₁, -, hPreJk⟩ := (hB_spec k s).post _ rfl hpreB s' c₁ ho'
            have hR₁ : InR o (o + (lP + lb + 2)) c₁.pc := by simp only [InR]; omega
            by_cases hTd₁ : c₁.time < Td
            · have hj' : p[c₁.pc]? = some (.jump o) := by
                rw [show c₁.pc = o + lP + 1 + lb by omega]; exact hjmp
              rw [runInOrHalt_jump w M p hR₁ hTd₁ hj'] at hcontB
              obtain ⟨hex₂, t2⟩ := ih s' Td (goto c₁ o) res rfl
                (hPreData _ _ c₁ _ rfl hPreJk) hcontB
              rw [Basic.TouchedBelow.goto_left] at t2
              exact ⟨hex₂, (tP.trans tB1).trans t2⟩
            · rw [runInOrHalt_deadline w M p o (o + (lP + lb + 2)) Td c₁ hR₁ hTd₁] at hcontB
              simp at hcontB
      · rw [runInOrHalt_deadline w M p o (o + (lP + lb + 2)) Td cP hRP hTdP] at hcontP
        simp at hcontP

end HaltCombinators

end Core

/-! ## 4. Answer-restricted `Comp` touched contracts (`CompHaltTouchedWhere`, `GenOKCHT`, `GenOKCFHT`) -/

section CompHaltContracts

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Answer-restricted halt-aware computation block touched contract**: along `supportWhere P`,
every normal exit AND every internal `.halt` of `[o, o + len)` touches only addresses
`< c.data.regs regHp + time ρ`. -/
@[expose] def CompHaltTouchedWhere
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (p : RAMProgram numRegs) (o len : Nat)
    (cm : Comp O I Γ t) (offs : Slots) (dst room : Nat) (time : Env Γ → Nat) : Prop :=
  ∀ (ρ : Env Γ) (hb : Nat),
    BlockHaltTouchedWhere (spec := wireSpec I) P w M p o len
      (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ compFitsW w enc A cm ρ)
      (fun c => c.data.regs regHp + time ρ)

/-- Bundled `CompOKG` + `CompHaltTouchedWhere P` sharing the same `time` witness. -/
@[expose] def CompOKGHT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (p : RAMProgram numRegs) (o len : Nat)
    (cm : Comp O I Γ t) (offs : Slots) (dst room : Nat) (time : Env Γ → Nat) : Prop :=
  CompOKG w M enc A p o len cm offs dst room time ∧
  CompHaltTouchedWhere P w M enc A p o len cm offs dst room time

theorem CompHaltTouchedWhere.mono_time
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {p : RAMProgram numRegs} {Γ : List (Ty S)} {t : Ty S} {o len : Nat} {cm : Comp O I Γ t}
    {offs : Slots} {dst room : Nat} {time time' : Env Γ → Nat}
    (h : CompHaltTouchedWhere P w M enc A p o len cm offs dst room time)
    (ht : ∀ ρ, time ρ ≤ time' ρ) :
    CompHaltTouchedWhere P w M enc A p o len cm offs dst room time' := by
  intro ρ hb
  refine (h ρ hb).mono
    (fun c _ hc => ⟨FramePre.mono_head hc.1 (ht ρ), hc.2⟩)
    (fun c _ _ => by have := ht ρ; omega)

theorem CompHaltTouchedWhere.mono_P
    {P P' : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    (hPP : ∀ q a, P' q a → P q a)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {p : RAMProgram numRegs} {Γ : List (Ty S)} {t : Ty S} {o len : Nat} {cm : Comp O I Γ t}
    {offs : Slots} {dst room : Nat} {time : Env Γ → Nat}
    (h : CompHaltTouchedWhere P w M enc A p o len cm offs dst room time) :
    CompHaltTouchedWhere P' w M enc A p o len cm offs dst room time :=
  fun ρ hb => (h ρ hb).mono_P hPP

theorem CompOKGHT.mono_time
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {p : RAMProgram numRegs} {Γ : List (Ty S)} {t : Ty S} {o len : Nat} {cm : Comp O I Γ t}
    {offs : Slots} {dst room : Nat} {time time' : Env Γ → Nat}
    (h : CompOKGHT P w M enc A p o len cm offs dst room time) (ht : ∀ ρ, time ρ ≤ time' ρ) :
    CompOKGHT P w M enc A p o len cm offs dst room time' :=
  ⟨CompOKG.mono_time h.1 ht, CompHaltTouchedWhere.mono_time h.2 ht⟩

theorem CompOKGHT.mono_P
    {P P' : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    (hPP : ∀ q a, P' q a → P q a)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {p : RAMProgram numRegs} {Γ : List (Ty S)} {t : Ty S} {o len : Nat} {cm : Comp O I Γ t}
    {offs : Slots} {dst room : Nat} {time : Env Γ → Nat}
    (h : CompOKGHT P w M enc A p o len cm offs dst room time) :
    CompOKGHT P' w M enc A p o len cm offs dst room time :=
  ⟨h.1, CompHaltTouchedWhere.mono_P hPP h.2⟩

/-- `CompOKGHT` on `[o, o + len)` yields `BlockExitsHaltTouchedWhere P` at every `(ρ, hb)`. -/
theorem CompOKGHT.blockExits
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {p : RAMProgram numRegs} {Γ : List (Ty S)} {t : Ty S} {o len : Nat} {cm : Comp O I Γ t}
    {offs : Slots} {dst room : Nat} {time : Env Γ → Nat}
    (h : CompOKGHT P w M enc A p o len cm offs dst room time) (ρ : Env Γ) (hb : Nat) :
    BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p o len
      (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ compFitsW w enc A cm ρ)
      (fun c => c.data.regs regHp + time ρ) := by
  obtain ⟨F, -, hJ⟩ := h.1 ρ hb
  exact (h.2 ρ hb).toExitsOfSpec hJ.toBlockSpec (fun _ _ hc => hc)

/-- **`Comp.ret e` lifts automatically from `ExprOKT` (`Basic.lean`)** for every `P`! -/
theorem CompHaltTouchedWhere_ret
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {p : RAMProgram numRegs} {Γ : List (Ty S)} {t : Ty S} {o len : Nat}
    (e : Expr O Γ t) {offs : Slots} {dst room : Nat} {time : Env Γ → Nat}
    (h : ExprOKT w M enc p o len e offs dst room time) :
    CompHaltTouchedWhere P w M enc A p o len (Comp.ret e : Comp O I Γ t) offs dst room time := by
  intro ρ hb
  obtain ⟨g, hg⟩ := h.1 ρ hb (spec := wireSpec I)
  exact (blockExitsHaltTouchedWhere_of_det hg (h.2 ρ hb (spec := wireSpec I))
    (fun _ _ hc => hc)).toBlockHaltTouchedWhere

theorem CompOKGHT_ret
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {p : RAMProgram numRegs} {Γ : List (Ty S)} {t : Ty S} {o len : Nat}
    (e : Expr O Γ t) {offs : Slots} {dst room : Nat} {time : Env Γ → Nat}
    (h : ExprOKT w M enc p o len e offs dst room time) :
    CompOKGHT P w M enc A p o len (Comp.ret e : Comp O I Γ t) offs dst room time :=
  ⟨CompOKG_ret e h.1, CompHaltTouchedWhere_ret P e h⟩

/-- Congruence of `CompOKGHT` under equal `wireEval` and `compFitsW` transfer. -/
theorem CompOKGHT.congr
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {p : RAMProgram numRegs} {Γ : List (Ty S)} {t : Ty S} {o len : Nat}
    {cm₁ cm₂ : Comp O I Γ t} {offs : Slots} {dst room : Nat} {time : Env Γ → Nat}
    (h : CompOKGHT P w M enc A p o len cm₁ offs dst room time)
    (hW : ∀ ρ, wireEval cm₁ ρ = wireEval cm₂ ρ)
    (hfit : ∀ ρ, Interface.EnvFitsW w enc ρ → compFitsW w enc A cm₂ ρ → compFitsW w enc A cm₁ ρ) :
    CompOKGHT P w M enc A p o len cm₂ offs dst room time := by
  refine ⟨CompGen.CompOKG.congr h.1 hW hfit, fun ρ hb => ?_⟩
  refine (h.2 ρ hb).mono (fun c _ hc => ⟨hc.1, hfit ρ hc.1.2.2.2.2.2.2 hc.2⟩) (fun _ _ _ => le_rfl)

/-- Halt-aware touched-only computation generator witness with arbitrary bound `F : Env Γ → Nat`. -/
@[expose] def GenCFHaltTouchedWhere
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : Nat) (F : Env Γ → Nat)
    (cm : Comp O I Γ t) : Prop :=
  ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ F ρ) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → CompHaltTouchedWhere P w M enc A p o len cm offs dst room time

/-- **Bundled halt-aware computation generator with arbitrary time bound `F`** (covers both static
`B * cm.cost + X ρ` and per-kind input-specialized `B * costAtS cm ρ + X ρ`). -/
@[expose] def GenOKCFHT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : Nat) (F : Env Γ → Nat)
    (cm : Comp O I Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ F ρ) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → CompOKGHT P w M enc A p o len cm offs dst room time

/-- **Bundled halt-aware computation generator** (`GenOKC` + `CompHaltTouchedWhere P`). -/
abbrev GenOKCHT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : Nat)
    (X : Env Γ → Nat) (cm : Comp O I Γ t) : Prop :=
  GenOKCFHT P w M enc A g len req (fun ρ => B * cm.cost + X ρ) cm

/-- Halt-aware touched-only computation generator witness for `B * cm.cost + X ρ`. -/
abbrev GenCHaltTouchedWhere
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : Nat)
    (X : Env Γ → Nat) (cm : Comp O I Γ t) : Prop :=
  GenCFHaltTouchedWhere P w M enc A g len req (fun ρ => B * cm.cost + X ρ) cm

theorem GenOKCFHT.toGenOKCF
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat} {F : Env Γ → Nat}
    {cm : Comp O I Γ t} (h : GenOKCFHT P w M enc A g len req F cm) :
    GenOKCF w M enc A g len req F cm := by
  obtain ⟨hl, time, hb, ok⟩ := h
  exact ⟨hl, time, hb, fun p offs dst room o hr hblk => (ok p offs dst room o hr hblk).1⟩

theorem GenOKCHT.toGenOKC
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {B : Nat} {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat} {X : Env Γ → Nat}
    {cm : Comp O I Γ t} (h : GenOKCHT P w M enc A B g len req X cm) :
    GenOKC w M enc A B g len req X cm :=
  h.toGenOKCF

theorem GenOKCFHT.mono
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat} {F F' : Env Γ → Nat}
    {cm : Comp O I Γ t} (h : GenOKCFHT P w M enc A g len req F cm) (hF : ∀ ρ, F ρ ≤ F' ρ) :
    GenOKCFHT P w M enc A g len req F' cm := by
  obtain ⟨hl, time, hb, ok⟩ := h
  exact ⟨hl, time, fun ρ => (hb ρ).trans (hF ρ), ok⟩

theorem GenOKCFHT.mono_P
    {P P' : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    (hPP : ∀ q a, P' q a → P q a)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat} {F : Env Γ → Nat}
    {cm : Comp O I Γ t} (h : GenOKCFHT P w M enc A g len req F cm) :
    GenOKCFHT P' w M enc A g len req F cm := by
  obtain ⟨hl, time, hb, ok⟩ := h
  exact ⟨hl, time, hb, fun p offs dst room o hr hblk => (ok p offs dst room o hr hblk).mono_P hPP⟩

theorem GenOKCHT.mono_X
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {B : Nat} {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat} {X X' : Env Γ → Nat}
    {cm : Comp O I Γ t} (h : GenOKCHT P w M enc A B g len req X cm) (hX : ∀ ρ, X ρ ≤ X' ρ) :
    GenOKCHT P w M enc A B g len req X' cm :=
  GenOKCFHT.mono h (fun ρ => by have := hX ρ; omega)

/-- **Black-box upgrade for `GenOKCF` → `GenOKCFHT`**: combine any existing `GenOKCF` theorem with
a `GenCFHaltTouchedWhere` proof via `max time₁ time₂`. -/
theorem GenOKCFHT.of_genOKCF
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat} {F : Env Γ → Nat}
    {cm : Comp O I Γ t}
    (hOK : GenOKCF w M enc A g len req F cm)
    (hT : GenCFHaltTouchedWhere P w M enc A g len req F cm) :
    GenOKCFHT P w M enc A g len req F cm := by
  obtain ⟨hlen, t₁, hb₁, ok₁⟩ := hOK
  obtain ⟨t₂, hb₂, ok₂⟩ := hT
  refine ⟨hlen, fun ρ => max (t₁ ρ) (t₂ ρ), fun ρ => max_le (hb₁ ρ) (hb₂ ρ), ?_⟩
  intro p offs dst room o hr hblk
  exact ⟨CompOKG.mono_time (ok₁ p offs dst room o hr hblk) (fun _ => le_max_left _ _),
    CompHaltTouchedWhere.mono_time (ok₂ p offs dst room o hr hblk) (fun _ => le_max_right _ _)⟩

/-- **Black-box upgrade for `GenOKC` → `GenOKCHT`**. -/
theorem GenOKCHT.of_genOKC
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {B : Nat} {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat} {X : Env Γ → Nat}
    {cm : Comp O I Γ t}
    (hOK : GenOKC w M enc A B g len req X cm)
    (hT : GenCHaltTouchedWhere P w M enc A B g len req X cm) :
    GenOKCHT P w M enc A B g len req X cm :=
  GenOKCFHT.of_genOKCF hOK hT

/-- **`Comp.ret e` generator (`GenOKT → GenOKCFHT P`)** for every `P`. -/
theorem genCFHT_ret
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {B : Nat} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {ge : Gen} {le re : Nat}
    {Xe : Env Γ → Nat} (hE : GenOKT w M enc B ge le re Xe e) :
    GenOKCHT P w M enc A B ge le re Xe (Comp.ret e : Comp O I Γ t) := by
  obtain ⟨hl, time, hb, ok⟩ := hE
  refine ⟨hl, time, fun ρ => by have := hb ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega, ?_⟩
  intro p offs dst room o hr hblk
  exact CompOKGHT_ret P e (ok p offs dst room o hr hblk)

/-- Halt-aware primitive block contract (`PrimOKC` + `CompHaltTouchedWhere P`). -/
@[expose] def PrimOKCHT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (g : Gen) (len req : Nat) {d u : Ty S} (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u)
    (Y : d.denote → Nat) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∀ Δ : List (Ty S), ∃ time : Env (d :: Δ) → Nat, (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → CompOKGHT P w M enc A p o len (cmP Δ) offs dst room time

theorem PrimOKCHT.toPrimOKC
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {g : Gen} {len req : Nat} {d u : Ty S} {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u}
    {Y : d.denote → Nat} (h : PrimOKCHT P w M enc A g len req cmP Y) :
    PrimOKC w M enc A g len req cmP Y :=
  ⟨h.1, fun Δ =>
    let ⟨time, hb, ok⟩ := h.2 Δ
    ⟨time, hb, fun p offs dst room o hr hblk => (ok p offs dst room o hr hblk).1⟩⟩

theorem PrimOKCHT.mono_time
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {g : Gen} {len req : Nat} {d u : Ty S} {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u}
    {Y Y' : d.denote → Nat} (h : PrimOKCHT P w M enc A g len req cmP Y)
    (hY : ∀ x, Y x ≤ Y' x) :
    PrimOKCHT P w M enc A g len req cmP Y' :=
  ⟨h.1, fun Δ =>
    let ⟨time, hb, ok⟩ := h.2 Δ
    ⟨time, fun x ρ => (hb x ρ).trans (hY x), ok⟩⟩

theorem PrimOKCHT.mono_P
    {P P' : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    (hPP : ∀ q a, P' q a → P q a)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {g : Gen} {len req : Nat} {d u : Ty S} {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u}
    {Y : d.denote → Nat} (h : PrimOKCHT P w M enc A g len req cmP Y) :
    PrimOKCHT P' w M enc A g len req cmP Y :=
  ⟨h.1, fun Δ =>
    let ⟨time, hb, ok⟩ := h.2 Δ
    ⟨time, hb, fun p offs dst room o hr hblk => (ok p offs dst room o hr hblk).mono_P hPP⟩⟩

/-- **Black-box upgrade for `PrimOKC` → `PrimOKCHT P`**. -/
theorem PrimOKCHT.of_primOKC
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {g : Gen} {len req : Nat} {d u : Ty S} {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u}
    {Y : d.denote → Nat}
    (hOK : PrimOKC w M enc A g len req cmP Y)
    (hT : ∀ Δ : List (Ty S), ∃ time : Env (d :: Δ) → Nat, (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
      ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
        BlockAt p o (g offs dst o) →
        CompHaltTouchedWhere P w M enc A p o len (cmP Δ) offs dst room time) :
    PrimOKCHT P w M enc A g len req cmP Y := by
  refine ⟨hOK.1, fun Δ => ?_⟩
  obtain ⟨t₁, hb₁, ok₁⟩ := hOK.2 Δ
  obtain ⟨t₂, hb₂, ok₂⟩ := hT Δ
  refine ⟨fun ρ => max (t₁ ρ) (t₂ ρ), fun x ρ => max_le (hb₁ x ρ) (hb₂ x ρ), ?_⟩
  intro p offs dst room o hr hblk
  exact ⟨CompOKG.mono_time (ok₁ p offs dst room o hr hblk) (fun _ => le_max_left _ _),
    CompHaltTouchedWhere.mono_time (ok₂ p offs dst room o hr hblk) (fun _ => le_max_right _ _)⟩

/-- Tag-relativized halt-aware query hypothesis (`QueryCodeOKOn` + `PrimOKCHT P` on `U`). -/
@[expose] def QueryCodeOKOnHT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (U : I.Tag → Prop) (qc : QueryCode I) : Prop :=
  ∀ g, U g → PrimOKCHT (O := O) P w M enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x)

theorem QueryCodeOKOnHT.toQueryCodeOKOn
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {B : Nat} {U : I.Tag → Prop} {qc : QueryCode I}
    (h : QueryCodeOKOnHT (O := O) P w M enc A B U qc) :
    CompCompileOn.QueryCodeOKOn (O := O) w M enc A B U qc :=
  fun g hg => (h g hg).toPrimOKC

/-- Halt-aware `ExtOKC` (`GenOKT` / `GenOKCHT P` on every hole, with `query_ok` relativized to `U`). -/
structure ExtOKCHaltOn
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (U : I.Tag → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (E : ExtCode O) (EC : ExtCodeC O I) : Prop where
  ite_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) (c d : Comp O I Γ t) (gb : Gen)
    (lb rb : Nat) (Xb : Env Γ → Nat) (gc : Gen) (lc rc : Nat) (Xc : Env Γ → Nat) (gd : Gen)
    (ld rd : Nat) (Xd : Env Γ → Nat),
    GenOKT w M enc B gb lb rb Xb b → GenOKCHT P w M enc A B gc lc rc Xc c →
    GenOKCHT P w M enc A B gd ld rd Xd d →
    GenOKCHT P w M enc A B (EC.ite gb lb gc lc gd ld) (EC.iteLen lb lc ld) (EC.iteReq rb rc rd)
      (fun ρ => Xb ρ + if b.eval ρ then Xc ρ else Xd ρ) (Comp.ite b c d)
  caseOpt_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u)
    (s : Comp O I (t :: Γ) u) (ge : Gen) (le re : Nat) (Xe : Env Γ → Nat) (gn : Gen) (ln rn : Nat)
    (Xn : Env Γ → Nat) (gs : Gen) (ls rs : Nat) (Xs : Env (t :: Γ) → Nat),
    GenOKT w M enc B ge le re Xe e → GenOKCHT P w M enc A B gn ln rn Xn n →
    GenOKCHT P w M enc A B gs ls rs Xs s →
    GenOKCHT P w M enc A B (EC.caseOpt ge le gn ln gs ls) (EC.caseOptLen le ln ls)
      (EC.caseOptReq re rn rs)
      (fun ρ => Xe ρ + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ)))
      (Comp.caseOpt e n s)
  caseSum_ok : ∀ {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) (ge : Gen) (le re : Nat)
    (Xe : Env Γ → Nat) (gl : Gen) (ll rl : Nat) (Xl : Env (t :: Γ) → Nat) (gr : Gen) (lr rr : Nat)
    (Xr : Env (u :: Γ) → Nat),
    GenOKT w M enc B ge le re Xe e → GenOKCHT P w M enc A B gl ll rl Xl l →
    GenOKCHT P w M enc A B gr lr rr Xr r →
    GenOKCHT P w M enc A B (EC.caseSum ge le gl ll gr lr) (EC.caseSumLen le ll lr)
      (EC.caseSumReq re rl rr)
      (fun ρ => Xe ρ + Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ))
      (Comp.caseSum e l r)
  sample_ok : ∀ {Γ : List (Ty S)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) (ge : Gen)
    (le re : Nat) (Xe : Env Γ → Nat),
    GenOKT w M enc B ge le re Xe e →
    GenOKCHT P w M enc A B (EC.sample s ge le) (EC.sampleLen s le) (EC.sampleReq s re)
      (fun ρ => Xe ρ + EC.sampX s (e.eval ρ)) (Comp.sample s e)
  query_ok : ∀ {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) (ge : Gen)
    (le re : Nat) (Xe : Env Γ → Nat), U g →
    GenOKT w M enc B ge le re Xe e →
    GenOKCHT P w M enc A B (EC.query g ge le) (EC.queryLen g le) (EC.queryReq g re)
      (fun ρ => Xe ρ + EC.queryX g (e.eval ρ)) (Comp.query g e)
  iter_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) (ge : Gen) (le re : Nat) (Xe : Env Γ → Nat) (gb : Gen)
    (lb rb : Nat) (Xb : Env (t :: Γ) → Nat) (Y : Env Γ → Nat),
    GenOKT w M enc B ge le re Xe e → GenOKCHT P w M enc A B gb lb rb Xb body →
    (∀ ρ, ∀ k < n, ∀ a ∈ gsupp I A
      (ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
      Xb (.cons a ρ) ≤ Y ρ) →
    GenOKCHT P w M enc A B (EC.iter n ge le gb lb) (EC.iterLen n le lb) (EC.iterReq n re rb)
      (fun ρ => Xe ρ + n * Y ρ) (Comp.iter n e body)
  findM_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gp : Gen)
    (lp rp : Nat) (Xp : Env (t :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKCHT P w M enc A B gp lp rp Xp p →
    GenOKCHT P w M enc A B (EC.findM K gl ll gp lp) (EC.findMLen K ll lp) (EC.findMReq K rl rp)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) (Comp.findM K l p)
  anyM_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gp : Gen)
    (lp rp : Nat) (Xp : Env (t :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKCHT P w M enc A B gp lp rp Xp p →
    GenOKCHT P w M enc A B (EC.anyM K gl ll gp lp) (EC.anyMLen K ll lp) (EC.anyMReq K rl rp)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) (Comp.anyM K l p)
  mapM_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gf : Gen)
    (lf rf : Nat) (Xf : Env (t :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKCHT P w M enc A B gf lf rf Xf f →
    GenOKCHT P w M enc A B (EC.mapM K gl ll gf lf) (EC.mapMLen K ll lf) (EC.mapMReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Comp.mapM K l f)
  consumeFirstM_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t) (gl : Gen) (ll rl : Nat)
    (Xl : Env Γ → Nat) (gp : Gen) (lp rp : Nat) (Xp : Env (t :: Γ) → Nat) (gm : Gen)
    (lm rm : Nat) (Xm : Env (t :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKCHT P w M enc A B gp lp rp Xp p →
    GenOKT w M enc B gm lm rm Xm mk →
    GenOKCHT P w M enc A B (EC.consumeFirstM K gl ll gp lp gm lm) (EC.consumeFirstMLen K ll lp lm)
      (EC.consumeFirstMReq K rl rp rm)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + Xm (.cons x ρ)))
      (Comp.consumeFirstM K l p mk)
  foldM_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat)
    (gz : Gen) (lz rz : Nat) (Xz : Env Γ → Nat) (gf : Gen) (lf rf : Nat)
    (Xf : Env (t :: u :: Γ) → Nat) (Y : Env Γ → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKT w M enc B gz lz rz Xz z →
    GenOKCHT P w M enc A B gf lf rf Xf f →
    (∀ ρ, ∀ k < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ)
        ((l.eval ρ).take k)), Xf (.cons x (.cons acc ρ)) ≤ Y ρ) →
    GenOKCHT P w M enc A B (EC.foldM K gl ll gz lz gf lf) (EC.foldMLen K ll lz lf)
      (EC.foldMReq K rl rz rf) (fun ρ => Xl ρ + Xz ρ + K * Y ρ) (Comp.foldM K l z f)

abbrev ExtOKCHT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (E : ExtCode O) (EC : ExtCodeC O I) : Prop :=
  ExtOKCHaltOn P (fun _ => True) w M enc A B E EC

/-- Halt-aware branch holes of `EC` in arbitrary time-bound (`GenOKCFHT P`) form, mirroring
`Form1.GenOKCAt.ExtOKCAt`. -/
structure ExtOKCAtHT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (EC : ExtCodeC O I) : Prop where
  ite_okF : ∀ {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) (c d : Comp O I Γ t) (gb : Gen)
    (lb rb : Nat) (Xb : Env Γ → Nat) (gc : Gen) (lc rc : Nat) (Fc : Env Γ → Nat) (gd : Gen)
    (ld rd : Nat) (Fd : Env Γ → Nat),
    GenOKT w M enc B gb lb rb Xb b → GenOKCFHT P w M enc A gc lc rc Fc c →
    GenOKCFHT P w M enc A gd ld rd Fd d →
    GenOKCFHT P w M enc A (EC.ite gb lb gc lc gd ld) (EC.iteLen lb lc ld) (EC.iteReq rb rc rd)
      (fun ρ => B * b.cost + Xb ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B) (Comp.ite b c d)
  caseOpt_okF : ∀ {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u)
    (s : Comp O I (t :: Γ) u) (ge : Gen) (le re : Nat) (Xe : Env Γ → Nat) (gn : Gen) (ln rn : Nat)
    (Fn : Env Γ → Nat) (gs : Gen) (ls rs : Nat) (Fs : Env (t :: Γ) → Nat),
    GenOKT w M enc B ge le re Xe e → GenOKCFHT P w M enc A gn ln rn Fn n →
    GenOKCFHT P w M enc A gs ls rs Fs s →
    GenOKCFHT P w M enc A (EC.caseOpt ge le gn ln gs ls) (EC.caseOptLen le ln ls)
      (EC.caseOptReq re rn rs)
      (fun ρ => B * e.cost + Xe ρ + Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + B)
      (Comp.caseOpt e n s)
  caseSum_okF : ∀ {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) (ge : Gen) (le re : Nat)
    (Xe : Env Γ → Nat) (gl : Gen) (ll rl : Nat) (Fl : Env (t :: Γ) → Nat) (gr : Gen) (lr rr : Nat)
    (Fr : Env (u :: Γ) → Nat),
    GenOKT w M enc B ge le re Xe e → GenOKCFHT P w M enc A gl ll rl Fl l →
    GenOKCFHT P w M enc A gr lr rr Fr r →
    GenOKCFHT P w M enc A (EC.caseSum ge le gl ll gr lr) (EC.caseSumLen le ll lr)
      (EC.caseSumReq re rl rr)
      (fun ρ => B * e.cost + Xe ρ +
        Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + B)
      (Comp.caseSum e l r)

end CompHaltContracts

end Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
