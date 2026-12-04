/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM

/-!
# RamLib.Run: fuel algebra and region execution for the word RAM

**Not trusted.** Program-logic foundations for `MainSecurity.ramStep` / `MainSecurity.ramRun`.

* `obind`: option-bind in `OracleComp`, the sequencing operator of block semantics.
* `ramRun_succ`, `ramRun_mono`, `ramRun_add_halt`: fuel algebra for `ramRun`.
* `runIn w M p lo hi T c`: run `p` from `c` while `pc ∈ [lo, hi)`, with an absolute *time deadline*
  `T` (not a step count). Returns `some c'` with `c'.pc ∉ [lo, hi)` when control leaves the region,
  `none` on fault, halt inside the region, or deadline. A deadline in absolute time (rather than
  step fuel) makes composition fuel-free: a sub-block and its continuation run against the *same*
  `T`, so no leftover-fuel bookkeeping appears in composition lemmas (`runIn_sub`).
* `ramRun_runIn`: the bridge back to `ramRun`: if no run of the region returns `none`, `ramRun`
  with enough fuel factors through `runIn` and a continuation.
* `runIn_congr_prog`: region execution depends only on the instructions in `[lo, hi)`.

No lemma here case-splits on the instruction set; only `ramStep_congr` touches `ramStep`, and only
through `p[c.pc]?`.
-/

public section

namespace Computational.Proofs.WordRAM.RamLib.Run

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMStep RAMInstr ramStep ramRun
  ramInstrPreCost ramStepWithin ramRunWithin)

set_option autoImplicit false

/-! ## Option-bind -/

/-- Option-bind in `OracleComp`: `none` propagates. -/
@[expose] def obind {ι : Type} {spec : OracleSpec ι} {α β : Type} (x : OracleComp spec (Option α))
    (g : α → OracleComp spec (Option β)) : OracleComp spec (Option β) :=
  x >>= fun o => match o with
    | none => pure none
    | some a => g a

section obind
variable {ι : Type} {spec : OracleSpec ι} {α β γ : Type}

@[simp] theorem obind_pure_some (a : α) (g : α → OracleComp spec (Option β)) :
    obind (pure (some a)) g = g a := by simp [obind]

@[simp] theorem obind_pure_none (g : α → OracleComp spec (Option β)) :
    obind (pure none) g = pure none := by simp [obind]

@[simp] theorem obind_some (x : OracleComp spec (Option α)) :
    obind x (fun a => pure (some a)) = x := by
  unfold obind
  conv_rhs => rw [← bind_pure x]
  congr 1; funext o; cases o <;> rfl

theorem obind_assoc (x : OracleComp spec (Option α)) (g : α → OracleComp spec (Option β))
    (h : β → OracleComp spec (Option γ)) :
    obind (obind x g) h = obind x (fun a => obind (g a) h) := by
  unfold obind; simp only [bind_assoc]
  congr 1; funext o; cases o <;> simp

theorem obind_congr (x : OracleComp spec (Option α)) {g g' : α → OracleComp spec (Option β)}
    (h : ∀ a, some a ∈ support x → g a = g' a) : obind x g = obind x g' := by
  unfold obind
  refine bind_congr_of_forall_mem_support x ?_
  intro o ho; cases o with
  | none => rfl
  | some a => exact h a ho

theorem mem_support_obind {x : OracleComp spec (Option α)} {g : α → OracleComp spec (Option β)}
    {b : β} (hb : some b ∈ support (obind x g)) : ∃ a, some a ∈ support x ∧ some b ∈ support (g a) := by
  unfold obind at hb
  obtain ⟨o, ho, hb⟩ := (mem_support_bind_iff _ _ _).1 hb
  cases o with
  | none => simp at hb
  | some a => exact ⟨a, ho, hb⟩

theorem none_mem_support_obind {x : OracleComp spec (Option α)}
    {g : α → OracleComp spec (Option β)} :
    none ∈ support (obind x g) ↔ none ∈ support x ∨ ∃ a, some a ∈ support x ∧ none ∈ support (g a) := by
  unfold obind
  rw [mem_support_bind_iff]
  constructor
  · rintro ⟨o, ho, hn⟩
    cases o with
    | none => exact Or.inl ho
    | some a => exact Or.inr ⟨a, ho, hn⟩
  · rintro (h | ⟨a, ha, hn⟩)
    · exact ⟨none, h, by simp⟩
    · exact ⟨some a, ha, hn⟩

end obind

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-! ## Fuel algebra for `ramRun` -/

/-- One step of `ramRun`. -/
theorem ramRun_succ (w : Nat) (M : RAMMacros) (p : RAMProgram r) (n : Nat) (c : RAMCfg r) :
    ramRun (spec := spec) w M p (n + 1) c = ramStep w M p c >>= fun s => match s with
      | .next c' => ramRun w M p n c'
      | .halt out c' => pure (some (out, c'))
      | .fault => pure none := rfl

@[simp] theorem ramRun_zero (w : Nat) (M : RAMMacros) (p : RAMProgram r) (c : RAMCfg r) :
    ramRun (spec := spec) w M p 0 c = pure none := rfl

/-- **Fuel monotonicity.** If no run with fuel `n` ends in `none` (fault or out of fuel), more
fuel computes the same distribution. -/
theorem ramRun_mono (w : Nat) (M : RAMMacros) (p : RAMProgram r) :
    ∀ (n m : Nat) (c : RAMCfg r), n ≤ m →
      none ∉ support (ramRun (spec := spec) w M p n c) →
      ramRun (spec := spec) w M p m c = ramRun w M p n c := by
  intro n
  induction n with
  | zero => intro m c _ h; simp at h
  | succ n ih =>
    intro m c hnm h
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [ramRun_succ, ramRun_succ]
    refine bind_congr_of_forall_mem_support _ ?_
    intro s hs
    cases s with
    | next c' =>
      refine ih m c' (by omega) ?_
      intro hc; apply h; rw [ramRun_succ, mem_support_bind_iff]; exact ⟨_, hs, hc⟩
    | halt out c' => rfl
    | fault => rfl

/-- Halting is preserved by more fuel, in support form. -/
theorem ramRun_add (w : Nat) (M : RAMMacros) (p : RAMProgram r) (n k : Nat) (c : RAMCfg r)
    (h : none ∉ support (ramRun (spec := spec) w M p n c)) :
    ramRun (spec := spec) w M p (n + k) c = ramRun w M p n c :=
  ramRun_mono w M p n (n + k) c (by omega) h

/-! ## `ramStep` and `ramStepWithin` depend only on the current instruction -/

/-- `ramStep` reads the program only at `pc`. -/
theorem ramStep_congr (w : Nat) (M : RAMMacros) {p p' : RAMProgram r} {c : RAMCfg r}
    (h : p[c.pc]? = p'[c.pc]?) : ramStep (spec := spec) w M p c = ramStep w M p' c := by
  unfold ramStep; rw [h]

/-- `ramStepWithin` reads the program only at `pc`. -/
theorem ramStepWithin_congr (w : Nat) (M : RAMMacros) (maxTime : Nat) {p p' : RAMProgram r}
    {c : RAMCfg r} (h : p[c.pc]? = p'[c.pc]?) :
    ramStepWithin (spec := spec) w M maxTime p c = ramStepWithin w M maxTime p' c := by
  unfold ramStepWithin; rw [h, ramStep_congr w M h]

/-- One step of `ramRunWithin`. -/
theorem ramRunWithin_succ (w : Nat) (M : RAMMacros) (p : RAMProgram r) (maxTime n : Nat)
    (c : RAMCfg r) :
    ramRunWithin (spec := spec) w M p maxTime (n + 1) c =
      ramStepWithin w M maxTime p c >>= fun s => match s with
        | .next c' => ramRunWithin w M p maxTime n c'
        | .halt out c' => pure (some (out, c'))
        | .fault => pure none := rfl

@[simp] theorem ramRunWithin_zero (w : Nat) (M : RAMMacros) (p : RAMProgram r) (maxTime : Nat)
    (c : RAMCfg r) :
    ramRunWithin (spec := spec) w M p maxTime 0 c = pure none := rfl

/-- Any `.next c'` outcome of `ramStepWithin` is also a `.next c'` outcome of `ramStep` and meets
`maxTime`. -/
theorem mem_support_ramStep_of_ramStepWithin (w : Nat) (M : RAMMacros) (maxTime : Nat)
    (p : RAMProgram r) (c c' : RAMCfg r)
    (hs : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w M maxTime p c)) :
    RAMStep.next c' ∈ support (ramStep (spec := spec) w M p c) ∧ c'.time ≤ maxTime := by
  unfold ramStepWithin at hs
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hs
  · simp only [hp] at hs
    split_ifs at hs with hpre
    · obtain ⟨s, hs0, hs1⟩ := (mem_support_bind_iff _ _ _).1 hs
      cases s with
      | next c₁ =>
        dsimp only at hs1
        split_ifs at hs1 with hc₁
        · simp at hs1; cases hs1; exact ⟨hs0, hc₁⟩
        · simp at hs1
      | halt _ _ => dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
      | fault => simp at hs1
    · simp at hs

/-- `ramStepWithin` equals `ramStep` whenever the pre-cost and every reachable `.next` / `.halt`
post-time stay within `maxTime`. -/
theorem ramStepWithin_eq_ramStep (w : Nat) (M : RAMMacros) (maxTime : Nat)
    (p : RAMProgram r) (c : RAMCfg r)
    (hpre : ∀ instr, p[c.pc]? = some instr → c.time + ramInstrPreCost w M instr c.data.regs ≤ maxTime)
    (hpost : ∀ s ∈ support (ramStep (spec := spec) w M p c),
      (∀ c', s = .next c' → c'.time ≤ maxTime) ∧
      (∀ out c', s = .halt out c' → c'.time ≤ maxTime)) :
    ramStepWithin (spec := spec) w M maxTime p c = ramStep w M p c := by
  unfold ramStepWithin
  rcases hp : p[c.pc]? with _ | instr
  · simp [ramStep, hp]
  · simp only [hpre instr hp, ite_true]
    conv_rhs => rw [← bind_pure (ramStep (spec := spec) w M p c)]
    refine bind_congr_of_forall_mem_support _ fun s hs => ?_
    obtain ⟨hn, hh⟩ := hpost s hs
    cases s with
    | next c' => dsimp only; rw [ite_eq_left (hn c' rfl)]
    | halt out c' => dsimp only; rw [ite_eq_left (hh out c' rfl)]
    | fault => rfl

/-- Every `.next c'` step of `ramStep` charges at least `ramInstrPreCost`. -/
theorem ramInstrPreCost_le_of_next (w : Nat) (M : RAMMacros) (p : RAMProgram r)
    {c c' : RAMCfg r} {instr : RAMInstr r} (hp : p[c.pc]? = some instr)
    (hs : RAMStep.next c' ∈ support (ramStep (spec := spec) w M p c)) :
    c.time + ramInstrPreCost w M instr c.data.regs ≤ c'.time := by
  unfold ramStep at hs
  rw [hp] at hs
  cases instr with
  | const d v => dsimp only at hs; split_ifs at hs <;> simp_all [ramInstrPreCost]
  | copy d s => dsimp only at hs; simp_all [ramInstrPreCost]
  | bin f d i j => dsimp only at hs; split_ifs at hs <;> simp_all [ramInstrPreCost]
  | load d a => dsimp only at hs; simp_all [ramInstrPreCost]
  | store a s => dsimp only at hs; simp_all [ramInstrPreCost]
  | jump t => dsimp only at hs; simp_all [ramInstrPreCost]
  | branch cnd t => dsimp only at hs; simp_all [ramInstrPreCost]
  | rand d s =>
    dsimp only at hs
    obtain ⟨v, -, hv⟩ := (mem_support_bind_iff _ _ _).1 hs
    split_ifs at hv <;> simp_all [ramInstrPreCost]
  | query ptr len out outLen =>
    dsimp only at hs
    split_ifs at hs
    · split at hs
      · simp at hs
      · obtain ⟨ans, -, hans⟩ := (mem_support_bind_iff _ _ _).1 hs
        split_ifs at hans
        · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hans
          subst hans; simp [ramInstrPreCost]; omega
        · simp at hans
    · simp at hs
  | «macro» id ptr len out outLen =>
    dsimp only at hs
    split_ifs at hs
    · obtain ⟨ob, -, hob⟩ := (mem_support_bind_iff _ _ _).1 hs
      rcases ob with _ | bits
      · simp at hob
      · dsimp only at hob
        split_ifs at hob
        · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hob
          subst hob; simp [ramInstrPreCost]; omega
        · simp at hob
    · simp at hs
  | halt ptr len =>
    dsimp only at hs
    split_ifs at hs <;> simp at hs

/-! ## Region execution with an absolute time deadline -/

/-- Run `p` from `c` while `pc ∈ [lo, hi)` and `time < T` (guarded per-step by `T`). `some c'` once
`c'.pc ∉ [lo, hi)`; `none` on fault, halt, a non-advancing step (impossible, kept so termination is
structural on `T - time`) or exceeding/reaching the deadline `T` inside the region. -/
@[expose] def runIn (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat) (c : RAMCfg r) :
    OracleComp (unifSpec + spec) (Option (RAMCfg r)) :=
  if lo ≤ c.pc ∧ c.pc < hi then
    if c.time < T then
      ramStepWithin w M T p c >>= fun s => match s with
        | .next c' => if c.time < c'.time then runIn w M p lo hi T c' else pure none
        | _ => pure none
    else pure none
  else pure (some c)
termination_by T - c.time
decreasing_by omega

/-- `pc` in `[lo, hi)` (decidable conjunction, the guard of `runIn`). -/
abbrev InR (lo hi pc : Nat) : Prop := lo ≤ pc ∧ pc < hi

/-- The continuation of `runIn` after one step. -/
@[expose] def runInK (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat) (c : RAMCfg r) (s : RAMStep r) :
    OracleComp (unifSpec + spec) (Option (RAMCfg r)) :=
  match s with
  | .next c' => if c.time < c'.time then runIn w M p lo hi T c' else pure none
  | _ => pure none

theorem runIn_out (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat) (c : RAMCfg r)
    (h : ¬ InR lo hi c.pc) : runIn (spec := spec) w M p lo hi T c = pure (some c) := by
  rw [runIn, ite_eq_right h]

theorem runIn_deadline (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat) (c : RAMCfg r)
    (h : InR lo hi c.pc) (hT : ¬ c.time < T) : runIn (spec := spec) w M p lo hi T c = pure none := by
  rw [runIn, ite_eq_left h, ite_eq_right hT]

theorem runIn_step (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat) (c : RAMCfg r)
    (h : InR lo hi c.pc) (hT : c.time < T) :
    runIn (spec := spec) w M p lo hi T c = ramStepWithin w M T p c >>= runInK w M p lo hi T c := by
  rw [runIn, ite_eq_left h, ite_eq_left hT]
  rfl

theorem runIn_eq_ite (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat) (c : RAMCfg r) :
    runIn (spec := spec) w M p lo hi T c =
      if InR lo hi c.pc then
        (if c.time < T then ramStepWithin w M T p c >>= runInK w M p lo hi T c else pure none)
      else pure (some c) := by
  by_cases h : InR lo hi c.pc
  · by_cases hT : c.time < T
    · rw [runIn_step w M p lo hi T c h hT, ite_eq_left h, ite_eq_left hT]
    · rw [runIn_deadline w M p lo hi T c h hT, ite_eq_left h, ite_eq_right hT]
  · rw [runIn_out w M p lo hi T c h, ite_eq_right h]

/-- Every exit of `runIn` is outside the region and no earlier than the start. -/
theorem runIn_some (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T : Nat) :
    ∀ (c c' : RAMCfg r), some c' ∈ support (runIn (spec := spec) w M p lo hi T c) →
      ¬ InR lo hi c'.pc ∧ c.time ≤ c'.time := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hc'
    rw [runIn_eq_ite] at hc'
    split_ifs at hc' with hR hT
    · obtain ⟨s, -, hs⟩ := (mem_support_bind_iff _ _ _).1 hc'
      cases s with
      | next c₁ =>
        simp only [runInK] at hs
        split_ifs at hs with ht
        · obtain ⟨h1, h2⟩ := ih (T - c₁.time) (by omega) c₁ rfl c' hs
          exact ⟨h1, by omega⟩
        · simp at hs
      | halt _ _ => simp [runInK] at hs
      | fault => simp [runInK] at hs
    · simp at hc'
    · simp at hc'; subst hc'; exact ⟨hR, le_rfl⟩

/-- **Sub-region factorization.** Running region `[lo, hi)` equals running the sub-region
`[a, b) ⊆ [lo, hi)` first and then continuing in `[lo, hi)`, against the same deadline. -/
theorem runIn_sub (w : Nat) (M : RAMMacros) (p : RAMProgram r) {lo hi a b : Nat} (T : Nat)
    (hsub : lo ≤ a ∧ b ≤ hi) :
    ∀ c : RAMCfg r, runIn (spec := spec) w M p lo hi T c =
      obind (runIn w M p a b T c) (runIn w M p lo hi T) := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases hab : InR a b c.pc
    · have hR : InR lo hi c.pc := ⟨by omega, by omega⟩
      by_cases hT : c.time < T
      · rw [runIn_step w M p lo hi T c hR hT, runIn_step w M p a b T c hab hT]
        unfold obind; rw [bind_assoc]
        congr 1; funext s
        cases s with
        | next c₁ =>
          simp only [runInK]
          split_ifs with ht
          · exact ih (T - c₁.time) (by omega) c₁ rfl
          · simp
        | halt _ _ => simp [runInK]
        | fault => simp [runInK]
      · rw [runIn_deadline w M p lo hi T c hR hT, runIn_deadline w M p a b T c hab hT]; simp
    · rw [runIn_out w M p a b T c hab]; simp

/-- **Program congruence.** Region execution depends only on the instructions in `[lo, hi)`. -/
theorem runIn_congr_prog (w : Nat) (M : RAMMacros) {p p' : RAMProgram r} {lo hi : Nat} (T : Nat)
    (hp : ∀ i, lo ≤ i → i < hi → p[i]? = p'[i]?) :
    ∀ c : RAMCfg r, runIn (spec := spec) w M p lo hi T c = runIn w M p' lo hi T c := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases hR : InR lo hi c.pc
    · by_cases hT : c.time < T
      · rw [runIn_step w M p lo hi T c hR hT, runIn_step w M p' lo hi T c hR hT,
          ramStepWithin_congr w M T (hp c.pc hR.1 hR.2)]
        congr 1; funext s
        cases s with
        | next c₁ =>
          simp only [runInK]
          split_ifs with ht
          · exact ih (T - c₁.time) (by omega) c₁ rfl
          · rfl
        | halt _ _ => rfl
        | fault => rfl
      · rw [runIn_deadline w M p lo hi T c hR hT, runIn_deadline w M p' lo hi T c hR hT]
    · rw [runIn_out w M p lo hi T c hR, runIn_out w M p' lo hi T c hR]

/-! ## Bridge to `ramRunWithin` -/

/-- **Bridge.** If no run of region `[lo, hi)` from `c` with deadline `T ≤ maxTime` returns `none`,
and from every exit configuration `ramRunWithin` with `maxTime` and fuel `≥ K` computes `g c'`,
then `ramRunWithin` from `c` with fuel `≥ (T - c.time) + K` computes `runIn` followed by `g`
(both observed through `φ`). -/
theorem ramRunWithin_runIn (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T maxTime K : Nat)
    (hmax : T ≤ maxTime) {β : Type}
    (φ : Option (List Bool × RAMCfg r) → Option β)
    (g : RAMCfg r → OracleComp (unifSpec + spec) (Option β)) :
    ∀ (c : RAMCfg r) (F : Nat), T - c.time + K ≤ F →
      none ∉ support (runIn (spec := spec) w M p lo hi T c) →
      (∀ c', some c' ∈ support (runIn (spec := spec) w M p lo hi T c) →
        ∀ F', K ≤ F' → φ <$> ramRunWithin (spec := spec) w M p maxTime F' c' = g c') →
      φ <$> ramRunWithin (spec := spec) w M p maxTime F c =
        obind (runIn w M p lo hi T c) g := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro F hF hnn hg
    by_cases hR : InR lo hi c.pc
    · by_cases hT : c.time < T
      · obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
        have hstep := runIn_step (spec := spec) w M p lo hi T c hR hT
        rw [hstep] at hnn hg
        rw [ramRunWithin_succ, hstep]
        unfold obind ramStepWithin at *
        rcases hp : p[c.pc]? with _ | instr
        · exfalso; apply hnn; simp [hp, runInK]
        · simp only [hp] at hnn hg ⊢
          by_cases hpT : c.time + ramInstrPreCost w M instr c.data.regs ≤ T
          · have hpM : c.time + ramInstrPreCost w M instr c.data.regs ≤ maxTime := by omega
            simp only [hpT, hpM, ite_true, bind_assoc, map_bind] at hnn hg ⊢
            refine bind_congr_of_forall_mem_support _ fun s hs => ?_
            cases s with
            | next c₁ =>
              by_cases hc₁T : c₁.time ≤ T
              · have hc₁M : c₁.time ≤ maxTime := by omega
                simp only [hc₁T, hc₁M, ite_true, pure_bind, runInK]
                have hnn' : none ∉ support (if c.time < c₁.time then runIn w M p lo hi T c₁
                    else pure none) := fun hc =>
                  hnn ((mem_support_bind_iff _ _ _).2
                    ⟨.next c₁, hs, by dsimp only; simp only [hc₁T, ite_true, pure_bind, runInK]; exact hc⟩)
                split_ifs at hnn' ⊢ with ht
                · have := ih (T - c₁.time) (by omega) c₁ rfl F (by omega) hnn' (fun c' hc' =>
                    hg c' ((mem_support_bind_iff _ _ _).2
                      ⟨.next c₁, hs, by dsimp only; simp only [hc₁T, ite_true, pure_bind, runInK, ht]; exact hc'⟩))
                  simpa [obind] using this
                · simp at hnn'
              · exfalso; apply hnn
                exact (mem_support_bind_iff _ _ _).2 ⟨.next c₁, hs, by simp [hc₁T, runInK]⟩
            | halt out c₁ =>
              exfalso; apply hnn
              refine (mem_support_bind_iff _ _ _).2 ⟨.halt out c₁, hs, ?_⟩
              by_cases hc₁T : c₁.time ≤ T <;> simp [hc₁T, runInK]
            | fault =>
              exfalso; apply hnn
              exact (mem_support_bind_iff _ _ _).2 ⟨.fault, hs, by simp [runInK]⟩
          · exfalso; apply hnn; simp [hpT, runInK]
      · rw [runIn_deadline w M p lo hi T c hR hT] at hnn; simp at hnn
    · rw [runIn_out w M p lo hi T c hR] at hg ⊢
      rw [obind_pure_some]
      exact hg c (by simp) F (by omega)

end Computational.Proofs.WordRAM.RamLib.Run
