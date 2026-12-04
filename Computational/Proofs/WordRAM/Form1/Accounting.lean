/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM

/-!
# Form-1 bridge: generic resource accounting of word-RAM runs

Untrusted. Program-independent facts about the trusted word-RAM semantics (`OracleWordRAM.lean`),
valid for every macro table `M`, every word size `w` and every outcome in the (raw) support, hence
on every sub-support (e.g. an answer-bounded one):

* `ramStep_acc`: one step charges at least one time unit per `spec` query and per newly touched
  memory cell (`Acc`).
* `ramRunWithin_acc`: so does a time-guarded run, and it halts within its time budget.
* `ramRunPhase_acc`: a phase from snapshot `snap` on input `bs` halts within `T`, makes at most
  `c.time` queries, and touches only `snap.touched`, the input region `[0, |packBits w bs|]`, and at
  most `c.time` further cells.
* `length_packBits_le`: the input region of an `n`-bit input has at most `n + 1` cells.

Consequently the query and space conjuncts of the trusted halting predicates (`RAMPhaseHalts`,
`RAMHandleChainHaltsWithin`) follow from halting alone; see `Form1/ChainHalts.lean`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Accounting

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMStep RAMSnapshot RAMInstr
  ramStep ramStepWithin ramRunWithin ramLoad ramRunPhase packBits packBitsAux wordsFor Fits)
open OracleComp OracleSpec

variable {r : Nat}

/-! ## The accounting relation -/

/-- From `c` to `c'`, time does not decrease, and every `spec` query and every newly touched cell
costs at least one time unit. -/
@[expose] def Acc (c c' : RAMCfg r) : Prop :=
  c.time ≤ c'.time ∧ c'.queries + c.time ≤ c.queries + c'.time ∧
    (c'.touched \ c.touched).card + c.time ≤ c'.time

theorem Acc.refl (c : RAMCfg r) : Acc c c := by
  refine ⟨le_rfl, le_rfl, ?_⟩
  simp

theorem Acc.trans {c₁ c₂ c₃ : RAMCfg r} (h₁ : Acc c₁ c₂) (h₂ : Acc c₂ c₃) : Acc c₁ c₃ := by
  obtain ⟨a₁, b₁, d₁⟩ := h₁
  obtain ⟨a₂, b₂, d₂⟩ := h₂
  refine ⟨le_trans a₁ a₂, by omega, ?_⟩
  have hsub : c₃.touched \ c₁.touched ⊆ (c₃.touched \ c₂.touched) ∪ (c₂.touched \ c₁.touched) := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
    by_cases h : x ∈ c₂.touched
    · exact Or.inr ⟨h, hx.2⟩
    · exact Or.inl ⟨hx.1, h⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

theorem card_sdiff_le_of_subset {s t X : Finset Nat} (h : s ⊆ t ∪ X) : (s \ t).card ≤ X.card := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_sdiff] at hx
  have := h hx.1
  simp only [Finset.mem_union] at this
  exact this.resolve_left hx.2

/-- Accounting of a step outcome. -/
@[expose] def StepAcc (c : RAMCfg r) : RAMStep r → Prop
  | .next c' => Acc c c'
  | .halt _ c' => Acc c c'
  | .fault => True

section Step

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

private theorem acc_adv {X : Finset Nat} (c : RAMCfg r) (pc' : Nat) (x : _root_.MainSecurity.RAMData r)
    (t : Finset Nat) (ht : t ⊆ c.touched ∪ X) (hX : X.card ≤ 1) :
    Acc c { c with pc := pc', data := x, time := c.time + 1, touched := t } := by
  refine ⟨by simp, by simp, ?_⟩
  have := card_sdiff_le_of_subset ht
  simp only
  omega

private theorem acc_io (c : RAMCfg r) (pc' : Nat) (x : _root_.MainSecurity.RAMData r)
    (a nw o L t' q' : Nat) (ht : c.time + 1 + nw + L ≤ t') (hq : q' ≤ c.queries + 1) :
    Acc c { pc := pc', data := x, time := t', queries := q',
            touched := c.touched ∪ (Finset.Ico a (a + nw) ∪ Finset.Ico o (o + L)) } := by
  refine ⟨by simp only; omega, by simp only; omega, ?_⟩
  have h := card_sdiff_le_of_subset (s := c.touched ∪ (Finset.Ico a (a + nw) ∪ Finset.Ico o (o + L)))
    (t := c.touched) (X := Finset.Ico a (a + nw) ∪ Finset.Ico o (o + L))
    (by intro y hy; simp only [Finset.mem_union] at hy ⊢; tauto)
  have h2 := Finset.card_union_le (Finset.Ico a (a + nw)) (Finset.Ico o (o + L))
  simp only [Nat.card_Ico] at h2
  simp only
  omega

theorem ramStep_acc (w : Nat) (M : RAMMacros) (p : RAMProgram r) (c : RAMCfg r) :
    ∀ s ∈ support (ramStep (spec := spec) w M p c), StepAcc c s := by
  intro s hs
  unfold ramStep at hs
  rcases hp : p[c.pc]? with _ | i
  · simp only [hp] at hs; simp at hs; subst hs; trivial
  · simp only [hp] at hs
    cases i with
    | const d v =>
      simp only at hs; split_ifs at hs <;> simp at hs <;> subst hs
      · exact acc_adv (X := ∅) c _ _ _ (by simp) (by simp)
      · trivial
    | copy d s' =>
      simp at hs; subst hs; exact acc_adv (X := ∅) c _ _ _ (by simp) (by simp)
    | bin f d i j =>
      simp only at hs; split_ifs at hs <;> simp at hs <;> subst hs
      · exact acc_adv (X := ∅) c _ _ _ (by simp) (by simp)
      · trivial
    | load d a =>
      simp at hs; subst hs
      exact acc_adv (X := {c.data.regs a}) c _ _ _
        (by intro y hy; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hy ⊢; tauto)
        (by simp)
    | store a s' =>
      simp at hs; subst hs
      exact acc_adv (X := {c.data.regs a}) c _ _ _
        (by intro y hy; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hy ⊢; tauto)
        (by simp)
    | jump t =>
      simp at hs; subst hs
      exact acc_adv (X := ∅) c _ c.data _ (by simp) (by simp)
    | branch cnd t =>
      simp at hs; subst hs
      exact acc_adv (X := ∅) c _ c.data _ (by simp) (by simp)
    | rand d s' =>
      simp only [mem_support_bind_iff] at hs
      obtain ⟨v, -, hv⟩ := hs
      split_ifs at hv <;> simp at hv <;> subst hv
      · exact acc_adv (X := ∅) c _ _ _ (by simp) (by simp)
      · trivial
    | query ptr len out outLen =>
      try simp only at hs
      split_ifs at hs with hfit
      · split at hs
        · simp at hs; subst hs; trivial
        · simp only [mem_support_bind_iff] at hs
          obtain ⟨ans, -, hans⟩ := hs
          split_ifs at hans with hfit2
          · simp at hans; subst hans
            show Acc c _
            exact acc_io c _ _ _ _ _ _ _ _ (by omega) (by omega)
          · simp at hans; subst hans; trivial
      · simp at hs; subst hs; trivial
    | «macro» id ptr len out outLen =>
      try simp only at hs
      split_ifs at hs with hfit
      · simp only [mem_support_bind_iff] at hs
        obtain ⟨res, -, hres⟩ := hs
        split at hres
        · simp at hres; subst hres; trivial
        · split_ifs at hres with hfit2
          · simp at hres; subst hres
            show Acc c _
            exact acc_io c _ _ _ _ _ _ _ _ (by omega) (by omega)
          · simp at hres; subst hres; trivial
      · simp at hs; subst hs; trivial
    | halt ptr len =>
      try simp only at hs
      split_ifs at hs with hfit
      · simp at hs; subst hs
        refine ⟨by simp only; omega, by simp only; omega, ?_⟩
        have h := card_sdiff_le_of_subset (s := c.touched ∪ Finset.Ico (c.data.regs ptr)
            (c.data.regs ptr + wordsFor w (c.data.regs len))) (t := c.touched)
          (X := Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)))
          le_rfl
        simp only [Nat.card_Ico] at h
        simp only
        omega
      · simp at hs; subst hs; trivial

/-- Accounting of a guarded step outcome, plus the time guard. -/
theorem ramStepWithin_acc (w : Nat) (M : RAMMacros) (maxTime : Nat) (p : RAMProgram r)
    (c : RAMCfg r) :
    ∀ s ∈ support (ramStepWithin (spec := spec) w M maxTime p c),
      StepAcc c s ∧ (∀ c', s = .next c' → c'.time ≤ maxTime) ∧
        (∀ out c', s = .halt out c' → c'.time ≤ maxTime) := by
  intro s hs
  unfold ramStepWithin at hs
  rcases hp : p[c.pc]? with _ | i
  · simp only [hp] at hs; simp at hs; subst hs; exact ⟨trivial, by simp, by simp⟩
  · simp only [hp] at hs
    split_ifs at hs with hpre
    · simp only [mem_support_bind_iff] at hs
      obtain ⟨s0, hs0, hs1⟩ := hs
      have hacc := ramStep_acc (spec := spec) w M p c s0 hs0
      cases s0 with
      | next c₁ =>
        simp only at hs1; split_ifs at hs1 with h1 <;> simp at hs1 <;> subst hs1
        · exact ⟨hacc, by simp; omega, by simp⟩
        · exact ⟨trivial, by simp, by simp⟩
      | halt out c₁ =>
        simp only at hs1; split_ifs at hs1 with h1 <;> simp at hs1 <;> subst hs1
        · exact ⟨hacc, by simp, by simp; omega⟩
        · exact ⟨trivial, by simp, by simp⟩
      | fault => simp at hs1; subst hs1; exact ⟨trivial, by simp, by simp⟩
    · simp at hs; subst hs; exact ⟨trivial, by simp, by simp⟩

theorem ramRunWithin_acc (w : Nat) (M : RAMMacros) (p : RAMProgram r) (maxTime : Nat) :
    ∀ (F : Nat) (c : RAMCfg r) (out : List Bool) (c' : RAMCfg r),
      some (out, c') ∈ support (ramRunWithin (spec := spec) w M p maxTime F c) →
      Acc c c' ∧ c'.time ≤ maxTime := by
  intro F
  induction F with
  | zero => intro c out c' h; simp [ramRunWithin] at h
  | succ F ih =>
    intro c out c' h
    simp only [ramRunWithin, mem_support_bind_iff] at h
    obtain ⟨s, hs, hk⟩ := h
    obtain ⟨hacc, hnext, hhalt⟩ := ramStepWithin_acc (spec := spec) w M maxTime p c s hs
    cases s with
    | next c₁ =>
      obtain ⟨h1, h2⟩ := ih c₁ out c' hk
      exact ⟨Acc.trans hacc h1, h2⟩
    | halt out₁ c₁ =>
      simp at hk; obtain ⟨rfl, rfl⟩ := hk
      exact ⟨hacc, hhalt _ _ rfl⟩
    | fault => simp at hk

end Step

/-! ## Input region -/

theorem length_packBitsAux_le (w : Nat) : ∀ (fuel : Nat) (bs : List Bool),
    (packBitsAux w fuel bs).length ≤ fuel
  | 0, _ => by simp [packBitsAux]
  | _ + 1, [] => by simp [packBitsAux]
  | fuel + 1, b :: bs => by
    simp only [packBitsAux, List.length_cons]
    have := length_packBitsAux_le w fuel ((b :: bs).drop w)
    omega

theorem wordsFor_le (w n : Nat) : wordsFor w n ≤ n := by
  unfold wordsFor
  split_ifs with hw
  · exact Nat.zero_le _
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; omega
    · apply Nat.div_le_of_le_mul
      have h1 : 1 ≤ w := Nat.pos_of_ne_zero hw
      have h3 : n + w ≤ w * n + 1 := by nlinarith
      exact Nat.sub_le_iff_le_add.2 (by linarith)

/-- The input region of an `n`-bit input: at most `n` packed words. -/
theorem length_packBits_le (w : Nat) (bs : List Bool) : (packBits w bs).length ≤ bs.length :=
  (length_packBitsAux_le w _ bs).trans (wordsFor_le w _)

/-! ## Phases -/

section Phase

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- **Phase accounting.** Every halting outcome of a phase from `snap` on `bs` with fuel `T` is
within `T` time units, makes at most `c.time` queries, and touches only `snap.touched`, the input
region `[0, |packBits w bs|]` and at most `c.time` further cells. -/
theorem ramRunPhase_acc (w : Nat) (M : RAMMacros) (p : RAMProgram r) (T : Nat)
    (snap : RAMSnapshot r) (bs : List Bool) (out : List Bool) (c : RAMCfg r)
    (h : some (out, c) ∈ support (ramRunPhase (spec := spec) w M p T snap bs)) :
    c.time ≤ T ∧ c.queries ≤ c.time ∧
      ∃ X : Finset Nat, c.touched ⊆ snap.touched ∪ Finset.range ((packBits w bs).length + 1) ∪ X ∧
        X.card ≤ c.time := by
  unfold ramRunPhase at h
  rcases hl : ramLoad w snap bs with _ | c₀
  · simp [hl] at h
  · simp only [hl] at h
    obtain ⟨⟨_, hq, hX⟩, hT⟩ := ramRunWithin_acc (spec := spec) w M p T T c₀ out c h
    have ht0 : c₀.time = 0 := by
      unfold ramLoad at hl; dsimp only at hl; split_ifs at hl; cases hl; rfl
    have hq0 : c₀.queries = 0 := by
      unfold ramLoad at hl; dsimp only at hl; split_ifs at hl; cases hl; rfl
    have htc : c₀.touched = snap.touched ∪ Finset.range ((packBits w bs).length + 1) := by
      unfold ramLoad at hl; dsimp only at hl; split_ifs at hl; cases hl; rfl
    refine ⟨hT, by omega, c.touched \ c₀.touched, ?_, by omega⟩
    intro x hx
    rw [← htc]
    by_cases h0 : x ∈ c₀.touched
    · exact Finset.mem_union_left _ h0
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, h0⟩)

end Phase

end Computational.Proofs.WordRAM.Form1.Accounting
