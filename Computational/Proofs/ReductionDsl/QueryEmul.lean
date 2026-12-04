/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSim -- proof-setup: allow-public-import

/-!
# Query-Trace Emulation (`Emul`): Transferring Query Bounds Between Programs

`IsQueryBoundP oa p n` is a worst-case statement over *all* oracle answers, so it does not
transfer along a semantic equality modulo an interpretation `φ` (e.g. `StepSimUnder`'s `primElimL`):
a program that makes extra primitive queries, or makes them at different points, is in general
not query-bounded by the same argument. `Emul` is the syntactic, trace-level relation that does
transfer such bounds.

`Emul skip r oa' oa` says that `oa'` (the *target*, whose bound we want) is emulated by `oa` (the
*source*, whose bound we know), up to queries in `skip`:

* `pure`: both return, with results related by `r`;
* `both`: both make the same query `t`, and for **every** answer the continuations are related;
* `left`: the target makes an extra `skip`-query, and for **every** answer its continuation is
  related to the unchanged source;
* `right`: the source makes an extra `skip`-query, and for **one chosen** answer the source's
  continuation is related to the unchanged target.

`Emul.isQueryBoundP` turns a source bound into a target bound for every predicate `p` disjoint
from `skip`. The asymmetry (`∀` answers on `left`, `∃` answer on `right`) is exactly what the
transfer needs: the source's bound quantifies over all answers, so one source path suffices to
cover a target path.

Congruences: `bind`, `map`, `mono`, `refl`, list scans (`findML`, `anyML`), re-interpretation
(`simulateQ`, e.g. interface lifts), `StateT` handler simulations (`simulateQ_run`), skip-only prefixes (`left_bind`, `right_bind`), and the one-stage
`CostedReduction.eval` (`costedEval`) from per-step `Comp.eval` relations for `init`, `handle`,
`finish` under a state relation `Rσ`. Invariants on the target state can be folded into `Rσ`,
since `Emul` is path-wise.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open ReductionDsl (Sig Ty Comp Ops Iface GameCodec handlerImpl CostedReduction findML anyML
  TwoStageCostedReduction Mid)

namespace Computational.Proofs.ReductionDsl.QueryEmul

section Generic

variable {ι : Type} {spec : OracleSpec.{0} ι}

/-- Trace emulation of target `oa'` by source `oa` up to `skip`-queries, with result relation
`r`. See the module docstring. -/
inductive Emul (skip : ι → Prop) {α' α : Type} (r : α' → α → Prop) :
    OracleComp spec α' → OracleComp spec α → Prop
  /-- Both programs return; results related by `r`. -/
  | pure {a' : α'} {a : α} : r a' a →
      Emul skip r (Pure.pure a' : OracleComp spec α') (Pure.pure a : OracleComp spec α)
  /-- Both programs make the same query; continuations related for every answer. -/
  | both (t : ι) {k' : spec t → OracleComp spec α'} {k : spec t → OracleComp spec α} :
      (∀ u, Emul skip r (k' u) (k u)) →
      Emul skip r (liftM (spec.query t) >>= k') (liftM (spec.query t) >>= k)
  /-- The target makes an extra `skip`-query; related for every answer. -/
  | left (t : ι) (hs : skip t) {k' : spec t → OracleComp spec α'} {oa : OracleComp spec α} :
      (∀ u, Emul skip r (k' u) oa) → Emul skip r (liftM (spec.query t) >>= k') oa
  /-- The source makes an extra `skip`-query; related for one chosen answer `u`. -/
  | right (t : ι) (hs : skip t) {oa' : OracleComp spec α'} {k : spec t → OracleComp spec α}
      (u : spec t) : Emul skip r oa' (k u) → Emul skip r oa' (liftM (spec.query t) >>= k)

namespace Emul

variable {skip : ι → Prop}

/-- **Bound transfer.** A source bound on `p`-queries is a target bound, for every `p` disjoint
from `skip`. -/
theorem isQueryBoundP {α' α : Type} {r : α' → α → Prop} {oa' : OracleComp spec α'}
    {oa : OracleComp spec α} (h : Emul skip r oa' oa) (p : ι → Prop) [DecidablePred p]
    (hdisj : ∀ t, skip t → ¬ p t) {n : ℕ} (hb : IsQueryBoundP oa p n) :
    IsQueryBoundP oa' p n := by
  induction h generalizing n with
  | pure _ => trivial
  | both t _ ih =>
    rw [isQueryBoundP_query_bind_iff] at hb ⊢
    exact ⟨hb.1, fun u => ih u (hb.2 u)⟩
  | left t hs _ ih =>
    rw [isQueryBoundP_query_bind_iff]
    have hp : ¬ p t := hdisj t hs
    refine ⟨Or.inl hp, fun u => ?_⟩
    simpa [hp] using ih u hb
  | right t hs u _ ih =>
    rw [isQueryBoundP_query_bind_iff] at hb
    have hp : ¬ p t := hdisj t hs
    exact ih (by simpa [hp] using hb.2 u)

/-- Monotonicity in the result relation. -/
theorem mono {α' α : Type} {r s : α' → α → Prop} {oa' : OracleComp spec α'}
    {oa : OracleComp spec α} (h : Emul skip r oa' oa) (hrs : ∀ a' a, r a' a → s a' a) :
    Emul skip s oa' oa := by
  induction h with
  | pure hr => exact .pure (hrs _ _ hr)
  | both t _ ih => exact .both t ih
  | left t hs _ ih => exact .left t hs ih
  | right t hs u _ ih => exact .right t hs u ih

/-- Monotonicity in the skip set. -/
theorem mono_skip {skip' : ι → Prop} {α' α : Type} {r : α' → α → Prop}
    {oa' : OracleComp spec α'} {oa : OracleComp spec α} (h : Emul skip r oa' oa)
    (hss : ∀ t, skip t → skip' t) : Emul skip' r oa' oa := by
  induction h with
  | pure hr => exact .pure hr
  | both t _ ih => exact .both t ih
  | left t hs _ ih => exact .left t (hss t hs) ih
  | right t hs u _ ih => exact .right t (hss t hs) u ih

/-- Sequential composition. -/
theorem bind {α' α β' β : Type} {r : α' → α → Prop} {s : β' → β → Prop}
    {oa' : OracleComp spec α'} {oa : OracleComp spec α}
    {f' : α' → OracleComp spec β'} {f : α → OracleComp spec β}
    (h : Emul skip r oa' oa) (hf : ∀ a' a, r a' a → Emul skip s (f' a') (f a)) :
    Emul skip s (oa' >>= f') (oa >>= f) := by
  induction h with
  | pure hr => simpa only [pure_bind] using hf _ _ hr
  | both t _ ih => simpa only [bind_assoc] using Emul.both t ih
  | left t hs _ ih => simpa only [bind_assoc] using Emul.left t hs ih
  | right t hs u _ ih => simpa only [bind_assoc] using Emul.right t hs u ih

/-- Functorial map. -/
theorem map {α' α β' β : Type} {r : α' → α → Prop} {s : β' → β → Prop}
    {oa' : OracleComp spec α'} {oa : OracleComp spec α} {f' : α' → β'} {f : α → β}
    (h : Emul skip r oa' oa) (hf : ∀ a' a, r a' a → s (f' a') (f a)) :
    Emul skip s (f' <$> oa') (f <$> oa) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact h.bind fun a' a hr => .pure (hf a' a hr)

/-- Every program emulates itself under any reflexive result relation. -/
theorem refl {α : Type} {r : α → α → Prop} (hr : ∀ a, r a a) (oa : OracleComp spec α) :
    Emul skip r oa oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact .pure (hr a)
  | query_bind t mx ih => exact .both t ih

/-- `refl` at equality. -/
theorem rfl' {α : Type} (oa : OracleComp spec α) : Emul skip (· = ·) oa oa :=
  refl (fun _ => rfl) oa

/-- Rewrite both sides along propositional equalities. -/
theorem of_eq {α' α : Type} {r : α' → α → Prop} {oa₁' oa₂' : OracleComp spec α'}
    {oa₁ oa₂ : OracleComp spec α} (h : Emul skip r oa₁' oa₁) (h' : oa₁' = oa₂')
    (h₀ : oa₁ = oa₂) : Emul skip r oa₂' oa₂ := h' ▸ h₀ ▸ h

/-- Programs that only make `skip`-queries. -/
inductive SkipOnly (skip : ι → Prop) {β : Type} : OracleComp spec β → Prop
  | pure (b : β) : SkipOnly skip (Pure.pure b : OracleComp spec β)
  | query_bind (t : ι) (hs : skip t) {k : spec t → OracleComp spec β} :
      (∀ u, SkipOnly skip (k u)) → SkipOnly skip (liftM (spec.query t) >>= k)

theorem SkipOnly.map {β γ : Type} {ob : OracleComp spec β} (h : SkipOnly skip ob) (f : β → γ) :
    SkipOnly skip (f <$> ob) := by
  induction h with
  | pure b => simpa using SkipOnly.pure (skip := skip) (f b)
  | query_bind t hs _ ih => simpa [map_bind] using SkipOnly.query_bind t hs ih

/-- A single `skip`-query (mapped). -/
theorem SkipOnly.query {β : Type} (t : ι) (hs : skip t) (f : spec t → β) :
    SkipOnly skip (f <$> (liftM (spec.query t) : OracleComp spec (spec t))) := by
  rw [map_eq_bind_pure_comp]
  exact .query_bind t hs fun u => .pure _

theorem SkipOnly.bind {β γ : Type} {ob : OracleComp spec β} {g : β → OracleComp spec γ}
    (h : SkipOnly skip ob) (hg : ∀ b, SkipOnly skip (g b)) : SkipOnly skip (ob >>= g) := by
  induction h with
  | pure b => simpa using hg b
  | query_bind t hs _ ih => simpa only [bind_assoc] using SkipOnly.query_bind t hs ih

/-- A skip-only prefix on the target side (e.g. a hoisted primitive query) is emulated by the
unchanged source, provided every result's continuation is. -/
theorem left_bind {α' α β : Type} {r : α' → α → Prop} {ob : OracleComp spec β}
    {k' : β → OracleComp spec α'} {oa : OracleComp spec α} (h₀ : SkipOnly skip ob)
    (h : ∀ b, Emul skip r (k' b) oa) : Emul skip r (ob >>= k') oa := by
  induction h₀ with
  | pure b => simpa using h b
  | query_bind t hs _ ih => simpa only [bind_assoc] using Emul.left t hs ih

/-- A skip-only prefix on the source side (e.g. a per-iteration primitive query) is emulated by
choosing one reachable result `b`. -/
theorem right_bind {α' α β : Type} {r : α' → α → Prop} {ob : OracleComp spec β}
    {k : β → OracleComp spec α} {oa' : OracleComp spec α'} (h₀ : SkipOnly skip ob) (b : β)
    (hb : b ∈ support ob) (h : Emul skip r oa' (k b)) : Emul skip r oa' (ob >>= k) := by
  induction h₀ with
  | pure b₀ =>
    simp only [support_pure, Set.mem_singleton_iff] at hb
    subst hb; simpa using h
  | query_bind t hs _ ih =>
    rw [mem_support_bind_iff] at hb
    obtain ⟨u, -, hu⟩ := hb
    simpa only [bind_assoc] using Emul.right t hs u (ih u hu)

/-- `left_bind` needing the continuation relation only on reachable prefix results. -/
theorem left_bind_mem {α' α β : Type} {r : α' → α → Prop} {ob : OracleComp spec β}
    {k' : β → OracleComp spec α'} {oa : OracleComp spec α} (h₀ : SkipOnly skip ob)
    (h : ∀ b ∈ support ob, Emul skip r (k' b) oa) : Emul skip r (ob >>= k') oa := by
  induction h₀ with
  | pure b => simpa using h b (by simp)
  | query_bind t hs _ ih =>
    simp only [bind_assoc]
    exact Emul.left t hs fun u => ih u fun b hb =>
      h b (by rw [mem_support_bind_iff]; exact ⟨u, by simp, hb⟩)

/-- Target-side skip-only prefix whose result is discarded. -/
theorem left_seq {α' α β : Type} {r : α' → α → Prop} {ob : OracleComp spec β}
    {oa' : OracleComp spec α'} {oa : OracleComp spec α} (h₀ : SkipOnly skip ob)
    (h : Emul skip r oa' oa) : Emul skip r (ob >>= fun _ => oa') oa :=
  left_bind h₀ fun _ => h

/-- `if` with the same condition on both sides. -/
theorem ite {α' α : Type} {r : α' → α → Prop} (c : Prop) [Decidable c]
    {a' b' : OracleComp spec α'} {a b : OracleComp spec α}
    (ha : c → Emul skip r a' a) (hb : ¬ c → Emul skip r b' b) :
    Emul skip r (if c then a' else b') (if c then a else b) := by
  by_cases hc : c
  · simpa [hc] using ha hc
  · simpa [hc] using hb hc

/-! ### List scans -/

/-- `findML` congruence: element-wise related lists and predicate emulations at equal results
give `Option.Rel`-related finds. -/
theorem findML {β' β : Type} {rel : β' → β → Prop} {p' : β' → OracleComp spec Bool}
    {p : β → OracleComp spec Bool} (hp : ∀ x' x, rel x' x → Emul skip (· = ·) (p' x') (p x))
    {l' : List β'} {l : List β} (hl : List.Forall₂ rel l' l) :
    Emul skip (Option.Rel rel) (ReductionDsl.findML p' l') (ReductionDsl.findML p l) := by
  induction hl with
  | nil => exact .pure Option.Rel.none
  | @cons x' x xs' xs hx _ ih =>
    simp only [ReductionDsl.findML]
    refine (hp x' x hx).bind fun b' b hbb => ?_
    subst hbb
    cases b'
    · simpa using ih
    · simpa using Emul.pure (skip := skip) (Option.Rel.some hx)

/-- `findML` congruence on a common list. -/
theorem findML_same {β : Type} {p' p : β → OracleComp spec Bool}
    (hp : ∀ x, Emul skip (· = ·) (p' x) (p x)) (l : List β) :
    Emul skip (· = ·) (ReductionDsl.findML p' l) (ReductionDsl.findML p l) := by
  refine (findML (rel := (· = ·)) (fun x' _ h => h ▸ hp x') (List.forall₂_same.mpr
    fun _ _ => rfl)).mono ?_
  intro a' a h
  cases h with
  | none => rfl
  | some h => exact congrArg some h

/-- `anyML` congruence. -/
theorem anyML {β' β : Type} {rel : β' → β → Prop} {p' : β' → OracleComp spec Bool}
    {p : β → OracleComp spec Bool} (hp : ∀ x' x, rel x' x → Emul skip (· = ·) (p' x') (p x))
    {l' : List β'} {l : List β} (hl : List.Forall₂ rel l' l) :
    Emul skip (· = ·) (ReductionDsl.anyML p' l') (ReductionDsl.anyML p l) := by
  induction hl with
  | nil => exact .pure rfl
  | @cons x' x xs' xs hx _ ih =>
    simp only [ReductionDsl.anyML]
    refine (hp x' x hx).bind fun b' b hbb => ?_
    subst hbb
    cases b'
    · simpa using ih
    · simpa using Emul.pure (skip := skip) (r := (· = ·)) rfl

/-- `anyML` congruence on a common list. -/
theorem anyML_same {β : Type} {p' p : β → OracleComp spec Bool}
    (hp : ∀ x, Emul skip (· = ·) (p' x) (p x)) (l : List β) :
    Emul skip (· = ·) (ReductionDsl.anyML p' l) (ReductionDsl.anyML p l) :=
  anyML (rel := (· = ·)) (fun x' _ h => h ▸ hp x') (List.forall₂_same.mpr fun _ _ => rfl)

/-! ### Hoisting a skip-only prefix out of a scan -/

/-- **Hoisting out of `findML`.** The target runs the skip-only `ob` once before the scan; every
source predicate call must be emulated by the target's, for each reachable `ob` result (typically
via `right_bind`/`right_bind_after`, re-using that result for the source's own `ob` call). The
scanned list may mention the target's `ob` result only vacuously (`hl`, typically `fun _ => rfl`
under a weakened environment). -/
theorem hoist_findML {β γ : Type} {ob : OracleComp spec γ} (h₀ : SkipOnly skip ob)
    {p' : γ → β → OracleComp spec Bool} {p : β → OracleComp spec Bool}
    (hp : ∀ b ∈ support ob, ∀ x, Emul skip (· = ·) (p' b x) (p x)) {l : γ → List β}
    {l₀ : List β} (hl : ∀ b, l b = l₀) :
    Emul skip (· = ·) (ob >>= fun b => ReductionDsl.findML (p' b) (l b)) (ReductionDsl.findML p l₀) :=
  left_bind_mem h₀ fun b hb => hl b ▸ findML_same (hp b hb) l₀

/-- **Hoisting out of `anyML`.** -/
theorem hoist_anyML {β γ : Type} {ob : OracleComp spec γ} (h₀ : SkipOnly skip ob)
    {p' : γ → β → OracleComp spec Bool} {p : β → OracleComp spec Bool}
    (hp : ∀ b ∈ support ob, ∀ x, Emul skip (· = ·) (p' b x) (p x)) {l : γ → List β}
    {l₀ : List β} (hl : ∀ b, l b = l₀) :
    Emul skip (· = ·) (ob >>= fun b => ReductionDsl.anyML (p' b) (l b)) (ReductionDsl.anyML p l₀) :=
  left_bind_mem h₀ fun b hb => hl b ▸ anyML_same (hp b hb) l₀

/-- The source runs an extra skip-only `ob` after a common prefix `oc`; answered by `b`. -/
theorem right_bind_after {β γ δ : Type} {ob : OracleComp spec γ} (h₀ : SkipOnly skip ob)
    (b : γ) (hb : b ∈ support ob) {oc : OracleComp spec β} {k' : β → OracleComp spec δ}
    {k : β → γ → OracleComp spec δ} (hk : ∀ c, Emul skip (· = ·) (k' c) (k c b)) :
    Emul skip (· = ·) (oc >>= k') (oc >>= fun c => ob >>= fun b => k c b) :=
  (rfl' oc).bind fun c _ hc => hc ▸ right_bind h₀ b hb (hk c)

/-! ### Stateful handler simulations -/

/-- Pair relation: equal first components and `Rσ`-related states. -/
def StRel {σ' σ β : Type} (Rσ : σ' → σ → Prop) (p' : β × σ') (p : β × σ) : Prop :=
  p'.1 = p.1 ∧ Rσ p'.2 p.2

/-- Introduction rule for `StRel`. -/
theorem StRel.mk {σ' σ β : Type} {Rσ : σ' → σ → Prop} {p' : β × σ'} {p : β × σ}
    (h1 : p'.1 = p.1) (h2 : Rσ p'.2 p.2) : StRel Rσ p' p :=
  ⟨h1, h2⟩

/-- An equality emulation of pair-valued programs is a `StRel (· = ·)` emulation. -/
theorem toStRel_eq {β σ : Type} {x' x : OracleComp spec (β × σ)} (h : Emul skip (· = ·) x' x) :
    Emul skip (StRel (· = ·)) x' x :=
  h.mono fun _ _ hp => hp ▸ ⟨rfl, rfl⟩

/-- `StateT` simulation congruence: if every handler step is emulated under the state relation
`Rσ`, so is the simulation of any adversary `oa` (from `Rσ`-related initial states). -/
theorem simulateQ_run {ι₀ : Type} {spec₀ : OracleSpec.{0} ι₀} {σ' σ : Type}
    (impl' : QueryImpl spec₀ (StateT σ' (OracleComp spec)))
    (impl : QueryImpl spec₀ (StateT σ (OracleComp spec))) (Rσ : σ' → σ → Prop)
    (hstep : ∀ t s' s, Rσ s' s →
      Emul skip (StRel Rσ) ((impl' t).run s') ((impl t).run s))
    {α : Type} (oa : OracleComp spec₀ α) :
    ∀ s' s, Rσ s' s →
      Emul skip (StRel Rσ) ((simulateQ impl' oa).run s') ((simulateQ impl oa).run s) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s' s hs
    simpa [simulateQ_pure, StateT.run_pure] using
      Emul.pure (skip := skip) (r := StRel Rσ) (a' := (a, s')) (a := (a, s)) ⟨rfl, hs⟩
  | query_bind t mx ih =>
    intro s' s hs
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      monadLift_self, StateT.run_bind]
    refine (hstep t s' s hs).bind fun p' p hp => ?_
    obtain ⟨h1, h2⟩ := hp
    simpa [h1] using ih p.1 p'.2 p.2 h2

/-- Interpretation congruence: re-interpreting both sides by the same `ψ` preserves emulation,
provided every `skip`-query is interpreted by a `skip₂`-only program in which every answer is
reachable (true for index renamings `ψ t = query (f t)` with `skip t → skip₂ (f t)`). -/
theorem simulateQ {ι₂ : Type} {spec₂ : OracleSpec.{0} ι₂} (ψ : QueryImpl spec (OracleComp spec₂))
    {skip₂ : ι₂ → Prop} (hSkip : ∀ t, skip t → SkipOnly skip₂ (ψ t))
    (hReach : ∀ t, skip t → ∀ u, u ∈ support (ψ t))
    {α' α : Type} {r : α' → α → Prop} {oa' : OracleComp spec α'} {oa : OracleComp spec α}
    (h : Emul skip r oa' oa) : Emul skip₂ r (simulateQ ψ oa') (simulateQ ψ oa) := by
  induction h with
  | pure hr => simpa using Emul.pure (skip := skip₂) hr
  | both t _ ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      monadLift_self]
    exact (rfl' (ψ t)).bind fun u' u hu => hu ▸ ih u'
  | left t hs _ ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      monadLift_self]
    exact left_bind (hSkip t hs) ih
  | right t hs u _ ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      monadLift_self]
    exact right_bind (hSkip t hs) u (hReach t hs u) ih

end Emul

end Generic

/-! ### One-stage `CostedReduction`s -/

section Costed

variable {S : Sig} {ι : Type} {T : OracleSpec.{0} ι} {κ : Type} {G : OracleSpec.{0} κ}
  {C : GameCodec S G} {rIn aIn aOut out : Ty S}

namespace Emul

variable {skip : ι → Prop}

/-- `handlerImpl` congruence: coin forwarding emulated (typically `rfl'`) and every handle step
emulated under `Rσ` give a step relation for `simulateQ_run`. -/
theorem handlerImpl_step {O' O : Ops S} {I' : Iface S T} {I : Iface S T} {σ' σ : Ty S}
    (h' : Comp O' I' [σ', C.Q] (.prod C.R σ')) (h : Comp O I [σ, C.Q] (.prod C.R σ))
    (Rσ : σ'.denote → σ.denote → Prop)
    (hCoin : ∀ n, Emul skip (· = ·) (I'.fwdU n) (I.fwdU n))
    (hHandle : ∀ s' s q, Rσ s' s →
      Emul skip (StRel Rσ) (h'.eval (.cons s' (.cons q .nil))) (h.eval (.cons s (.cons q .nil))))
    (t : (unifSpec + G).Domain) (s' : σ'.denote) (s : σ.denote) (hs : Rσ s' s) :
    Emul skip (StRel Rσ) ((handlerImpl (C := C) h' t).run s')
      ((handlerImpl (C := C) h t).run s) := by
  cases t with
  | inl n =>
    simp only [handlerImpl, StateT.run_lift]
    exact (hCoin n).bind fun u' u hu => .pure ⟨hu, hs⟩
  | inr t =>
    simp only [handlerImpl, StateT.run_mk]
    refine (hHandle s' s (C.qenc t) hs).bind fun p' p hp => ?_
    obtain ⟨h1, h2⟩ := hp
    exact .pure ⟨by simp [h1], h2⟩

/-- **`CostedReduction.eval` emulation** from per-step `Comp.eval` emulations of `init`,
`handle`, `finish` under a state relation `Rσ` (which may carry a target-side invariant). -/
theorem costedEval {O' O : Ops S} {I' I : Iface S T}
    (R' : CostedReduction O' I' G C rIn aIn aOut out) (R : CostedReduction O I G C rIn aIn aOut out)
    (Rσ : R'.σ.denote → R.σ.denote → Prop)
    (hCoin : ∀ n, Emul skip (· = ·) (I'.fwdU n) (I.fwdU n))
    (x : rIn.denote)
    (hInit : Emul skip (StRel Rσ) (R'.init.eval (.cons x .nil)) (R.init.eval (.cons x .nil)))
    (hHandle : ∀ s' s q, Rσ s' s →
      Emul skip (StRel Rσ) (R'.handle.eval (.cons s' (.cons q .nil)))
        (R.handle.eval (.cons s (.cons q .nil))))
    (hFinish : ∀ s' s b, Rσ s' s →
      Emul skip (· = ·) (R'.finish.eval (.cons s' (.cons b .nil)))
        (R.finish.eval (.cons s (.cons b .nil))))
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) :
    Emul skip (· = ·) (R'.eval A x) (R.eval A x) := by
  unfold CostedReduction.eval
  refine hInit.bind fun p' p hp => ?_
  rcases p' with ⟨a', s'⟩
  rcases p with ⟨a, s⟩
  obtain ⟨h1, h2⟩ := hp
  dsimp only at h1 h2 ⊢
  subst h1
  refine (simulateQ_run (skip := skip) R'.impl R.impl Rσ
    (fun t s' s hs => handlerImpl_step (C := C) R'.handle R.handle Rσ hCoin hHandle t s' s hs)
    (A a') s' s h2).bind fun q' q hq => ?_
  rcases q' with ⟨b', t'⟩
  rcases q with ⟨b, t⟩
  obtain ⟨h3, h4⟩ := hq
  dsimp only at h3 h4 ⊢
  subst h3
  exact hFinish t' t b' h4

/-- Bound transfer for `CostedReduction.eval`: a source query bound on `R.eval A x` is a target
bound on `R'.eval A x` for every `p` disjoint from `skip`. -/
theorem costedEval_isQueryBoundP {O' O : Ops S} {I' I : Iface S T}
    (R' : CostedReduction O' I' G C rIn aIn aOut out) (R : CostedReduction O I G C rIn aIn aOut out)
    (Rσ : R'.σ.denote → R.σ.denote → Prop)
    (hCoin : ∀ n, Emul skip (· = ·) (I'.fwdU n) (I.fwdU n))
    (x : rIn.denote)
    (hInit : Emul skip (StRel Rσ) (R'.init.eval (.cons x .nil)) (R.init.eval (.cons x .nil)))
    (hHandle : ∀ s' s q, Rσ s' s →
      Emul skip (StRel Rσ) (R'.handle.eval (.cons s' (.cons q .nil)))
        (R.handle.eval (.cons s (.cons q .nil))))
    (hFinish : ∀ s' s b, Rσ s' s →
      Emul skip (· = ·) (R'.finish.eval (.cons s' (.cons b .nil)))
        (R.finish.eval (.cons s (.cons b .nil))))
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (p : ι → Prop) [DecidablePred p] (hdisj : ∀ t, skip t → ¬ p t) {n : ℕ}
    (hb : IsQueryBoundP (R.eval A x) p n) : IsQueryBoundP (R'.eval A x) p n :=
  (costedEval R' R Rσ hCoin x hInit hHandle hFinish A).isQueryBoundP p hdisj hb

end Emul

/-! ### Two-stage `TwoStageCostedReduction`s -/

/-- Relation on stage-1 outcomes: same constructor, equal adversary-side data (result, paused
query, challenge output, continuation), `Rπ`-related pause data and `Rσ`-related states. -/
inductive MidRel {α π' π σ' σ χ : Type} (Rπ : π' → π → Prop) (Rσ : σ' → σ → Prop) :
    Mid G α π' σ' χ → Mid G α π σ χ → Prop
  | done (a : α) {s' : σ'} {s : σ} : Rσ s' s → MidRel Rπ Rσ (.done a s') (.done a s)
  | paused (t : κ) (c : χ) {p' : π'} {p : π} {s' : σ'} {s : σ}
      (k : G t → OracleComp (unifSpec + G) α) :
      Rπ p' p → Rσ s' s → MidRel Rπ Rσ (.paused t c p' s' k) (.paused t c p s k)

/-- Relation on `handlePre` outputs: `StRel Rσ` on answers (`inl`); equal challenge output with
`Rπ`/`Rσ`-related pause data and state on pauses (`inr`). -/
def PreRel {β χ π' π σ' σ : Type} (Rπ : π' → π → Prop) (Rσ : σ' → σ → Prop) :
    (β × σ') ⊕ (χ × π' × σ') → (β × σ) ⊕ (χ × π × σ) → Prop :=
  Sum.LiftRel (Emul.StRel Rσ) fun o' o => o'.1 = o.1 ∧ Rπ o'.2.1 o.2.1 ∧ Rσ o'.2.2 o.2.2

namespace Emul

variable {skip : ι → Prop}

/-- `runFuel` congruence under a state relation. -/
theorem runFuel {O' O : Ops S} {I' I : Iface S T} {σ' σ : Ty S}
    (h' : Comp O' I' [σ', C.Q] (.prod C.R σ')) (h : Comp O I [σ, C.Q] (.prod C.R σ))
    (Rσ : σ'.denote → σ.denote → Prop)
    (hCoin : ∀ n, Emul skip (· = ·) (I'.fwdU n) (I.fwdU n))
    (hStep : ∀ s' s q, Rσ s' s →
      Emul skip (StRel Rσ) (h'.eval (.cons s' (.cons q .nil))) (h.eval (.cons s (.cons q .nil))))
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) :
    ∀ fuel s' s, Rσ s' s →
      Emul skip (StRel Rσ) (ReductionDsl.runFuel h' dflt oa fuel s')
        (ReductionDsl.runFuel h dflt oa fuel s) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro fuel s' s hs
    simp only [ReductionDsl.runFuel, construct_pure]
    exact .pure ⟨rfl, hs⟩
  | query_bind q mx ih =>
    intro fuel s' s hs
    cases q with
    | inl n =>
      simp only [ReductionDsl.runFuel, construct_query_bind]
      exact (hCoin n).bind fun u' u hu => by subst hu; exact ih u' fuel s' s hs
    | inr t =>
      cases fuel with
      | zero =>
        simp only [ReductionDsl.runFuel, construct_query_bind]
        exact .pure ⟨rfl, hs⟩
      | succ f =>
        simp only [ReductionDsl.runFuel, construct_query_bind]
        refine (hStep s' s (C.qenc t) hs).bind fun p' p hp => ?_
        obtain ⟨h1, h2⟩ := hp
        rw [h1]
        exact ih _ f _ _ h2

/-- Stage-1 `run1` congruence under state/pause relations. -/
theorem run1 {O' O : Ops S} {I' I : Iface S T} {ch rIn2 : Ty S}
    (R' : TwoStageCostedReduction O' I' G C rIn aIn aOut ch rIn2 out)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (Rπ : R'.π.denote → R.π.denote → Prop) (Rσ : R'.σ.denote → R.σ.denote → Prop)
    (hCoin : ∀ n, Emul skip (· = ·) (I'.fwdU n) (I.fwdU n))
    (hPre : ∀ s' s q, Rσ s' s →
      Emul skip (PreRel Rπ Rσ) (R'.handlePre.eval (.cons s' (.cons q .nil)))
        (R.handlePre.eval (.cons s (.cons q .nil))))
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) :
    ∀ fuel s' s, Rσ s' s →
      Emul skip (MidRel Rπ Rσ) (R'.run1 dflt oa fuel s') (R.run1 dflt oa fuel s) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro fuel s' s hs
    simp only [TwoStageCostedReduction.run1, construct_pure]
    exact .pure (.done a hs)
  | query_bind q mx ih =>
    intro fuel s' s hs
    cases q with
    | inl n =>
      simp only [TwoStageCostedReduction.run1, construct_query_bind]
      exact (hCoin n).bind fun u' u hu => by subst hu; exact ih u' fuel s' s hs
    | inr t =>
      cases fuel with
      | zero =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind]
        exact .pure (.done dflt hs)
      | succ f =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind]
        refine (hPre s' s (C.qenc t) hs).bind fun r' r hr => ?_
        cases hr with
        | @inl a' a h =>
          rcases a' with ⟨v', s'₁⟩
          rcases a with ⟨v, s₁⟩
          obtain ⟨h1, h2⟩ := h
          dsimp only at h1 h2 ⊢
          subst h1
          exact ih _ f _ _ h2
        | @inr a' a h =>
          rcases a' with ⟨c', p', s'₁⟩
          rcases a with ⟨c, p, s₁⟩
          obtain ⟨h1, h2, h3⟩ := h
          dsimp only at h1 h2 h3 ⊢
          subst h1
          exact .pure (.paused t c' mx h2 h3)

/-- **Two-stage `eval1` emulation** from per-step emulations of `init`, `handlePre`, `chDone`:
equal challenge outputs and `MidRel`-related stage-1 outcomes. -/
theorem twoStageEval1 {O' O : Ops S} {I' I : Iface S T} {ch rIn2 : Ty S}
    (R' : TwoStageCostedReduction O' I' G C rIn aIn aOut ch rIn2 out)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (Rπ : R'.π.denote → R.π.denote → Prop) (Rσ : R'.σ.denote → R.σ.denote → Prop)
    (hCoin : ∀ n, Emul skip (· = ·) (I'.fwdU n) (I.fwdU n))
    (x : rIn.denote)
    (hInit : Emul skip (StRel Rσ) (R'.init.eval (.cons x .nil)) (R.init.eval (.cons x .nil)))
    (hPre : ∀ s' s q, Rσ s' s →
      Emul skip (PreRel Rπ Rσ) (R'.handlePre.eval (.cons s' (.cons q .nil)))
        (R.handlePre.eval (.cons s (.cons q .nil))))
    (hChDone : ∀ s' s b, Rσ s' s →
      Emul skip (· = ·) (R'.chDone.eval (.cons s' (.cons b .nil)))
        (R.chDone.eval (.cons s (.cons b .nil))))
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (fuel : ℕ) (dflt : aOut.denote) :
    Emul skip (fun cm' cm => cm'.1 = cm.1 ∧ MidRel Rπ Rσ cm'.2 cm.2)
      (R'.eval1 A x fuel dflt) (R.eval1 A x fuel dflt) := by
  unfold TwoStageCostedReduction.eval1
  refine hInit.bind fun p' p hp => ?_
  rcases p' with ⟨a', s'⟩
  rcases p with ⟨a, s⟩
  obtain ⟨h1, h2⟩ := hp
  dsimp only at h1 h2 ⊢
  subst h1
  refine (run1 R' R Rπ Rσ hCoin hPre dflt (A a') fuel s' s h2).bind fun m' m hm => ?_
  cases hm with
  | done b hs =>
    dsimp only
    exact (hChDone _ _ b hs).bind fun c' c hc => .pure ⟨hc, .done b hs⟩
  | paused t c k hp hs =>
    dsimp only
    exact .pure ⟨rfl, .paused t c k hp hs⟩

/-- **Two-stage `eval2` emulation** from `MidRel`-related stage-1 outcomes and per-step
emulations of `resume`, `handlePost`, `finish`. -/
theorem twoStageEval2 {O' O : Ops S} {I' I : Iface S T} {ch rIn2 : Ty S}
    (R' : TwoStageCostedReduction O' I' G C rIn aIn aOut ch rIn2 out)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (Rπ : R'.π.denote → R.π.denote → Prop) (Rσ : R'.σ.denote → R.σ.denote → Prop)
    (hCoin : ∀ n, Emul skip (· = ·) (I'.fwdU n) (I.fwdU n))
    (hResume : ∀ s' s p' p y, Rσ s' s → Rπ p' p →
      Emul skip (StRel Rσ) (R'.resume.eval (.cons s' (.cons p' (.cons y .nil))))
        (R.resume.eval (.cons s (.cons p (.cons y .nil)))))
    (hPost : ∀ s' s q, Rσ s' s →
      Emul skip (StRel Rσ) (R'.handlePost.eval (.cons s' (.cons q .nil)))
        (R.handlePost.eval (.cons s (.cons q .nil))))
    (hFinish : ∀ s' s b y, Rσ s' s →
      Emul skip (· = ·) (R'.finish.eval (.cons s' (.cons b (.cons y .nil))))
        (R.finish.eval (.cons s (.cons b (.cons y .nil)))))
    {m' : Mid G aOut.denote R'.π.denote R'.σ.denote ch.denote}
    {m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote} (hm : MidRel Rπ Rσ m' m)
    (y : rIn2.denote) (fuel : ℕ) (dflt : aOut.denote) :
    Emul skip (· = ·) (R'.eval2 m' y fuel dflt) (R.eval2 m y fuel dflt) := by
  unfold TwoStageCostedReduction.eval2
  cases hm with
  | done b hs =>
    simp only [pure_bind]
    exact hFinish _ _ b y hs
  | paused t c k hp hs =>
    dsimp only
    refine (hResume _ _ _ _ y hs hp).bind fun r' r hr => ?_
    rcases r' with ⟨v', s'₁⟩
    rcases r with ⟨v, s₁⟩
    obtain ⟨h1, h2⟩ := hr
    dsimp only at h1 h2 ⊢
    subst h1
    refine (runFuel R'.handlePost R.handlePost Rσ hCoin hPost dflt (k (C.rdec t v')) fuel _ _
      h2).bind fun q' q hq => ?_
    rcases q' with ⟨b', t'⟩
    rcases q with ⟨b, t₁⟩
    obtain ⟨h3, h4⟩ := hq
    dsimp only at h3 h4 ⊢
    subst h3
    exact hFinish _ _ b' y h4

end Emul

/-- `PreRel` at equality is reflexive. -/
theorem PreRel.refl_eq {β χ π σ : Type} :
    ∀ a : (β × σ) ⊕ (χ × π × σ), PreRel (π' := π) (σ' := σ) (· = ·) (· = ·) a a
  | .inl _ => .inl ⟨rfl, rfl⟩
  | .inr _ => .inr ⟨rfl, rfl, rfl⟩

/-- `MidRel` at equality is reflexive. -/
theorem MidRel.refl_eq {α π σ χ : Type} :
    ∀ m : Mid G α π σ χ, MidRel (· = ·) (· = ·) m m
  | .done a _ => .done a rfl
  | .paused t c _ _ k => .paused t c k rfl rfl

/-- `MidRel` at equality is equality. -/
theorem MidRel.eq_of_eq {α π σ χ : Type} {m' m : Mid G α π σ χ}
    (h : MidRel (· = ·) (· = ·) m' m) : m' = m := by
  cases h with
  | done a hs => subst hs; rfl
  | paused t c k hp hs => subst hp; subst hs; rfl

/-- An equality emulation of `handlePre` outputs is a `PreRel (· = ·) (· = ·)` emulation. -/
theorem Emul.toPreRel_eq {skip : ι → Prop} {β χ π σ : Type}
    {x' x : OracleComp T ((β × σ) ⊕ (χ × π × σ))} (h : Emul skip (· = ·) x' x) :
    Emul skip (PreRel (· = ·) (· = ·)) x' x :=
  h.mono fun _ _ hp => hp ▸ PreRel.refl_eq _

/-! ### Structural relation on `Comp` programs

`CRel skip c' c` relates two programs over the same `Ops`/`Iface` that are syntactically equal up to
sub-programs whose evaluations are `Emul`-related in every environment (`atom`). This is how a
hoisted copy of a large arm (identical except for a few substituted helpers) is related to the
original without unfolding `Comp.eval` of the whole arm. -/

variable {O : Ops S} {I : Iface S T}

namespace Emul

variable {skip : ι → Prop}

theorem iterM {α : Type} {f' f : α → OracleComp T α} (hf : ∀ a, Emul skip (· = ·) (f' a) (f a)) :
    ∀ (n : ℕ) (a : α), Emul skip (· = ·) (ReductionDsl.iterM f' n a) (ReductionDsl.iterM f n a)
  | 0, _ => .pure rfl
  | n + 1, a => (hf a).bind fun b' _ hb => hb ▸ iterM hf n b'

theorem mapML {β γ : Type} {f' f : β → OracleComp T γ} (hf : ∀ x, Emul skip (· = ·) (f' x) (f x)) :
    ∀ l : List β, Emul skip (· = ·) (ReductionDsl.mapML f' l) (ReductionDsl.mapML f l)
  | [] => .pure rfl
  | x :: xs => (hf x).bind fun y' y hy => (mapML hf xs).bind fun ys' ys hys =>
      .pure (by rw [hy, hys])

theorem foldML {β γ : Type} {f' f : β → γ → OracleComp T γ}
    (hf : ∀ x acc, Emul skip (· = ·) (f' x acc) (f x acc)) :
    ∀ (b : γ) (l : List β), Emul skip (· = ·) (ReductionDsl.foldML f' b l) (ReductionDsl.foldML f b l)
  | _, [] => .pure rfl
  | b, x :: xs => (hf x b).bind fun b₁' _ hb => hb ▸ foldML hf b₁' xs

theorem consumeFirstML {β : Type} {p' p : β → OracleComp T Bool} (mark : β → β)
    (hp : ∀ x, Emul skip (· = ·) (p' x) (p x)) :
    ∀ l : List β, Emul skip (· = ·) (ReductionDsl.consumeFirstML p' mark l)
      (ReductionDsl.consumeFirstML p mark l)
  | [] => .pure rfl
  | x :: xs => by
    simp only [ReductionDsl.consumeFirstML]
    refine (hp x).bind fun b' b hb => ?_
    subst hb
    cases b'
    · simpa using (consumeFirstML mark hp xs).bind fun r' r hr => Emul.pure (skip := skip)
        (r := (· = ·)) (by rw [hr])
    · simpa using Emul.pure (skip := skip) (r := (· = ·)) rfl

end Emul

/-- Structural program relation; see the section docstring. -/
inductive CRel (skip : ι → Prop) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Comp O I Γ t → Prop
  | refl {Γ t} (c : Comp O I Γ t) : CRel skip c c
  | atom {Γ t} {c' c : Comp O I Γ t} :
      (∀ ρ, Emul skip (· = ·) (c'.eval ρ) (c.eval ρ)) → CRel skip c' c
  | bind {Γ t u} {c' c : Comp O I Γ t} {k' k : Comp O I (t :: Γ) u} :
      CRel skip c' c → CRel skip k' k → CRel skip (.bind c' k') (.bind c k)
  | ite {Γ t} (b : ReductionDsl.Expr O Γ .bool) {c' c d' d : Comp O I Γ t} :
      CRel skip c' c → CRel skip d' d → CRel skip (.ite b c' d') (.ite b c d)
  | caseOpt {Γ t u} (e : ReductionDsl.Expr O Γ (.opt t)) {n' n : Comp O I Γ u}
      {s' s : Comp O I (t :: Γ) u} :
      CRel skip n' n → CRel skip s' s → CRel skip (.caseOpt e n' s') (.caseOpt e n s)
  | caseSum {Γ t u v} (e : ReductionDsl.Expr O Γ (.sum t u)) {l' l : Comp O I (t :: Γ) v}
      {r' r : Comp O I (u :: Γ) v} :
      CRel skip l' l → CRel skip r' r → CRel skip (.caseSum e l' r') (.caseSum e l r)
  | iter {Γ t} (n : ℕ) (e : ReductionDsl.Expr O Γ t) {b' b : Comp O I (t :: Γ) t} :
      CRel skip b' b → CRel skip (.iter n e b') (.iter n e b)
  | findM {Γ t} (K : ℕ) (l : ReductionDsl.Expr O Γ (.list t)) {p' p : Comp O I (t :: Γ) .bool} :
      CRel skip p' p → CRel skip (.findM K l p') (.findM K l p)
  | anyM {Γ t} (K : ℕ) (l : ReductionDsl.Expr O Γ (.list t)) {p' p : Comp O I (t :: Γ) .bool} :
      CRel skip p' p → CRel skip (.anyM K l p') (.anyM K l p)
  | mapM {Γ t u} (K : ℕ) (l : ReductionDsl.Expr O Γ (.list t)) {f' f : Comp O I (t :: Γ) u} :
      CRel skip f' f → CRel skip (.mapM K l f') (.mapM K l f)
  | consumeFirstM {Γ t} (K : ℕ) (l : ReductionDsl.Expr O Γ (.list t))
      {p' p : Comp O I (t :: Γ) .bool} (mk : ReductionDsl.Expr O (t :: Γ) t) :
      CRel skip p' p → CRel skip (.consumeFirstM K l p' mk) (.consumeFirstM K l p mk)
  | foldM {Γ t u} (K : ℕ) (l : ReductionDsl.Expr O Γ (.list t)) (z : ReductionDsl.Expr O Γ u)
      {f' f : Comp O I (t :: u :: Γ) u} :
      CRel skip f' f → CRel skip (.foldM K l z f') (.foldM K l z f)

/-- `CRel`-related programs have `Emul`-related evaluations in every environment. -/
theorem CRel.eval {skip : ι → Prop} {Γ : List (Ty S)} {t : Ty S} {c' c : Comp O I Γ t}
    (h : CRel skip c' c) : ∀ ρ, Emul skip (· = ·) (c'.eval ρ) (c.eval ρ) := by
  induction h with
  | refl c => exact fun ρ => Emul.rfl' _
  | atom h => exact h
  | bind _ _ ihc ihk =>
    intro ρ
    simp only [Comp.eval]
    exact (ihc ρ).bind fun x' x hx => hx ▸ ihk (.cons x' ρ)
  | ite b _ _ ihc ihd =>
    intro ρ
    simp only [Comp.eval]
    cases b.eval ρ
    · simpa using ihd ρ
    · simpa using ihc ρ
  | caseOpt e _ _ ihn ihs =>
    intro ρ
    simp only [Comp.eval]
    cases e.eval ρ with
    | none => exact ihn ρ
    | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihl ihr =>
    intro ρ
    simp only [Comp.eval]
    cases e.eval ρ with
    | inl x => exact ihl (.cons x ρ)
    | inr y => exact ihr (.cons y ρ)
  | iter n e _ ih =>
    intro ρ
    simp only [Comp.eval]
    exact Emul.iterM (fun a => ih (.cons a ρ)) n _
  | findM K l _ ih =>
    intro ρ
    simp only [Comp.eval]
    exact Emul.findML_same (fun x => ih (.cons x ρ)) _
  | anyM K l _ ih =>
    intro ρ
    simp only [Comp.eval]
    exact Emul.anyML_same (fun x => ih (.cons x ρ)) _
  | mapM K l _ ih =>
    intro ρ
    simp only [Comp.eval]
    exact Emul.mapML (fun x => ih (.cons x ρ)) _
  | consumeFirstM K l mk _ ih =>
    intro ρ
    simp only [Comp.eval]
    exact Emul.consumeFirstML _ (fun x => ih (.cons x ρ)) _
  | foldM K l z _ ih =>
    intro ρ
    simp only [Comp.eval]
    exact Emul.foldML (fun x acc => ih (.cons x (.cons acc ρ))) _ _

/-- Structural program relation for the advantage side: like `CRel`, but atoms are related by
equality after re-interpretation by `φ` (e.g. pure primitive elimination). Only the control
constructors needed to reach substituted helpers are included; any other common sub-program is
`refl`. -/
inductive CElim (φ : QueryImpl T (OracleComp T)) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Comp O I Γ t → Prop
  | refl {Γ t} (c : Comp O I Γ t) : CElim φ c c
  | atom {Γ t} {c' c : Comp O I Γ t} :
      (∀ ρ, simulateQ φ (c'.eval ρ) = simulateQ φ (c.eval ρ)) → CElim φ c' c
  | bind {Γ t u} {c' c : Comp O I Γ t} {k' k : Comp O I (t :: Γ) u} :
      CElim φ c' c → CElim φ k' k → CElim φ (.bind c' k') (.bind c k)
  | ite {Γ t} (b : ReductionDsl.Expr O Γ .bool) {c' c d' d : Comp O I Γ t} :
      CElim φ c' c → CElim φ d' d → CElim φ (.ite b c' d') (.ite b c d)
  | caseOpt {Γ t u} (e : ReductionDsl.Expr O Γ (.opt t)) {n' n : Comp O I Γ u}
      {s' s : Comp O I (t :: Γ) u} :
      CElim φ n' n → CElim φ s' s → CElim φ (.caseOpt e n' s') (.caseOpt e n s)
  | caseSum {Γ t u v} (e : ReductionDsl.Expr O Γ (.sum t u)) {l' l : Comp O I (t :: Γ) v}
      {r' r : Comp O I (u :: Γ) v} :
      CElim φ l' l → CElim φ r' r → CElim φ (.caseSum e l' r') (.caseSum e l r)

/-- `CElim`-related programs have equal `φ`-re-interpreted evaluations in every environment. -/
theorem CElim.eval {φ : QueryImpl T (OracleComp T)} {Γ : List (Ty S)} {t : Ty S}
    {c' c : Comp O I Γ t} (h : CElim φ c' c) :
    ∀ ρ, simulateQ φ (c'.eval ρ) = simulateQ φ (c.eval ρ) := by
  induction h with
  | refl c => exact fun _ => rfl
  | atom h => exact h
  | bind _ _ ihc ihk =>
    intro ρ
    simp only [Comp.eval, simulateQ_bind]
    rw [ihc ρ]
    congr 1; funext x; exact ihk (.cons x ρ)
  | ite b _ _ ihc ihd =>
    intro ρ
    simp only [Comp.eval]
    cases b.eval ρ
    · simpa using ihd ρ
    · simpa using ihc ρ
  | caseOpt e _ _ ihn ihs =>
    intro ρ
    simp only [Comp.eval]
    cases e.eval ρ with
    | none => exact ihn ρ
    | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihl ihr =>
    intro ρ
    simp only [Comp.eval]
    cases e.eval ρ with
    | inl x => exact ihl (.cons x ρ)
    | inr y => exact ihr (.cons y ρ)

end Costed

end Computational.Proofs.ReductionDsl.QueryEmul
