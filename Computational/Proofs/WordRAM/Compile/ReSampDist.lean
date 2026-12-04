/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import
public import VCVio.EvalDist.EvalDistEq  -- proof-setup: allow-public-import

/-!
# Sampler re-implementation (`reSampC`): distribution transfer (lane L1, S1)

Untrusted. If every re-implemented sampler `f s x` is equal in distribution to `I.smp.samp s x`,
then running `reSampC f c` and `c` under **any** stateful implementation
`impl : QueryImpl T (StateT σ ProbComp)` of the target spec whose coins are uniform and
state-preserving gives outputs that are equal in distribution, from every start state.

* `CoinUnif coin impl`: the coin forwarder `coin` is, under `impl`, a uniform draw that leaves the
  state alone.
* `DEqS coin a b`: `a` and `b` are equal in distribution under every `CoinUnif` implementation,
  from every state. It is closed under `bind`, `map`, and the DSL's loop combinators.
* `eval_reSampC` (DSL level, coins via `I.fwdU`) and `wireEval_reSampC` (wire level, coins via
  `wireCoins I`).
* `eval_reSampR`: the same for a single-stage reduction run around an arbitrary adversary.
* Plain `ProbComp` special case: `DEqS.probComp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.ReSampDist

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface CostedReduction GameCodec iterM findML
  anyML mapML consumeFirstML foldML handlerImpl)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireCoins wireEval)

/-! ## The relation -/

section Generic

variable {ι' : Type} {T' : OracleSpec ι'}

/-- Under `impl`, every coin forwarded by `coin` is a uniform draw that leaves the state alone. -/
@[expose] def CoinUnif (coin : QueryImpl unifSpec (OracleComp T')) {σ : Type}
    (impl : QueryImpl T' (StateT σ ProbComp)) : Prop :=
  ∀ (n : ℕ) (s : σ), (simulateQ impl (coin n)).run s =ᵈ ((fun u => (u, s)) <$> $[0..n])

/-- Equality in distribution under every `CoinUnif` stateful implementation, from every state. -/
@[expose] def DEqS (coin : QueryImpl unifSpec (OracleComp T')) {α : Type}
    (a b : OracleComp T' α) : Prop :=
  ∀ (σ : Type) (impl : QueryImpl T' (StateT σ ProbComp)), CoinUnif coin impl →
    ∀ s : σ, (simulateQ impl a).run s =ᵈ (simulateQ impl b).run s

variable {coin : QueryImpl unifSpec (OracleComp T')}

theorem DEqS.refl {α : Type} (a : OracleComp T' α) : DEqS coin a a :=
  fun _ _ _ _ => EvalDistEq.refl _

theorem DEqS.symm {α : Type} {a b : OracleComp T' α} (h : DEqS coin a b) : DEqS coin b a :=
  fun σ impl hc s => (h σ impl hc s).symm

theorem DEqS.trans {α : Type} {a b c : OracleComp T' α} (h₁ : DEqS coin a b)
    (h₂ : DEqS coin b c) : DEqS coin a c :=
  fun σ impl hc s => (h₁ σ impl hc s).trans (h₂ σ impl hc s)

theorem DEqS.bind {α β : Type} {a b : OracleComp T' α} {f g : α → OracleComp T' β}
    (h : DEqS coin a b) (hfg : ∀ x, DEqS coin (f x) (g x)) : DEqS coin (a >>= f) (b >>= g) := by
  intro σ impl hc s
  simp only [simulateQ_bind, StateT.run_bind]
  exact EvalDistEq.bind (h σ impl hc s) fun p => hfg p.1 σ impl hc p.2

theorem DEqS.map {α β : Type} {a b : OracleComp T' α} (h : DEqS coin a b) (f : α → β) :
    DEqS coin (f <$> a) (f <$> b) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact h.bind fun x => DEqS.refl _

/-- A coin-only computation simulated through `coin` is, under a `CoinUnif` implementation, the
computation itself paired with the unchanged state. -/
theorem sim_coin {σ : Type} {impl : QueryImpl T' (StateT σ ProbComp)} (hc : CoinUnif coin impl)
    {α : Type} (p : ProbComp α) (s : σ) :
    (simulateQ impl (simulateQ coin p)).run s =ᵈ ((fun x => (x, s)) <$> p) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t oa ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    refine (EvalDistEq.bind (hc t s) fun p => ih p.1 p.2).trans ?_
    simp only [map_bind, bind_map_left, ProbComp.uniformFin_def]
    exact EvalDistEq.refl _

/-- Coin-only computations equal in distribution stay so when simulated through `coin`. -/
theorem DEqS.simCoin {α : Type} {p q : ProbComp α} (h : p =ᵈ q) :
    DEqS coin (simulateQ coin p) (simulateQ coin q) := fun _ _ hc s =>
  (sim_coin hc p s).trans ((h.map _).trans (sim_coin hc q s).symm)

/-! ### Loop combinators -/

theorem DEqS.iterM {α : Type} {f g : α → OracleComp T' α} (h : ∀ a, DEqS coin (f a) (g a)) :
    ∀ (n : ℕ) (a : α), DEqS coin (iterM f n a) (iterM g n a)
  | 0, _ => by simp only [ReductionDsl.iterM]; exact DEqS.refl _
  | n + 1, a => by simp only [ReductionDsl.iterM]; exact (h a).bind fun b => DEqS.iterM h n b

theorem DEqS.findML {α : Type} {p q : α → OracleComp T' Bool} (h : ∀ a, DEqS coin (p a) (q a)) :
    ∀ l : List α, DEqS coin (findML p l) (findML q l)
  | [] => by simp only [ReductionDsl.findML]; exact DEqS.refl _
  | x :: xs => by
    simp only [ReductionDsl.findML]
    refine (h x).bind fun b => ?_
    cases b
    · simpa using DEqS.findML h xs
    · simpa using DEqS.refl _

theorem DEqS.anyML {α : Type} {p q : α → OracleComp T' Bool} (h : ∀ a, DEqS coin (p a) (q a)) :
    ∀ l : List α, DEqS coin (anyML p l) (anyML q l)
  | [] => by simp only [ReductionDsl.anyML]; exact DEqS.refl _
  | x :: xs => by
    simp only [ReductionDsl.anyML]
    refine (h x).bind fun b => ?_
    cases b
    · simpa using DEqS.anyML h xs
    · simpa using DEqS.refl _

theorem DEqS.mapML {α β : Type} {f g : α → OracleComp T' β} (h : ∀ a, DEqS coin (f a) (g a)) :
    ∀ l : List α, DEqS coin (mapML f l) (mapML g l)
  | [] => by simp only [ReductionDsl.mapML]; exact DEqS.refl _
  | x :: xs => by
    simp only [ReductionDsl.mapML]
    exact (h x).bind fun y => (DEqS.mapML h xs).bind fun ys => DEqS.refl _

theorem DEqS.consumeFirstML {α : Type} {p q : α → OracleComp T' Bool} (mark : α → α)
    (h : ∀ a, DEqS coin (p a) (q a)) :
    ∀ l : List α, DEqS coin (consumeFirstML p mark l) (consumeFirstML q mark l)
  | [] => by simp only [ReductionDsl.consumeFirstML]; exact DEqS.refl _
  | x :: xs => by
    simp only [ReductionDsl.consumeFirstML]
    refine (h x).bind fun b => ?_
    cases b
    · simpa using (DEqS.consumeFirstML mark h xs).map _
    · simpa using DEqS.refl _

theorem DEqS.foldML {α β : Type} {f g : α → β → OracleComp T' β}
    (h : ∀ a b, DEqS coin (f a b) (g a b)) :
    ∀ (b : β) (l : List α), DEqS coin (foldML f b l) (foldML g b l)
  | _, [] => by simp only [ReductionDsl.foldML]; exact DEqS.refl _
  | b, x :: xs => by
    simp only [ReductionDsl.foldML]
    exact (h x b).bind fun b' => DEqS.foldML h b' xs

/-! ### Plain `ProbComp` special case -/

/-- A stateless implementation viewed as a `StateT Unit` one. -/
@[expose] def liftImpl (impl : QueryImpl T' ProbComp) : QueryImpl T' (StateT Unit ProbComp) :=
  fun q => (StateT.lift (impl q) : StateT Unit ProbComp _)

theorem run_liftImpl (impl : QueryImpl T' ProbComp) {α : Type} (a : OracleComp T' α) (s : Unit) :
    (simulateQ (liftImpl impl) a).run s = (fun x => (x, s)) <$> simulateQ impl a := by
  induction a using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, liftImpl, StateT.run_lift,
      bind_assoc, pure_bind, ih, map_bind]

/-- **Plain `ProbComp` case**: for a stateless implementation whose coins are uniform, `DEqS`
gives equality in distribution of the simulated computations. -/
theorem DEqS.probComp {α : Type} {a b : OracleComp T' α} (h : DEqS coin a b)
    (impl : QueryImpl T' ProbComp) (hc : ∀ n, simulateQ impl (coin n) =ᵈ $[0..n]) :
    simulateQ impl a =ᵈ simulateQ impl b := by
  have hc' : CoinUnif coin (liftImpl impl) := fun n s => by
    rw [run_liftImpl]
    exact (hc n).map _
  have h' := h Unit (liftImpl impl) hc' ()
  rw [run_liftImpl, run_liftImpl] at h'
  simpa using h'.map Prod.fst

/-- Stateful simulation congruence: implementations agreeing pointwise up to `DEqS` give
`DEqS` runs, from every state. -/
theorem DEqS.simulateQ_run {κ' : Type} {G' : OracleSpec κ'} {σ' : Type}
    {impl₁ impl₂ : QueryImpl G' (StateT σ' (OracleComp T'))}
    (h : ∀ q s, DEqS coin ((impl₁ q).run s) ((impl₂ q).run s)) {α : Type}
    (oa : OracleComp G' α) (s : σ') :
    DEqS coin ((simulateQ impl₁ oa).run s) ((simulateQ impl₂ oa).run s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => exact DEqS.refl _
  | query_bind t oa ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    exact (h t s).bind fun p => ih p.1 p.2

end Generic

/-! ## DSL and wire level -/

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} (f : SampFn I)

/-- **DSL-level distribution transfer.** -/
theorem eval_reSampC (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) (ρ : Env Γ) :
    DEqS (fun n => I.fwdU n) ((reSampC f c).eval ρ) (c.eval ρ) := by
  induction c with
  | ret e => exact DEqS.refl _
  | bind c k ihc ihk => exact (ihc ρ).bind fun x => ihk (.cons x ρ)
  | ite b c d ihc ihd =>
    simp only [reSampC, Comp.eval]
    split
    · exact ihc ρ
    · exact ihd ρ
  | caseOpt e n s ihn ihs =>
    simp only [reSampC, Comp.eval]
    split
    · exact ihn ρ
    · exact ihs _
  | caseSum e l r ihl ihr =>
    simp only [reSampC, Comp.eval]
    split
    · exact ihl _
    · exact ihr _
  | sample s e => exact DEqS.simCoin (hf s (e.eval ρ))
  | query g e => exact DEqS.refl _
  | iter n e body ih => exact DEqS.iterM (fun a => ih (.cons a ρ)) n (e.eval ρ)
  | findM K l p ih => exact DEqS.findML (fun x => ih (.cons x ρ)) _
  | anyM K l p ih => exact DEqS.anyML (fun x => ih (.cons x ρ)) _
  | mapM K l g ih => exact DEqS.mapML (fun x => ih (.cons x ρ)) _
  | consumeFirstM K l p mk ih => exact DEqS.consumeFirstML _ (fun x => ih (.cons x ρ)) _
  | foldM K l z g ih => exact DEqS.foldML (fun x acc => ih (.cons x (.cons acc ρ))) _ _

/-! ## Reductions -/

section Red

variable {κ : Type} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out ch rIn2 : Ty S}

open _root_.ReductionDsl (TwoStageCostedReduction Mid runFuel)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)

/-- The query handler of a re-sampled handle computation. -/
theorem handlerImpl_reSampC (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) {σ : Ty S}
    (h : Comp O I [σ, C.Q] (.prod C.R σ)) (q : (unifSpec + G).Domain) (s : σ.denote) :
    DEqS (fun n => I.fwdU n) ((handlerImpl (C := C) (reSampC f h) q).run s)
      ((handlerImpl (C := C) h q).run s) := by
  rcases q with n | t
  · exact DEqS.refl _
  · exact (eval_reSampC f hf h _).bind fun _ => DEqS.refl _

/-- **Single-stage reduction**: running the re-sampled reduction around any adversary. -/
theorem eval_reSampR (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : CostedReduction O I G C rIn aIn aOut out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    DEqS (fun n => I.fwdU n) ((reSampR f R).eval A x) (R.eval A x) := by
  refine (eval_reSampC f hf R.init _).bind fun p => ?_
  rcases p with ⟨a, s⟩
  refine (DEqS.simulateQ_run (handlerImpl_reSampC f hf R.handle) (A a) s).bind fun p' => ?_
  rcases p' with ⟨b, s'⟩
  exact eval_reSampC f hf R.finish _

/-- Fuelled handler loop of a re-sampled handle computation. -/
theorem runFuel_reSampC (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) {σ : Ty S}
    (h : Comp O I [σ, C.Q] (.prod C.R σ)) {α : Type} (dflt : α)
    (oa : OracleComp (unifSpec + G) α) (fuel : ℕ) (s : σ.denote) :
    DEqS (fun n => I.fwdU n) (runFuel (C := C) (reSampC f h) dflt oa fuel s)
      (runFuel (C := C) h dflt oa fuel s) := by
  induction oa using OracleComp.inductionOn generalizing fuel s with
  | pure a => exact DEqS.refl _
  | query_bind t k ih =>
    rcases t with n | t
    · exact (DEqS.refl _).bind fun u => ih u fuel s
    · cases fuel with
      | zero => exact DEqS.refl _
      | succ fuel => exact (eval_reSampC f hf h _).bind fun p => ih _ fuel p.2

/-- Stage-1 loop of a re-sampled two-stage reduction. -/
theorem run1_reSampR2 (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) {α : Type} (dflt : α)
    (oa : OracleComp (unifSpec + G) α) (fuel : ℕ) (s : R.σ.denote) :
    DEqS (fun n => I.fwdU n) ((reSampR2 f R).run1 dflt oa fuel s) (R.run1 dflt oa fuel s) := by
  induction oa using OracleComp.inductionOn generalizing fuel s with
  | pure a => exact DEqS.refl _
  | query_bind t k ih =>
    rcases t with n | t
    · exact (DEqS.refl _).bind fun u => ih u fuel s
    · cases fuel with
      | zero => exact DEqS.refl _
      | succ fuel =>
        refine (eval_reSampC f hf R.handlePre _).bind fun r => ?_
        rcases r with ⟨v, s'⟩ | ⟨c, p, s'⟩
        · exact ih _ fuel s'
        · exact DEqS.refl _

/-- **Two-stage reduction, stage 1.** -/
theorem eval1_reSampR2 (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    DEqS (fun n => I.fwdU n) ((reSampR2 f R).eval1 A x fuel dflt) (R.eval1 A x fuel dflt) := by
  refine (eval_reSampC f hf R.init _).bind fun p => ?_
  rcases p with ⟨a, s⟩
  refine (run1_reSampR2 f hf R dflt (A a) fuel s).bind fun m => ?_
  rcases m with ⟨b, s'⟩ | ⟨t, c, p, s', k⟩
  · exact (eval_reSampC f hf R.chDone _).bind fun _ => DEqS.refl _
  · exact DEqS.refl _

/-- **Two-stage reduction, stage 2**, from any stage-1 state. -/
theorem eval2_reSampR2 (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    DEqS (fun n => I.fwdU n) ((reSampR2 f R).eval2 m y fuel dflt) (R.eval2 m y fuel dflt) := by
  rcases m with ⟨b, s⟩ | ⟨t, c, p, s, k⟩
  · exact eval_reSampC f hf R.finish _
  · unfold TwoStageCostedReduction.eval2
    refine (eval_reSampC f hf R.resume _).bind fun q => ?_
    rcases q with ⟨v, s'⟩
    refine (runFuel_reSampC f hf R.handlePost dflt _ fuel s').bind fun r => ?_
    rcases r with ⟨b, s''⟩
    exact eval_reSampC f hf R.finish _

end Red

end Computational.Proofs.WordRAM.Compile.ReSampDist
