/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer  -- proof-setup: allow-public-import

/-!
# Two-stage query-budget caps (`QueryCapTransfer2`, L5)

Untrusted, proofs only. The two-stage counterpart of `QueryCapTransfer.compileRedB_capQ_game_eq`
for the `KemShCr` / `AeadIndCpa` style adversaries, where **each stage** is capped separately with
a fresh budget (`capQ ps b₁ d` on Stage 1, `capQ ps b₂ d` on Stage 2).

* **`bind_run'_eq_of_coup_implA`**: coupling transport. A coupling under the restricted
  implementation `liftImpl (implA I A)` becomes, for every stateful implementation answering inside
  `A` on `Inv` and every `Inv` state, an equality of the final-state-discarding runs followed by any
  continuations agreeing on related pairs. (Stage 1 of a capped two-stage adversary is run against
  the *stateful* capped challenger, which the stateless `Coup` theory does not cover directly.)
* **`compileRed2B_capQ_game_eq`**: under any target implementation `impl` answering inside `A`
  (and defaults `d` answering inside `A`), the per-stage capped compiled two-stage transducer agrees
  with the DSL two-stage reduction inside any continuation `Φ` that only looks at Stage 2 through
  `simulateQ impl` on `YOK` inputs, provided the DSL stages meet their caps.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.QueryCapTransfer2

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec RAMMacros RAMSnapshot TwoStageWireSpec)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec TwoStageCostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireBridge AnsPred ansGuard)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv simulateQ_ansGuard_run_inv)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.StatefulChal (wireSpecA implA answersIn_implA unguard
  unguard_compose run_eq_of_implA)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.TwoStage (simulateQ_wireEval1 simulateQ_wireEval2
  optionT_lift_inj')
open Computational.Proofs.WordRAM.Compile.CompileSim2 (simOpt support_simulateQ_opt_subset
  AnswersInOpt answersInOpt_liftImpl AllGameQueries compileRed2B RedHoles2NYB Stage1RelQ
  compileRed2B_eval1Kernel_coup_optNQ compileRed2B_eval2_eq_atQY)
open _root_.MainSecurity (capQ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (capChal simulateQ_capQ capQ_eq_self
  simulateQ_capQ_eq_of_stateful answersInSInv_capChal)

/-! ## 1. Coupling transport to stateful implementations -/

section Transport

theorem simOpt_map' {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (so : QueryImpl spec₁ (OptionT (OracleComp spec₂))) {α β : Type} (f : α → β)
    (J : OptionT (OracleComp spec₁) α) :
    f <$> simOpt so J = simOpt so (f <$> J) := by
  apply OptionT.ext
  simp only [simOpt, OptionT.run_map, OptionT.run_mk, simulateQ_map, Functor.map_map]
  congr 1
  funext o
  rcases o with _ | (_ | a) <;> rfl

theorem simOpt_lift' {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (so : QueryImpl spec₁ (OptionT (OracleComp spec₂))) {α : Type} (X : OracleComp spec₁ α) :
    simOpt so (OptionT.lift X) = simulateQ so X := by
  apply OptionT.ext
  have hrl : (OptionT.lift X).run = some <$> X := by
    simp [OptionT.run_lift, map_eq_bind_pure_comp]
  rw [simOpt, OptionT.run_mk, hrl, simulateQ_map, OptionT.run_map, Functor.map_map]
  conv_rhs => rw [← id_map (simulateQ so X).run]
  congr 1
  funext o
  cases o <;> rfl

theorem mem_support_simOpt' {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (so : QueryImpl spec₁ (OptionT (OracleComp spec₂))) {α : Type}
    (J : OptionT (OracleComp spec₁) α) {p : α}
    (hp : some p ∈ support (simOpt so J).run) : some p ∈ support J.run := by
  simp only [simOpt, OptionT.run_mk, support_map, Set.mem_image] at hp
  obtain ⟨oo, hoo, hjoin⟩ := hp
  rcases oo with _ | (_ | p') <;> simp [Option.join] at hjoin
  subst hjoin
  exact support_simulateQ_opt_subset so J.run hoo

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- **Coupling transport to stateful implementations.** A coupling under `liftImpl (implA I A)`
gives, from every `Inv` state, equal final-state-discarding runs under every stateful `impl`
answering inside `A` on `Inv`, followed by continuations that agree on related pairs. -/
theorem bind_run'_eq_of_coup_implA (A : AnsPred I) {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec'))) (Inv : σ → Prop)
    (hA : AnswersInSInv impl A Inv) {α β γ : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + wireSpec I) α} {Y : OracleComp (unifSpec + wireSpec I) β}
    (hC : Coup Rel (simulateQ (liftImpl (implA I A)) X) (simulateQ (liftImpl (implA I A)) Y))
    (s : σ) (hs : Inv s) (f : α → OracleComp spec' γ) (g : β → OracleComp spec' γ)
    (hfg : ∀ a b, Rel a b → f a = g b) :
    (simulateQ impl X).run' s >>= f = (simulateQ impl Y).run' s >>= g := by
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hC
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
  let K : OracleComp (unifSpec + wireSpec I) (Option (α × β)) := (simOpt (unguard I A) J).run
  have hproj : ∀ {δ : Type} (pr : α × β → δ) (Z0 : OracleComp (unifSpec + wireSpec I) δ),
      pr <$> J = OptionT.lift (simulateQ (implA I A) Z0) →
      Option.map pr <$> K = (simulateQ (ansGuard I A) Z0).run := by
    intro δ pr Z0 hpr
    have h1 : pr <$> simOpt (unguard I A) J = simulateQ (ansGuard I A) Z0 := by
      rw [simOpt_map', hpr, simOpt_lift', ← QueryImpl.simulateQ_compose, unguard_compose]
    have h2 := congrArg OptionT.run h1
    rwa [OptionT.run_map] at h2
  let Z := (simulateQ impl K).run s
  have hZ : ∀ {δ : Type} (pr : α × β → δ) (Z0 : OracleComp (unifSpec + wireSpec I) δ),
      pr <$> J = OptionT.lift (simulateQ (implA I A) Z0) →
      (fun z : Option (α × β) × σ => (z.1.map pr, z.2)) <$> Z =
        (fun p => (some p.1, p.2)) <$> (simulateQ impl Z0).run s := by
    intro δ pr Z0 hpr
    have h := congrArg (fun z => (simulateQ impl z).run s) (hproj pr Z0 hpr)
    simp only [simulateQ_map, StateT.run_map] at h
    rw [h, simulateQ_ansGuard_run_inv impl A Inv hA _ s hs]
  have hZX := hZ Prod.fst X hJ1
  have hZY := hZ Prod.snd Y hJ2
  have hrw : ∀ {δ : Type} (Z0 : OracleComp (unifSpec + wireSpec I) δ) (h : δ → OracleComp spec' γ)
      (D : OracleComp spec' γ),
      (simulateQ impl Z0).run' s >>= h =
        ((fun p => (some p.1, p.2)) <$> (simulateQ impl Z0).run s) >>=
          fun o : Option δ × σ => o.1.elim D h := by
    intro δ Z0 h D
    rw [StateT.run'_eq, bind_map_left, bind_map_left]
    rfl
  let D : OracleComp spec' γ := (simulateQ impl X).run' s >>= f
  rw [hrw X f D, hrw Y g D, ← hZX, ← hZY, bind_map_left, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun z hz => ?_
  rcases hzo : z.1 with _ | ⟨a, b⟩
  · exfalso
    have hm : (z.1.map Prod.fst, z.2) ∈
        support ((fun z : Option (α × β) × σ => (z.1.map Prod.fst, z.2)) <$> Z) := by
      rw [support_map]; exact Set.mem_image_of_mem _ hz
    rw [hZX, support_map] at hm
    obtain ⟨p, -, hp⟩ := hm
    rw [hzo] at hp
    simp at hp
  · have hzK : z.1 ∈ support K := by
      have hz' : z.1 ∈ support ((simulateQ impl K).run' s) := by
        rw [StateT.run'_eq, support_map]
        exact Set.mem_image_of_mem _ hz
      exact support_simulateQ_run'_subset (n := OracleComp spec') impl K s hz'
    rw [hzo] at hzK
    exact hfg a b (hJR (a, b) (mem_support_simOpt' (unguard I A) J hzK))

end Transport

/-! ## 2. Two-stage capped game equality for `compileRed2B` -/

section TwoStage

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S} {k : ℕ}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Two-stage cap transfer for `compileRed2B`.** Each stage of the compiled transducer is capped
separately (`capQ ps b₁ d` on Stage 1, `capQ ps b₂ d` on every Stage-2 call). Under any target
implementation `impl` answering inside `A` (with defaults `d` inside `A`), the capped compiled
stages agree with the DSL stages inside any continuation `Φ` that observes Stage 2 only through
`simulateQ impl` on `YOK` inputs, provided the DSL Stage 1 meets the caps `b₁` and every DSL Stage-2
call meets the caps `b₂`. -/
theorem compileRed2B_capQ_game_eq {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {YOK : rIn2.denote → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote)
    (h : RedHoles2NYB B w M enc A Q_in YOK E EC R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (hbr₁ : ws.bridge₁.toQueryImpl = wireBridge I) (hbr₂ : ws.bridge₂.toQueryImpl = wireBridge I)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, AllGameQueries Q_in (Adv a))
    {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl T (OracleComp spec'))
    (ps : Fin k → ι → Bool) (b₁ b₂ : Fin k → ℕ) (d : (i : ι) → T i)
    (hd : ∀ g x, A g x (I.dec g x (d (I.enc g x))))
    (himpl : ∀ g x u, u ∈ support (impl (I.enc g x)) → A g x (I.dec g x u))
    (hY₁ : ∀ j, IsQueryBoundP (R.eval1 Adv x q₁ ws.cAOut.defaultVal)
      (fun i => ps j i = true) (b₁ j))
    (hY₂ : ∀ m y, YOK y → ∀ j, IsQueryBoundP (R.eval2 m y q₂ ws.cAOut.defaultVal)
      (fun i => ps j i = true) (b₂ j))
    {β : Type} (Φ : ch.denote → (rIn2.denote → OracleComp T out.denote) → OracleComp spec' β)
    (hΦ : ∀ c f g, (∀ y, YOK y → simulateQ impl (f y) = simulateQ impl (g y)) → Φ c f = Φ c g) :
    (simulateQ impl (capQ ps b₁ d ((compileRed2B B w E EC R rc).eval1 w M ws Adv x q₁)) >>= fun o =>
        Φ o.1 fun y => capQ ps b₂ d ((compileRed2B B w E EC R rc).eval2 w M ws o.2 y q₂)) =
      (simulateQ impl (R.eval1 Adv x q₁ ws.cAOut.defaultVal) >>= fun o =>
        Φ o.1 fun y => R.eval2 o.2 y q₂ ws.cAOut.defaultVal) := by
  have hA := answersInSInv_capChal ps d impl A hd himpl
  have hAimpl : AnswersInOpt (liftImpl (implA I A)) A :=
    answersInOpt_liftImpl _ A (answersIn_implA A)
  -- Stage 1, compiled side, as a stateful wire-level run.
  have hL : simulateQ impl (capQ ps b₁ d ((compileRed2B B w E EC R rc).eval1 w M ws Adv x q₁)) =
      (simulateQ (capChal ps d impl ∘ₛ wireBridge I)
        ((compileRed2B B w E EC R rc).eval1Kernel w M ws Adv x q₁)).run' b₁ := by
    rw [simulateQ_capQ, QueryImpl.simulateQ_compose]
    change (simulateQ (capChal ps d impl) (simulateQ ws.bridge₁.toQueryImpl
      ((compileRed2B B w E EC R rc).eval1Kernel w M ws Adv x q₁))).run' b₁ = _
    rw [hbr₁]
  -- Stage 1, DSL side: uncap (the DSL stage meets the caps), then go to the wire level.
  have hR : simulateQ impl (R.eval1 Adv x q₁ ws.cAOut.defaultVal) =
      (simulateQ (capChal ps d impl ∘ₛ wireBridge I)
        (Computational.Proofs.WordRAM.Compile.TwoStage.wireEval1 R Adv x q₁
          ws.cAOut.defaultVal)).run' b₁ := by
    conv_lhs => rw [← capQ_eq_self ps b₁ d _ hY₁]
    rw [simulateQ_capQ, QueryImpl.simulateQ_compose, simulateQ_wireEval1]
  rw [hL, hR]
  refine bind_run'_eq_of_coup_implA A _ (fun _ => True) hA
    (compileRed2B_eval1Kernel_coup_optNQ R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x h hB hw
      (liftImpl (implA I A)) hAimpl Adv hAdv) b₁ trivial _ _ fun p q hpq => ?_
  rw [hpq.1]
  refine hΦ q.1 _ _ fun y hy => ?_
  refine simulateQ_capQ_eq_of_stateful ps b₂ d impl _ _ ?_ (hY₂ q.2 y hy)
  have hK0 := (compileRed2B_eval2_eq_atQY R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x h hB
    hw hbr₂ (liftImpl (implA I A)) hAimpl p.2 q.2 hpq.2 y hy).eq
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hK0
  have hK := optionT_lift_inj' hK0
  have hRun := run_eq_of_implA A (capChal ps d impl ∘ₛ wireBridge I) (fun _ => True) hA
    ws.cOut.defaultVal hK b₂ trivial
  rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireEval2] at hRun
  change (simulateQ (capChal ps d impl) (simulateQ ws.bridge₂.toQueryImpl
    ((compileRed2B B w E EC R rc).eval2Kernel w M ws p.2 y q₂))).run b₂ = _
  rwa [hbr₂]

end TwoStage

end Computational.Proofs.WordRAM.Form1.QueryCapTransfer2
