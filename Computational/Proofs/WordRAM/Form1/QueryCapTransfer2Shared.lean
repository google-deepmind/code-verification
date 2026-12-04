/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer2  -- proof-setup: allow-public-import

/-!
# Two-stage query caps with a **shared** budget (SC2)

Untrusted, proofs only. `QueryCapTransfer2.compileRed2B_capQ_game_eq` caps each stage of a
compiled two-stage transducer with its own budget. The trusted two-stage adversary maps
(`runAdv2`/`runCoin2`) instead apply **one** `capQ` to the whole run
`eval1 >>= fun r => eval2 r.2 y`, so the budget left after Stage 1 is what Stage 2 gets.

* `bind_run_eq_of_coup_implA`: the state-keeping form of `bind_run'_eq_of_coup_implA`. The
  continuations see the final state of the stateful run, and agree on related pairs at every state.
* `compileRed2B_capQ_shared_eq`: under any target `impl` answering inside `A` (defaults `d` inside
  `A`), one shared cap over the compiled `eval1 >>= eval2 · y` gives the uncapped DSL
  `R.eval1 >>= R.eval2 · y`, provided the DSL run meets the caps and `YOK y`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.QueryCapTransfer2Shared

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
  AnswersInOpt answersInOpt_liftImpl AllGameQueries compileRed2B RedHoles2NYB
  compileRed2B_eval1Kernel_coup_optNQ compileRed2B_eval2_eq_atQY)
open _root_.MainSecurity (capQ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (capChal simulateQ_capQ capQ_eq_self
  answersInSInv_capChal)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer2 (simOpt_map' simOpt_lift'
  mem_support_simOpt')

/-! ## 1. State-keeping coupling transport -/

section Transport

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- **State-keeping coupling transport.** As `bind_run'_eq_of_coup_implA`, but the continuations
receive the final state of the stateful run. -/
theorem bind_run_eq_of_coup_implA (A : AnsPred I) {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec'))) (Inv : σ → Prop)
    (hA : AnswersInSInv impl A Inv) {α β γ : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + wireSpec I) α} {Y : OracleComp (unifSpec + wireSpec I) β}
    (hC : Coup Rel (simulateQ (liftImpl (implA I A)) X) (simulateQ (liftImpl (implA I A)) Y))
    (s : σ) (hs : Inv s) (f : α × σ → OracleComp spec' γ) (g : β × σ → OracleComp spec' γ)
    (hfg : ∀ a b s', Rel a b → f (a, s') = g (b, s')) :
    (simulateQ impl X).run s >>= f = (simulateQ impl Y).run s >>= g := by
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
  have hrw : ∀ {δ : Type} (Z0 : OracleComp (unifSpec + wireSpec I) δ)
      (h : δ × σ → OracleComp spec' γ) (D : OracleComp spec' γ),
      (simulateQ impl Z0).run s >>= h =
        ((fun p => (some p.1, p.2)) <$> (simulateQ impl Z0).run s) >>=
          fun o : Option δ × σ => o.1.elim D fun a => h (a, o.2) := by
    intro δ Z0 h D
    rw [bind_map_left]
    rfl
  let D : OracleComp spec' γ := (simulateQ impl X).run s >>= f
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
    simp only [Option.map_some, Option.elim_some]
    exact hfg a b z.2 (hJR (a, b) (mem_support_simOpt' (unguard I A) J hzK))

end Transport

/-! ## 2. Shared-budget capped game equality for `compileRed2B` -/

section Shared

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S} {k : ℕ}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Shared-budget two-stage cap transfer for `compileRed2B`.** One cap `capQ ps b d` over the
whole compiled run `eval1 >>= fun o => eval2 o.2 y` (Stage 2 gets the budget left by Stage 1)
agrees, under any `impl` answering inside `A`, with the uncapped DSL run, provided the DSL run
meets the caps `b` and `YOK y`. -/
theorem compileRed2B_capQ_shared_eq {B w : Nat} {M : RAMMacros}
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
    (ps : Fin k → ι → Bool) (b : Fin k → ℕ) (d : (i : ι) → T i)
    (hd : ∀ g x, A g x (I.dec g x (d (I.enc g x))))
    (himpl : ∀ g x u, u ∈ support (impl (I.enc g x)) → A g x (I.dec g x u))
    (y : rIn2.denote) (hy : YOK y)
    (hY : ∀ j, IsQueryBoundP (R.eval1 Adv x q₁ ws.cAOut.defaultVal >>= fun o =>
      R.eval2 o.2 y q₂ ws.cAOut.defaultVal) (fun i => ps j i = true) (b j)) :
    simulateQ impl (capQ ps b d ((compileRed2B B w E EC R rc).eval1 w M ws Adv x q₁ >>= fun o =>
        (compileRed2B B w E EC R rc).eval2 w M ws o.2 y q₂)) =
      simulateQ impl (R.eval1 Adv x q₁ ws.cAOut.defaultVal >>= fun o =>
        R.eval2 o.2 y q₂ ws.cAOut.defaultVal) := by
  have hA := answersInSInv_capChal ps d impl A hd himpl
  have hAimpl : AnswersInOpt (liftImpl (implA I A)) A :=
    answersInOpt_liftImpl _ A (answersIn_implA A)
  conv_rhs => rw [← capQ_eq_self ps b d _ hY]
  rw [simulateQ_capQ, simulateQ_capQ, StateT.run'_eq, StateT.run'_eq, simulateQ_bind,
    simulateQ_bind, StateT.run_bind, StateT.run_bind, map_bind, map_bind]
  -- Stage 1, compiled side, at the wire level.
  have hL : (simulateQ (capChal ps d impl)
        ((compileRed2B B w E EC R rc).eval1 w M ws Adv x q₁)).run b =
      (simulateQ (capChal ps d impl ∘ₛ wireBridge I)
        ((compileRed2B B w E EC R rc).eval1Kernel w M ws Adv x q₁)).run b := by
    rw [QueryImpl.simulateQ_compose]
    change (simulateQ (capChal ps d impl) (simulateQ ws.bridge₁.toQueryImpl
      ((compileRed2B B w E EC R rc).eval1Kernel w M ws Adv x q₁))).run b = _
    rw [hbr₁]
  -- Stage 1, DSL side, at the wire level.
  have hR : (simulateQ (capChal ps d impl) (R.eval1 Adv x q₁ ws.cAOut.defaultVal)).run b =
      (simulateQ (capChal ps d impl ∘ₛ wireBridge I)
        (Computational.Proofs.WordRAM.Compile.TwoStage.wireEval1 R Adv x q₁
          ws.cAOut.defaultVal)).run b := by
    rw [QueryImpl.simulateQ_compose, simulateQ_wireEval1]
  rw [hL, hR]
  refine bind_run_eq_of_coup_implA A _ (fun _ => True) hA
    (compileRed2B_eval1Kernel_coup_optNQ R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x h hB hw
      (liftImpl (implA I A)) hAimpl Adv hAdv) b trivial _ _ fun p q s' hpq => ?_
  dsimp only
  congr 1
  have hK0 := (compileRed2B_eval2_eq_atQY R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x h hB
    hw hbr₂ (liftImpl (implA I A)) hAimpl p.2 q.2 hpq.2 y hy).eq
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hK0
  have hK := optionT_lift_inj' hK0
  have hRun := run_eq_of_implA A (capChal ps d impl ∘ₛ wireBridge I) (fun _ => True) hA
    ws.cOut.defaultVal hK s' trivial
  rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireEval2] at hRun
  change (simulateQ (capChal ps d impl) (simulateQ ws.bridge₂.toQueryImpl
    ((compileRed2B B w E EC R rc).eval2Kernel w M ws p.2 y q₂))).run s' = _
  rwa [hbr₂]

end Shared

end Computational.Proofs.WordRAM.Form1.QueryCapTransfer2Shared
