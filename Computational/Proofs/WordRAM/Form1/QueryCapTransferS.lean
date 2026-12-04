/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer  -- proof-setup: allow-public-import
import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Query-budget caps under a **stateful** target implementation (L5)

Untrusted, proofs only. `QueryCapTransfer` transfers caps under a stateless target
`impl : QueryImpl T (OracleComp spec')`. The `PrfMsgKeys` / `PrfHmac` experiments simulate their
adversaries with a stateful implementation (`StateT` over a lazy random-function cache), so this
file repeats the transfer for `implS : QueryImpl T (StateT σ (OracleComp spec'))`:

* `capChalS ps d implS`: the cap fused with `implS`, state `(budget, σ)`;
* **`simulateQ_capQ_run`**: `(simulateQ implS (capQ ps b d X)).run s` is
  `(simulateQ (capChalS ps d implS) X).run (b, s)` with the budget dropped;
* **`simulateQ_capQ_run_eq_of_stateful`**: agreement under `capChalS` from `(b, s)` plus the caps
  on `Y` give `(simulateQ implS (capQ ps b d X)).run s = (simulateQ implS Y).run s`;
* `answersInSInv_capChalS`: `capChalS` answers in `A` and keeps `InvS` on the `σ` component;
* **`compileRedB_capQ_game_eq_stateful`**: the 1-stage instantiation for `compileRedB`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.QueryCapTransferS

open OracleSpec OracleComp
open _root_.MainSecurity (capDec capImpl capQ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (run_simulateQ_stateT_query_bind
  capQ_eq_self)

section Cap

variable {ι : Type} {T : OracleSpec ι} {k : ℕ} {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}

/-- Budget cap fused with a stateful target implementation; state `(budget, σ)`. -/
@[expose] def capChalS (ps : Fin k → ι → Bool) (d : (i : ι) → T i)
    (implS : QueryImpl T (StateT σ (OracleComp spec'))) :
    QueryImpl T (StateT ((Fin k → ℕ) × σ) (OracleComp spec')) :=
  fun i => fun bs =>
    if ∃ j, ps j i = true ∧ bs.1 j = 0 then pure (d i, bs)
    else (fun p => (p.1, (capDec ps i bs.1, p.2))) <$> (implS i).run bs.2

theorem simulateQ_run_capImplS (ps : Fin k → ι → Bool) (d : (i : ι) → T i)
    (implS : QueryImpl T (StateT σ (OracleComp spec'))) {α : Type}
    (X : OracleComp T α) (b : Fin k → ℕ) (s : σ) :
    (simulateQ implS ((simulateQ (capImpl ps d) X).run b)).run s =
      (fun p => ((p.1, p.2.1), p.2.2)) <$> (simulateQ (capChalS ps d implS) X).run (b, s) := by
  induction X using OracleComp.inductionOn generalizing b s with
  | pure a => simp
  | query_bind i mx ih =>
    rw [run_simulateQ_stateT_query_bind, run_simulateQ_stateT_query_bind]
    change (simulateQ implS ((if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, b)
      else (fun u => (u, capDec ps i b)) <$> (liftM (T.query i) : OracleComp T (T i))) >>= _)).run s =
      (fun p : α × (Fin k → ℕ) × σ => ((p.1, p.2.1), p.2.2)) <$>
        ((if ∃ j, ps j i = true ∧ (b, s).1 j = 0 then pure (d i, (b, s))
        else (fun p : T i × σ => (p.1, (capDec ps i (b, s).1, p.2))) <$> (implS i).run (b, s).2) >>=
          _)
    split_ifs with hblk
    · simp only [pure_bind]
      exact ih (d i) b s
    · rw [bind_map_left, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_map_left,
        map_bind]
      exact bind_congr fun p => ih p.1 (capDec ps i b) p.2

/-- **Simulating a capped computation statefully is simulating the fused challenger.** -/
theorem simulateQ_capQ_run (ps : Fin k → ι → Bool) (b : Fin k → ℕ) (d : (i : ι) → T i)
    (implS : QueryImpl T (StateT σ (OracleComp spec'))) {α : Type} (X : OracleComp T α) (s : σ) :
    (simulateQ implS (capQ ps b d X)).run s =
      (fun p => (p.1, p.2.2)) <$> (simulateQ (capChalS ps d implS) X).run (b, s) := by
  unfold capQ
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map, simulateQ_run_capImplS, Functor.map_map]

/-- **Stateful cap transfer.** -/
theorem simulateQ_capQ_run_eq_of_stateful (ps : Fin k → ι → Bool) (b : Fin k → ℕ)
    (d : (i : ι) → T i) (implS : QueryImpl T (StateT σ (OracleComp spec'))) {α : Type}
    (X Y : OracleComp T α) (s : σ)
    (hXY : (simulateQ (capChalS ps d implS) X).run (b, s) =
      (simulateQ (capChalS ps d implS) Y).run (b, s))
    (hY : ∀ j, IsQueryBoundP Y (fun i => ps j i = true) (b j)) :
    (simulateQ implS (capQ ps b d X)).run s = (simulateQ implS Y).run s := by
  rw [simulateQ_capQ_run, hXY, ← simulateQ_capQ_run, capQ_eq_self ps b d Y hY]

/-- One `capChalS` step keeps an invariant of the `σ` component. -/
theorem capChalS_step_inv (ps : Fin k → ι → Bool) (d : (i : ι) → T i)
    (implS : QueryImpl T (StateT σ (OracleComp spec'))) (InvS : σ → Prop)
    (hinv : ∀ i s, InvS s → ∀ p ∈ support ((implS i).run s), InvS p.2)
    (i : ι) (bs : (Fin k → ℕ) × σ) (hs : InvS bs.2) :
    ∀ p ∈ support ((capChalS ps d implS i).run bs), InvS p.2.2 := by
  intro p hp
  change p ∈ support (if ∃ j, ps j i = true ∧ bs.1 j = 0 then pure (d i, bs)
    else (fun p => (p.1, (capDec ps i bs.1, p.2))) <$> (implS i).run bs.2) at hp
  split_ifs at hp
  · simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact hs
  · rw [support_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hinv i bs.2 hs q hq

end Cap

section Wire

open _root_.ReductionDsl (Sig Ops Iface)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireBridge AnsPred)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {k : ℕ}
  {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}

theorem answersInSInv_capChalS (ps : Fin k → ι → Bool) (d : (i : ι) → T i)
    (implS : QueryImpl T (StateT σ (OracleComp spec'))) (A : AnsPred I) (InvS : σ → Prop)
    (hinv : ∀ i s, InvS s → ∀ p ∈ support ((implS i).run s), InvS p.2)
    (hd : ∀ g x, A g x (I.dec g x (d (I.enc g x))))
    (himpl : ∀ g x s, InvS s → ∀ p ∈ support ((implS (I.enc g x)).run s),
      A g x (I.dec g x p.1)) :
    AnswersInSInv (capChalS ps d implS ∘ₛ wireBridge I) A (fun bs => InvS bs.2) := by
  refine ⟨fun u bs hs p hp => ?_, fun g x bs hs p hp => ?_⟩
  · exact simulateQ_run_preserves_inv_of_query (capChalS ps d implS) (fun bs => InvS bs.2)
      (capChalS_step_inv ps d implS InvS hinv) (I.fwdU u) bs hs p hp
  · change p ∈ support ((simulateQ (capChalS ps d implS)
      (I.dec g x <$> (liftM (T.query (I.enc g x)) : OracleComp T _))).run bs) at hp
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at hp
    obtain ⟨⟨u, bs'⟩, hu, rfl⟩ := hp
    refine ⟨?_, capChalS_step_inv ps d implS InvS hinv _ bs hs _ hu⟩
    change (u, bs') ∈ support (if ∃ j, ps j (I.enc g x) = true ∧ bs.1 j = 0 then
      pure (d (I.enc g x), bs) else (fun p => (p.1, (capDec ps (I.enc g x) bs.1, p.2))) <$>
        (implS (I.enc g x)).run bs.2) at hu
    split_ifs at hu
    · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hu
      obtain ⟨rfl, -⟩ := hu
      exact hd g x
    · rw [support_map] at hu
      obtain ⟨q, hq, hqe⟩ := hu
      simp only [Prod.mk.injEq] at hqe
      obtain ⟨rfl, -⟩ := hqe
      exact himpl g x bs.2 hs q hq

end Wire

section OneStage

open _root_.MainSecurity (BitCodec RAMMacros TransducerWireSpec RAMSnapshot)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireBridge AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB RedHolesRB AllGameQueries
  compileRedB_eval_eqR_stateful)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S} {k : ℕ}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **1-stage capped game equality under a stateful target implementation.** -/
theorem compileRedB_capQ_game_eq_stateful {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (h : RedHolesRB B w M enc A Q_in E EC R rc ws InvN Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (implS : QueryImpl T (StateT σ (OracleComp spec'))) (InvS : σ → Prop)
    (hinv : ∀ i s, InvS s → ∀ p ∈ support ((implS i).run s), InvS p.2)
    (ps : Fin k → ι → Bool) (b : Fin k → ℕ) (d : (i : ι) → T i)
    (hd : ∀ g x, A g x (I.dec g x (d (I.enc g x))))
    (himpl : ∀ g x s, InvS s → ∀ p ∈ support ((implS (I.enc g x)).run s),
      A g x (I.dec g x p.1))
    (hY : ∀ j, IsQueryBoundP (R.eval Adv x) (fun i => ps j i = true) (b j))
    (s : σ) (hs : InvS s) :
    (simulateQ implS (capQ ps b d ((compileRedB B w E EC R rc).eval w M ws Adv x qFuel))).run s =
      (simulateQ implS (R.eval Adv x)).run s :=
  simulateQ_capQ_run_eq_of_stateful ps b d implS _ _ s
    (compileRedB_eval_eqR_stateful R rc ws InvN Reach x qFuel h hB hw hbr Adv hQ hG
      (capChalS ps d implS) (fun bs => InvS bs.2)
      (answersInSInv_capChalS ps d implS A InvS hinv hd himpl) (b, s) hs)
    hY

end OneStage

end Computational.Proofs.WordRAM.Form1.QueryCapTransferS
