/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim  -- proof-setup: allow-public-import

/-!
# Cap transfer modulo pure primitive elimination (`QueryCapTransferPrim`, L5)

Untrusted, proofs only. Variant of `QueryCapTransfer.capQ_eq_self` / `compileRedB_capQ_game_eq` for
targets `PrimBaseSpec + X` whose primitive queries are answered functionally (`pure (primVal P q)`),
as in every PQXDH assumption experiment.

Each cap class `ps j` is either **prim-only** (true only on primitive queries) or **prim-free**
(false on every primitive query). The caps on `Y` are required

* structurally on `Y` for prim-only classes, and
* only on `simulateQ (primElimL X P) Y` for prim-free classes (route B of the hoisted H programs).

* **`primElim_capQ_eq`**: then `simulateQ (primElimL X P) (capQ ps b d Y) = simulateQ (primElimL X P) Y`.
* **`simulateQ_capQ_eq_of_primElim`**: for every `impl` answering primitive queries by `primVal P`,
  `simulateQ impl (capQ ps b d Y) = simulateQ impl Y`.
* **`compileRedB_capQ_game_eq_primElim`**: the 1-stage `compileRedB` instantiation.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.QueryCapTransferPrim

open OracleSpec OracleComp
open _root_.MainSecurity (capDec capImpl capQ)
open _root_.SignalPqxdh (Primitives PrimQuery PrimBaseSpec)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (primElimL primVal absorb_primElimL)
open Computational.Proofs.ReductionDsl.StepSimUnder (simulateQ_simulateQ_of_absorb)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (run_simulateQ_stateT_query_bind capChal
  simulateQ_capQ answersInSInv_capChal)

section Elim

variable {ιX : Type} {X : OracleSpec.{0, 0} ιX} {k : ℕ}

/-- A query class that holds only on primitive queries. -/
@[expose] def PrimOnly (c : (ℕ ⊕ PrimQuery) ⊕ ιX → Bool) : Prop :=
  ∀ i, c i = true → ∃ q, i = Sum.inl (Sum.inr q)

/-- A query class that fails on every primitive query. -/
@[expose] def PrimFree (c : (ℕ ⊕ PrimQuery) ⊕ ιX → Bool) : Prop :=
  ∀ q, c (Sum.inl (Sum.inr q)) = false

theorem elim_query_bind_prim (P : Primitives) {α : Type} (q : PrimQuery)
    (mx : (PrimBaseSpec + X).Range (Sum.inl (Sum.inr q)) → OracleComp (PrimBaseSpec + X) α) :
    simulateQ (primElimL X P) (liftM ((PrimBaseSpec + X).query (Sum.inl (Sum.inr q))) >>= mx) =
      simulateQ (primElimL X P) (mx (primVal P q)) := by
  rw [simulateQ_bind, simulateQ_spec_query]
  exact pure_bind _ _

theorem elim_query_bind_nonprim (P : Primitives) {α : Type} (i : (ℕ ⊕ PrimQuery) ⊕ ιX)
    (hi : ∀ q, i ≠ Sum.inl (Sum.inr q))
    (mx : (PrimBaseSpec + X).Range i → OracleComp (PrimBaseSpec + X) α) :
    simulateQ (primElimL X P) (liftM ((PrimBaseSpec + X).query i) >>= mx) =
      liftM ((PrimBaseSpec + X).query i) >>= fun u => simulateQ (primElimL X P) (mx u) := by
  rw [simulateQ_bind, simulateQ_spec_query]
  rcases i with (n | q) | y
  · rfl
  · exact absurd rfl (hi q)
  · rfl

theorem elim_fst_run_capImpl (P : Primitives) (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ ιX → Bool)
    (d : (i : (ℕ ⊕ PrimQuery) ⊕ ιX) → (PrimBaseSpec + X).Range i)
    (hsplit : ∀ j, PrimOnly (ps j) ∨ PrimFree (ps j)) {α : Type}
    (Y : OracleComp (PrimBaseSpec + X) α) (b : Fin k → ℕ)
    (hP : ∀ j, PrimOnly (ps j) → IsQueryBoundP Y (fun i => ps j i = true) (b j))
    (hE : ∀ j, PrimFree (ps j) →
      IsQueryBoundP (simulateQ (primElimL X P) Y) (fun i => ps j i = true) (b j)) :
    simulateQ (primElimL X P) (Prod.fst <$> (simulateQ (capImpl ps d) Y).run b) =
      simulateQ (primElimL X P) Y := by
  induction Y using OracleComp.inductionOn generalizing b with
  | pure a => simp
  | query_bind i mx ih =>
    have hnb : ¬ ∃ j, ps j i = true ∧ b j = 0 := by
      rintro ⟨j, hj, h0⟩
      rcases hsplit j with hpo | hpf
      · rcases ((isQueryBoundP_query_bind_iff _ i mx (b j)).1 (hP j hpo)).1 with hn | hp
        · exact hn hj
        · omega
      · have hi : ∀ q, i ≠ Sum.inl (Sum.inr q) := by
          rintro q rfl
          rw [hpf q] at hj
          exact Bool.false_ne_true hj
        have h := hE j hpf
        rw [elim_query_bind_nonprim P i hi] at h
        rcases ((isQueryBoundP_query_bind_iff _ i _ (b j)).1 h).1 with hn | hp
        · exact hn hj
        · omega
    rw [run_simulateQ_stateT_query_bind]
    change simulateQ _ (Prod.fst <$> ((if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, b)
      else (fun u => (u, capDec ps i b)) <$>
        (liftM ((PrimBaseSpec + X).query i) : OracleComp _ _)) >>= _)) = _
    simp only [hnb, ↓reduceIte]
    rw [bind_map_left, map_bind]
    have hcont : ∀ u j, PrimOnly (ps j) →
        IsQueryBoundP (mx u) (fun i => ps j i = true) (capDec ps i b j) := fun u j hpo => by
      have := ((isQueryBoundP_query_bind_iff _ i mx (b j)).1 (hP j hpo)).2 u
      simpa only [capDec] using this
    by_cases hprim : ∃ q, i = Sum.inl (Sum.inr q)
    · obtain ⟨q, rfl⟩ := hprim
      rw [elim_query_bind_prim P q, elim_query_bind_prim P q]
      refine ih _ _ (hcont _) fun j hpf => ?_
      have h := hE j hpf
      rw [elim_query_bind_prim P q] at h
      simpa only [capDec, hpf q, Bool.false_eq_true, ↓reduceIte] using h
    · have hi : ∀ q, i ≠ Sum.inl (Sum.inr q) := fun q hq => hprim ⟨q, hq⟩
      rw [elim_query_bind_nonprim P i hi, elim_query_bind_nonprim P i hi]
      refine bind_congr fun u => ih u _ (hcont u) fun j hpf => ?_
      have h := hE j hpf
      rw [elim_query_bind_nonprim P i hi] at h
      have := ((isQueryBoundP_query_bind_iff _ i _ (b j)).1 h).2 u
      simpa only [capDec] using this

/-- **Capping is invisible after primitive elimination**, given the structural prim-class caps
and the post-elimination prim-free caps. -/
theorem primElim_capQ_eq (P : Primitives) (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ ιX → Bool)
    (b : Fin k → ℕ) (d : (i : (ℕ ⊕ PrimQuery) ⊕ ιX) → (PrimBaseSpec + X).Range i)
    (hsplit : ∀ j, PrimOnly (ps j) ∨ PrimFree (ps j)) {α : Type}
    (Y : OracleComp (PrimBaseSpec + X) α)
    (hP : ∀ j, PrimOnly (ps j) → IsQueryBoundP Y (fun i => ps j i = true) (b j))
    (hE : ∀ j, PrimFree (ps j) →
      IsQueryBoundP (simulateQ (primElimL X P) Y) (fun i => ps j i = true) (b j)) :
    simulateQ (primElimL X P) (capQ ps b d Y) = simulateQ (primElimL X P) Y := by
  unfold capQ
  rw [StateT.run'_eq]
  exact elim_fst_run_capImpl P ps d hsplit Y b hP hE

/-- **Cap transfer modulo primitive elimination.** Any `impl` answering primitive queries by
`primVal P` cannot distinguish `capQ ps b d Y` from `Y`. -/
theorem simulateQ_capQ_eq_of_primElim (P : Primitives) {m : Type → Type*} [Monad m]
    [LawfulMonad m] (impl : QueryImpl (PrimBaseSpec + X) m)
    (himpl : ∀ q : PrimQuery, impl (Sum.inl (Sum.inr q)) = pure (primVal P q))
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ ιX → Bool)
    (b : Fin k → ℕ) (d : (i : (ℕ ⊕ PrimQuery) ⊕ ιX) → (PrimBaseSpec + X).Range i)
    (hsplit : ∀ j, PrimOnly (ps j) ∨ PrimFree (ps j)) {α : Type}
    (Y : OracleComp (PrimBaseSpec + X) α)
    (hP : ∀ j, PrimOnly (ps j) → IsQueryBoundP Y (fun i => ps j i = true) (b j))
    (hE : ∀ j, PrimFree (ps j) →
      IsQueryBoundP (simulateQ (primElimL X P) Y) (fun i => ps j i = true) (b j)) :
    simulateQ impl (capQ ps b d Y) = simulateQ impl Y := by
  rw [← simulateQ_simulateQ_of_absorb (primElimL X P) impl (absorb_primElimL impl himpl),
    primElim_capQ_eq P ps b d hsplit Y hP hE,
    simulateQ_simulateQ_of_absorb (primElimL X P) impl (absorb_primElimL impl himpl)]

end Elim

section OneStage

open _root_.MainSecurity (BitCodec RAMMacros TransducerWireSpec RAMSnapshot)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireBridge AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB RedHolesRB AllGameQueries
  compileRedB_eval_eqR_stateful)

variable {S : Sig} {O : Ops S} {ιX : Type} {X : OracleSpec.{0, 0} ιX}
  {I : Iface S (PrimBaseSpec + X)} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S} {k : ℕ}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **1-stage cap transfer for `compileRedB`, modulo primitive elimination.** As
`QueryCapTransfer.compileRedB_capQ_game_eq`, but the prim-free caps are only required on
`simulateQ (primElimL X P) (R.eval Adv x)`, and `impl` answers primitive queries by `primVal P`. -/
theorem compileRedB_capQ_game_eq_primElim {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) (PrimBaseSpec + X) rIn.denote aIn.denote aOut.denote
      out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (h : RedHolesRB B w M enc A Q_in E EC R rc ws InvN Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    (P : Primitives)
    {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl (PrimBaseSpec + X) (OracleComp spec'))
    (hprim : ∀ q : PrimQuery, impl (Sum.inl (Sum.inr q)) = pure (primVal P q))
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ ιX → Bool) (b : Fin k → ℕ)
    (d : (i : (ℕ ⊕ PrimQuery) ⊕ ιX) → (PrimBaseSpec + X).Range i)
    (hd : ∀ g x, A g x (I.dec g x (d (I.enc g x))))
    (himpl : ∀ g x u, u ∈ support (impl (I.enc g x)) → A g x (I.dec g x u))
    (hsplit : ∀ j, PrimOnly (ps j) ∨ PrimFree (ps j))
    (hP : ∀ j, PrimOnly (ps j) → IsQueryBoundP (R.eval Adv x) (fun i => ps j i = true) (b j))
    (hE : ∀ j, PrimFree (ps j) →
      IsQueryBoundP (simulateQ (primElimL X P) (R.eval Adv x)) (fun i => ps j i = true) (b j)) :
    simulateQ impl (capQ ps b d ((compileRedB B w E EC R rc).eval w M ws Adv x qFuel)) =
      simulateQ impl (R.eval Adv x) := by
  have hXY := compileRedB_eval_eqR_stateful R rc ws InvN Reach x qFuel h hB hw hbr Adv hQ hG
    (capChal ps d impl) (fun _ => True) (answersInSInv_capChal ps d impl A hd himpl) b trivial
  rw [simulateQ_capQ, StateT.run'_eq, hXY, ← StateT.run'_eq, ← simulateQ_capQ]
  exact simulateQ_capQ_eq_of_primElim P impl hprim ps b d hsplit _ hP hE

end OneStage

end Computational.Proofs.WordRAM.Form1.QueryCapTransferPrim
