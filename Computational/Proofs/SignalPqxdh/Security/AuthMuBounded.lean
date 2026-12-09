/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionsAuthAead -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.SigHopA -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game

/-!
# Multi-Key `INT-CTXT` Reduction Query-Bound Combinators (`MuBounded`)

Generic encryption, forgery, and primitive-oracle query-bound combinators on `AeadMuIntSimSpec`
reused across `AuthSubHops4to5M1` and `Auth1KeyM5ForgeryA`.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp MeasureTheory ENNReal BigOperators

namespace SignalPqxdh.Security

open SignalPqxdh
open SignalPqxdh.Security.FgGapDh

/-- Encryption, forgery and primitive query bounds of an `AeadMuIntSimSpec` computation. -/
@[expose] def MuBounded {α : Type} (mx : OracleComp AeadMuIntSimSpec α) (E D P : Nat) : Prop :=
  IsQueryBoundP mx isMuEncQuery E ∧
  IsQueryBoundP mx isMuForgeQuery D ∧
  IsQueryBoundP mx (fun q => isPrimQuery q = true) P

theorem muBounded_pure {α : Type} (a : α) (E D P : Nat) :
    MuBounded (pure a : OracleComp AeadMuIntSimSpec α) E D P :=
  ⟨(isQueryBoundP_pure _ a 0).mono (Nat.zero_le E),
   (isQueryBoundP_pure _ a 0).mono (Nat.zero_le D),
   (isQueryBoundP_pure _ a 0).mono (Nat.zero_le P)⟩

theorem muBounded_pure' {α : Type} {a : α} {E D P : Nat} :
    MuBounded (pure a : OracleComp AeadMuIntSimSpec α) E D P :=
  muBounded_pure a E D P

theorem muBounded_mono {α : Type} {mx : OracleComp AeadMuIntSimSpec α}
    {E1 E2 D1 D2 P1 P2 : Nat} (h : MuBounded mx E1 D1 P1) (hE : E1 ≤ E2) (hD : D1 ≤ D2)
    (hP : P1 ≤ P2) : MuBounded mx E2 D2 P2 :=
  ⟨h.1.mono hE, h.2.1.mono hD, h.2.2.mono hP⟩

theorem muBounded_bind {α β : Type}
    {mx : OracleComp AeadMuIntSimSpec α} {f : α → OracleComp AeadMuIntSimSpec β}
    {E1 E2 D1 D2 P1 P2 : Nat}
    (h1 : MuBounded mx E1 D1 P1) (h2 : ∀ a, MuBounded (f a) E2 D2 P2) :
    MuBounded (mx >>= f) (E1 + E2) (D1 + D2) (P1 + P2) :=
  ⟨isQueryBoundP_bind h1.1 (fun a _ => (h2 a).1),
   isQueryBoundP_bind h1.2.1 (fun a _ => (h2 a).2.1),
   isQueryBoundP_bind h1.2.2 (fun a _ => (h2 a).2.2)⟩

theorem muBounded_bind_le {α β : Type}
    {mx : OracleComp AeadMuIntSimSpec α} {f : α → OracleComp AeadMuIntSimSpec β}
    {E1 D1 P1 E D P : Nat} (E2 D2 P2 : Nat)
    (h1 : MuBounded mx E1 D1 P1) (h2 : ∀ a, MuBounded (f a) E2 D2 P2)
    (hE : E1 + E2 ≤ E := by omega) (hD : D1 + D2 ≤ D := by omega)
    (hP : P1 + P2 ≤ P := by omega) :
    MuBounded (mx >>= f) E D P :=
  muBounded_mono (muBounded_bind h1 h2) hE hD hP

theorem muBounded_ite {α : Type} {c : Prop} [Decidable c]
    {t e : OracleComp AeadMuIntSimSpec α} {E D P : Nat}
    (ht : MuBounded t E D P) (he : MuBounded e E D P) :
    MuBounded (if c then t else e) E D P := by
  by_cases h : c <;> simp [h, ht, he]

theorem isQueryBoundP_embedPrimMu_notPrim {α : Type}
    (pred : ((ℕ ⊕ PrimQuery) ⊕ AeadMuIntQuery) → Prop) [DecidablePred pred]
    (hpred : ∀ q, ¬ pred (Sum.inl q))
    (oa : OracleComp PrimBaseSpec α) (n : Nat) :
    IsQueryBoundP (embedPrimMu oa) pred n := by
  unfold embedPrimMu
  induction oa using OracleComp.inductionOn generalizing n with
  | pure x => exact (isQueryBoundP_pure _ x 0).mono (Nat.zero_le n)
  | query_bind q mx ih =>
    rw [embedPrim_query_bind, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (hpred q), fun u => by simpa [hpred q] using ih u n⟩

theorem muBounded_embedPrimMu {α : Type}
    (oa : OracleComp PrimBaseSpec α) (E D P : Nat) (hP : PrimBounded oa P) :
    MuBounded (embedPrimMu oa) E D P :=
  ⟨isQueryBoundP_embedPrimMu_notPrim isMuEncQuery (fun _ h => by cases h) oa E,
   isQueryBoundP_embedPrimMu_notPrim isMuForgeQuery (fun _ h => by cases h) oa D,
   isQueryBoundP_embedPrim_isPrimQuery (spec := aeadMuIntSpec) oa P hP⟩

theorem muBounded_unifMu {α : Type} (oa : ProbComp α) (E D P : Nat) :
    MuBounded (unifMu oa) E D P :=
  muBounded_embedPrimMu (embedUnif oa) E D P (primBounded_embedUnif oa P)

theorem muBounded_primMuQ (op : PrimQuery) :
    MuBounded (primMuQ op) 0 0 1 :=
  muBounded_embedPrimMu (primQ op) 0 0 1 (primBounded_primQ op)

theorem muBounded_encOnceMuQ (i : Nat) (ad pt : Bytes) :
    MuBounded (encOnceMuQ i ad pt) 1 0 0 := by
  unfold encOnceMuQ MuBounded
  refine ⟨?_, ?_, ?_⟩
  · exact (isQueryBoundP_query_iff (spec := AeadMuIntSimSpec)
      isMuEncQuery (Sum.inr (.encOnce i ad pt)) 1).2 (fun _ => Nat.zero_lt_one)
  · exact (isQueryBoundP_query_iff (spec := AeadMuIntSimSpec)
      isMuForgeQuery (Sum.inr (.encOnce i ad pt)) 0).2 (fun h => by cases h)
  · exact (isQueryBoundP_query_iff (spec := AeadMuIntSimSpec)
      (fun q => isPrimQuery q = true) (Sum.inr (.encOnce i ad pt)) 0).2 (fun h => by cases h)

theorem muBounded_tryForgeMuQ (i : Nat) (ad ct : Bytes) :
    MuBounded (tryForgeMuQ i ad ct) 0 1 0 := by
  unfold tryForgeMuQ MuBounded
  refine ⟨?_, ?_, ?_⟩
  · exact (isQueryBoundP_query_iff (spec := AeadMuIntSimSpec)
      isMuEncQuery (Sum.inr (.tryForge i ad ct)) 0).2 (fun h => by cases h)
  · exact (isQueryBoundP_query_iff (spec := AeadMuIntSimSpec)
      isMuForgeQuery (Sum.inr (.tryForge i ad ct)) 1).2 (fun _ => Nat.zero_lt_one)
  · exact (isQueryBoundP_query_iff (spec := AeadMuIntSimSpec)
      (fun q => isPrimQuery q = true) (Sum.inr (.tryForge i ad ct)) 0).2 (fun h => by cases h)

theorem runWithMuStep_pure {ιI : Type}
    {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (step : (q : ιI) → St → OracleComp AeadMuIntSimSpec (GSpec.Range q × St))
    (a : α) (st : St) :
    runWithMuStep step (pure a) st = pure (a, st) := rfl

@[simp]
theorem runWithMuStep_query_inl {ιI : Type}
    {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (step : (q : ιI) → St → OracleComp AeadMuIntSimSpec (GSpec.Range q × St))
    (n : Nat) (mx : (unifSpec + GSpec).Range (Sum.inl n) → OracleComp (unifSpec + GSpec) α)
    (st : St) :
    runWithMuStep step (liftM (OracleSpec.query (Sum.inl n)) >>= mx) st =
      (liftM (OracleSpec.query (spec := AeadMuIntSimSpec) (Sum.inl (Sum.inl n))) >>=
        fun u => runWithMuStep step (mx u) st) := rfl

@[simp]
theorem runWithMuStep_query_inr {ιI : Type}
    {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (step : (q : ιI) → St → OracleComp AeadMuIntSimSpec (GSpec.Range q × St))
    (gq : ιI) (mx : (unifSpec + GSpec).Range (Sum.inr gq) → OracleComp (unifSpec + GSpec) α)
    (st : St) :
    runWithMuStep step (liftM (OracleSpec.query (Sum.inr gq)) >>= mx) st =
      (step gq st >>= fun p => runWithMuStep step (mx p.1) p.2) := rfl

theorem isQueryBoundP_runWithMuStep_counted {ιI : Type}
    {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (target : ((ℕ ⊕ PrimQuery) ⊕ AeadMuIntQuery) → Prop) [DecidablePred target]
    (h_target_unif : ∀ n, ¬ target (Sum.inl (Sum.inl n)))
    (pred : ℕ ⊕ ιI → Prop) [DecidablePred pred]
    (h_inl : ∀ n, ¬ pred (Sum.inl n))
    (step : (q : ιI) → St → OracleComp AeadMuIntSimSpec (GSpec.Range q × St))
    (h_step : ∀ gq st,
      IsQueryBoundP (step gq st) target (if pred (Sum.inr gq) then 1 else 0))
    (mx : OracleComp (unifSpec + GSpec) α) (R : Nat)
    (h_mx : IsQueryBoundP mx pred R)
    (st : St) :
    IsQueryBoundP (runWithMuStep step mx st) target R := by
  induction mx using OracleComp.inductionOn generalizing R st with
  | pure x =>
    simp [runWithMuStep_pure, isQueryBoundP_pure]
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h_mx
    cases q with
    | inl n =>
      rcases h_mx with ⟨_, h_cont⟩
      have hnl : ¬ pred (Sum.inl n) := h_inl n
      simp only [hnl, ↓reduceIte] at h_cont
      rw [runWithMuStep_query_inl, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (h_target_unif n), fun u => by
        simpa [h_target_unif n] using ih u R (h_cont u) st⟩
    | inr gq =>
      rcases h_mx with ⟨h_first, h_cont⟩
      rw [runWithMuStep_query_inr]
      by_cases hp : pred (Sum.inr gq)
      · rcases h_first with h_abs | hRpos
        · exfalso; exact h_abs hp
        · obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
          simp only [hp, ↓reduceIte, Nat.add_sub_cancel] at h_cont
          have h1 : IsQueryBoundP (step gq st) target 1 := by
            simpa [hp] using h_step gq st
          exact (isQueryBoundP_bind h1 (fun p _ => ih p.1 R' (h_cont p.1) p.2)).mono (by omega)
      · simp only [hp, ↓reduceIte] at h_cont
        have h0 : IsQueryBoundP (step gq st) target 0 := by
          simpa [hp] using h_step gq st
        exact (isQueryBoundP_bind h0 (fun p _ => ih p.1 R (h_cont p.1) p.2)).mono (by omega)

theorem isQueryBoundP_runWithMuStep_prim {ιI : Type}
    {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (step : (q : ιI) → St → OracleComp AeadMuIntSimSpec (GSpec.Range q × St))
    (P : Nat)
    (h_step : ∀ gq st, IsQueryBoundP (step gq st) (fun q => isPrimQuery q = true) P)
    (mx : OracleComp (unifSpec + GSpec) α) (Q : Nat)
    (h_mx : IsQueryBoundP mx (fun q : ℕ ⊕ ιI => isGameQuery q = true) Q)
    (st : St) :
    IsQueryBoundP (runWithMuStep step mx st) (fun q => isPrimQuery q = true) (Q * P) := by
  induction mx using OracleComp.inductionOn generalizing Q st with
  | pure x =>
    simp [runWithMuStep_pure, isQueryBoundP_pure]
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h_mx
    cases q with
    | inl n =>
      rcases h_mx with ⟨_, h_cont⟩
      rw [runWithMuStep_query_inl, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (fun h => by cases h), fun u => ih u Q (h_cont u) st⟩
    | inr gq =>
      rcases h_mx with ⟨h_abs | hQpos, h_cont⟩
      · exfalso; exact h_abs rfl
      · obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
        simp only [isGameQuery, Nat.add_sub_cancel] at h_cont
        rw [runWithMuStep_query_inr]
        exact (isQueryBoundP_bind (h_step gq st) (fun p _ => ih p.1 Q' (h_cont p.1) p.2)).mono
          (by rw [Nat.succ_mul]; omega)

end SignalPqxdh.Security
