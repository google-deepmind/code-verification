/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound

/-!
# Shared `WireBij` & Query-Bound Transport Helpers (`CompiledHaltedAssembly`)

Untrusted, proofs only (`Computational/Proofs/`). Exports `wireBij_impl_to_ans` and
`isRight_bound_of_bhTargetAdvPerInstanceBounded` for `HaltedNativeHolesInst` and `HaltedCompPureKit`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly

open scoped BigOperators
open OracleComp OracleSpec
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E (bhClassifyTarget)
open CryptoVerification.E2E.RAM (BhG)
open _root_.ReductionDsl (Iface Sig)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
  (targetAdvPerInstanceBounded_of_bh)

theorem wireBij_impl_to_ans {S₀ : Sig} {ιW ιX : Type} {W : OracleSpec ιW}
    {X : OracleSpec ιX} {J : Iface S₀ (unifSpec + W)} (B : WireBij W J)
    (implX : QueryImpl (unifSpec + W) (OracleComp X)) (A : AnsPred J)
    (h : ∀ g z a, a ∈ support (implX (.inr (B.toQ g z))) → A g z (B.ansBack g z a))
    (g : J.Tag) (z : (J.dom g).denote) (u : (unifSpec + W).Range (J.enc g z))
    (hu : u ∈ support (implX (J.enc g z))) : A g z (J.dec g z u) := by
  have go : ∀ (q0 : (unifSpec + W).Domain) (_ : q0 = .inr (B.toQ g z))
      (f : (unifSpec + W).Range q0 → (J.cod g).denote) (_ : HEq f (B.ansBack g z))
      (v : (unifSpec + W).Range q0), v ∈ support (implX q0) → A g z (f v) := by
    rintro _ rfl f hf v hv; cases eq_of_heq hf; exact h g z v hv
  exact go (J.enc g z) (B.enc_eq g z) (J.dec g z) (B.dec_heq g z) u hu

private theorem isQueryBoundP_or_add {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p₁ p₂ p : ι → Prop} [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p]
    (hsplit : ∀ t, p t → p₁ t ∨ p₂ t) {oa : OracleComp spec α} {n₁ n₂ : ℕ}
    (h₁ : oa.IsQueryBoundP p₁ n₁) (h₂ : oa.IsQueryBoundP p₂ n₂) :
    oa.IsQueryBoundP p (n₁ + n₂) := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ with
  | pure _ => trivial
  | query_bind t _ ih =>
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂ ⊢
    refine ⟨?_, fun u => ?_⟩
    · by_cases hp : p t
      · rcases hsplit t hp with h | h
        · exact Or.inr (by have := h₁.1.resolve_left (not_not.mpr h); omega)
        · exact Or.inr (by have := h₂.1.resolve_left (not_not.mpr h); omega)
      · exact Or.inl hp
    · have k₁ := h₁.2 u; have k₂ := h₂.2 u
      by_cases hp : p t
      · rcases hsplit t hp with h | h
        · have := h₁.1.resolve_left (not_not.mpr h); simp only [h, hp, ite_true] at k₁ ⊢
          exact (ih u k₁ (k₂.mono (m := n₂) (by split <;> omega))).mono (by omega)
        · have := h₂.1.resolve_left (not_not.mpr h); simp only [h, hp, ite_true] at k₂ ⊢
          exact (ih u (k₁.mono (m := n₁) (by split <;> omega)) k₂).mono (by omega)
      · simp only [hp, ite_false]
        exact ih u (k₁.mono (m := n₁) (by split <;> omega)) (k₂.mono (m := n₂) (by split <;> omega))

theorem isRight_bound_of_bhTargetAdvPerInstanceBounded {S : Setup} {ℓ : ℕ}
    {B_A : OracleComp (unifSpec + BhG S ℓ) Bool}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs) :
    IsQueryBoundP B_A (fun q => q.isRight = true)
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) := by
  rcases targetAdvPerInstanceBounded_of_bh hBh with ⟨_, _, _, hTot, _, _, hStart, hDr, _⟩
  exact isQueryBoundP_or_add
    (p₁ := fun q => bhClassifyTarget (fun _ => true) (fun _ => false) (fun _ => false) q = true ∨
      bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
    (p₂ := fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
    (fun q hq => by rcases q with _ | ((_ | _) | ⟨_, _⟩); exact absurd hq (by simp); exact .inl (.inl rfl); exact .inl (.inr rfl); exact .inr rfl)
    (isQueryBoundP_or_add (fun _ h => h) hTot hStart) hDr

end Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly
