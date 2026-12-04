/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHProgRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElimQueryBound -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigEq -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhEq -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveBounds -- proof-setup: allow-public-import

/-!
# Sig/DDH query caps of the hoisted KeyInd programs, modulo primitive elimination

Route (B) of the word-RAM cap transfer: the hoisted programs `sigKeyInd1KeyKindAtomicProgH` and
`fgKeyInd1KeyGapDhKindAtomicProgH` agree with their unhoisted counterparts after
`simulateQ (primElimL sigAndDdhSpec P)` (the `_elim` theorems). Since the unhoisted Kind
programs evaluate to the Active programs, whose sig/ddh caps are known, and since sig/ddh
predicates never select primitive queries, the caps hold on `simulateQ (primElimL …) (H.eval …)`.

The structural prim cap on `H.eval` (without elimination) is proved separately.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives CryptoWellFormedPrimitivesδ PrimBaseSpec Setup QueryBudget
  BoundedAdv KeyIndAdversary sigAndDdhSpec isSigChalQuery isDdhChalQuery)
open _root_.SignalPqxdh.Security (gdhQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  sigKeyInd1KeyKindAtomicProgH fgKeyInd1KeyGapDhKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElimQueryBound (
  isQueryBoundP_simulateQ_primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHLegRefine (
  CoinDropRel coinImplX)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHProgRefine (
  sigKeyInd1KeyKindAtomicProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine (
  fgKeyInd1KeyGapDhKindAtomicProgH_elim)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigEq (
  sigKeyInd1KeyKindAtomicProg_eval_eq)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhEq (
  fgKeyInd1KeyGapDhKindAtomicProg_eval_eq)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveBounds (
  pqxdhKeyInd1KeyActiveCostedSims_simBounds)

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndKHQueryCaps

private theorem isQueryBoundP_dropUnif {ι : Type} {X : OracleSpec.{0, 0} ι} {α β : Type}
    (p : (PrimBaseSpec + X).Domain → Prop) [DecidablePred p]
    (hp : ∀ n : ℕ, ¬ p (.inl (.inl n)))
    (u : ProbComp β) (m : OracleComp (PrimBaseSpec + X) α) (N : ℕ)
    (h : IsQueryBoundP (simulateQ (coinImplX X) u >>= fun _ => m) p N) :
    IsQueryBoundP m p N := by
  induction u using OracleComp.inductionOn generalizing N with
  | pure b => simpa using h
  | query_bind k mx ih =>
    simp only [simulateQ_query_bind, coinImplX, bind_assoc] at h
    have h' := (isQueryBoundP_query_bind_iff (spec := PrimBaseSpec + X) p (.inl (.inl k))
      (fun x => simulateQ (coinImplX X) (mx x) >>= fun _ => m) N).1 h
    have h0 := h'.2 (0 : Fin (k + 1))
    rw [ite_eq_right_iff.2 (fun hc => absurd hc (hp k))] at h0
    exact ih (0 : Fin (k + 1)) N h0

private theorem isQueryBoundP_bind_rel {ι : Type} {X : OracleSpec.{0, 0} ι} {α β : Type}
    (p : (PrimBaseSpec + X).Domain → Prop) [DecidablePred p]
    (c : OracleComp (PrimBaseSpec + X) β)
    (k₁ k₂ : β → OracleComp (PrimBaseSpec + X) α)
    (hk : ∀ x ∈ support c, ∀ n, IsQueryBoundP (k₂ x) p n → IsQueryBoundP (k₁ x) p n) :
    ∀ N, IsQueryBoundP (c >>= k₂) p N → IsQueryBoundP (c >>= k₁) p N := by
  induction c using OracleComp.inductionOn with
  | pure x =>
    intro N h
    simp only [pure_bind] at h ⊢
    exact hk x (by simp) N h
  | query_bind q mx ih =>
    intro N h
    simp only [bind_assoc] at h ⊢
    rw [isQueryBoundP_query_bind_iff] at h ⊢
    refine ⟨h.1, fun u => ih u (fun x hx => hk x ?_) _ (h.2 u)⟩
    rw [mem_support_bind_iff]
    exact ⟨u, mem_support_query q u, hx⟩

/-- A `CoinDropRel` transfers any query bound whose predicate ignores uniform coin queries. -/
theorem isQueryBoundP_of_coinDropRel {ι : Type} {X : OracleSpec.{0, 0} ι} {α : Type}
    (p : (PrimBaseSpec + X).Domain → Prop) [DecidablePred p]
    (hp : ∀ n : ℕ, ¬ p (.inl (.inl n)))
    {m₁ m₂ : OracleComp (PrimBaseSpec + X) α} (hRel : CoinDropRel m₁ m₂)
    {N : ℕ} (hBound : IsQueryBoundP m₂ p N) : IsQueryBoundP m₁ p N := by
  induction hRel generalizing N with
  | refl _ => exact hBound
  | dropUnif u _ _ _ ih => exact ih (isQueryBoundP_dropUnif p hp u _ N hBound)
  | bind c k₁ k₂ _ ih => exact isQueryBoundP_bind_rel p c k₁ k₂ (fun x hx n hb => ih x hx hb) N hBound
  | trans _ _ _ _ _ ih1 ih2 => exact ih1 (ih2 hBound)

variable (P : Primitives) (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b)

/-! ## `sig` hoisted program -/

/-- Sig-challenge cap of the hoisted `sig` program, modulo primitive elimination. -/
theorem sigKeyInd1KeyKindAtomicProgH_sigCap (hP : CryptoWellFormedPrimitivesδ P)
    (pk : _root_.SignalPqxdh.Bytes) (hpk : ∃ sk, pk = P.x25519Base sk) :
    IsQueryBoundP (simulateQ (primElimL sigAndDdhSpec P)
        ((sigKeyInd1KeyKindAtomicProgH S b).eval (fun _ => A.1.run) pk))
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) := by
  refine isQueryBoundP_of_coinDropRel _ (fun _ => by simp [isSigChalQuery])
    (sigKeyInd1KeyKindAtomicProgH_elim P S b hP (fun _ => A.1.run) pk hpk) ?_
  rw [sigKeyInd1KeyKindAtomicProg_eval_eq]
  exact isQueryBoundP_simulateQ_primElimL P _ (fun _ => by simp [isSigChalQuery]) _ _
    (((pqxdhKeyInd1KeyActiveCostedSims_simBounds S).sig_bounded b A).1 pk)

/-- DDH-challenge cap of the hoisted `sig` program, modulo primitive elimination. -/
theorem sigKeyInd1KeyKindAtomicProgH_ddhCap (hP : CryptoWellFormedPrimitivesδ P)
    (pk : _root_.SignalPqxdh.Bytes) (hpk : ∃ sk, pk = P.x25519Base sk) :
    IsQueryBoundP (simulateQ (primElimL sigAndDdhSpec P)
        ((sigKeyInd1KeyKindAtomicProgH S b).eval (fun _ => A.1.run) pk))
      (fun q => isDdhChalQuery q = true) (gdhQueryBudget S b) := by
  refine isQueryBoundP_of_coinDropRel _ (fun _ => by simp [isDdhChalQuery])
    (sigKeyInd1KeyKindAtomicProgH_elim P S b hP (fun _ => A.1.run) pk hpk) ?_
  rw [sigKeyInd1KeyKindAtomicProg_eval_eq]
  exact isQueryBoundP_simulateQ_primElimL P _ (fun _ => by simp [isDdhChalQuery]) _ _
    (((pqxdhKeyInd1KeyActiveCostedSims_simBounds S).sig_bounded b A).2.1 pk)

/-! ## `gdh` hoisted program -/

/-- DDH-challenge cap of the hoisted `gdh` program, modulo primitive elimination. -/
theorem fgKeyInd1KeyGapDhKindAtomicProgH_ddhCap (hP : CryptoWellFormedPrimitivesδ P)
    (U V : _root_.SignalPqxdh.Bytes)
    (hUV : (∃ u, U = P.x25519Base u) ∧ (∃ v, V = P.x25519Base v)) :
    IsQueryBoundP (simulateQ (primElimL sigAndDdhSpec P)
        ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval (fun _ => A.1.run) (U, V)))
      (fun q => isDdhChalQuery q = true) (gdhQueryBudget S b) := by
  refine isQueryBoundP_of_coinDropRel _ (fun _ => by simp [isDdhChalQuery])
    (fgKeyInd1KeyGapDhKindAtomicProgH_elim P S b hP (fun _ => A.1.run) (U, V) hUV) ?_
  rw [fgKeyInd1KeyGapDhKindAtomicProg_eval_eq]
  exact isQueryBoundP_simulateQ_primElimL P _ (fun _ => by simp [isDdhChalQuery]) _ _
    (((pqxdhKeyInd1KeyActiveCostedSims_simBounds S).gdh_bounded b A).1 U V)

/-- Sig-challenge cap of the hoisted `gdh` program, modulo primitive elimination. -/
theorem fgKeyInd1KeyGapDhKindAtomicProgH_sigCap (hP : CryptoWellFormedPrimitivesδ P)
    (U V : _root_.SignalPqxdh.Bytes)
    (hUV : (∃ u, U = P.x25519Base u) ∧ (∃ v, V = P.x25519Base v)) :
    IsQueryBoundP (simulateQ (primElimL sigAndDdhSpec P)
        ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval (fun _ => A.1.run) (U, V)))
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) := by
  refine isQueryBoundP_of_coinDropRel _ (fun _ => by simp [isSigChalQuery])
    (fgKeyInd1KeyGapDhKindAtomicProgH_elim P S b hP (fun _ => A.1.run) (U, V) hUV) ?_
  rw [fgKeyInd1KeyGapDhKindAtomicProg_eval_eq]
  exact isQueryBoundP_simulateQ_primElimL P _ (fun _ => by simp [isSigChalQuery]) _ _
    (((pqxdhKeyInd1KeyActiveCostedSims_simBounds S).gdh_bounded b A).2.1 U V)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndKHQueryCaps
