/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import

/-!
# The wire bridge is sound

Untrusted. `wireBridge_sound : WireBridgeSound I O`: simulating the wire-level semantics
`wireEval` of a `Comp` through `wireBridge I` (coins by `I.fwdU`, wire queries by
`I.dec g x <$> query (I.enc g x)`) is `Comp.eval`.

The proof is an induction on `Comp`. Each monadic loop combinator commutes with any
`simulateQ` (`simulateQ_iterM`, `simulateQ_findML`, …), and the coin path composes:
`simulateQ (wireBridge I) ∘ simulateQ (wireCoins I) = simulateQ I.fwdU` (`simulateQ_wireCoins`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.WireBridge

open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface iterM findML anyML mapML consumeFirstML foldML)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireCoins wireEval wireBridge
  WireBridgeSound)
open OracleComp OracleSpec

section Loops

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
  (impl : QueryImpl spec (OracleComp spec'))

theorem simulateQ_iterM {α : Type} (f : α → OracleComp spec α) (g : α → OracleComp spec' α)
    (h : ∀ a, simulateQ impl (f a) = g a) :
    ∀ (n : Nat) (a : α), simulateQ impl (iterM f n a) = iterM g n a
  | 0, a => by simp [iterM]
  | n + 1, a => by simp [iterM, h, simulateQ_iterM f g h n]

theorem simulateQ_findML {α : Type} (p : α → OracleComp spec Bool) (q : α → OracleComp spec' Bool)
    (h : ∀ a, simulateQ impl (p a) = q a) :
    ∀ xs : List α, simulateQ impl (findML p xs) = findML q xs
  | [] => by simp [findML]
  | x :: xs => by
    simp only [findML, simulateQ_bind, h]
    congr 1; funext b; cases b <;> simp [simulateQ_findML p q h xs]

theorem simulateQ_anyML {α : Type} (p : α → OracleComp spec Bool) (q : α → OracleComp spec' Bool)
    (h : ∀ a, simulateQ impl (p a) = q a) :
    ∀ xs : List α, simulateQ impl (anyML p xs) = anyML q xs
  | [] => by simp [anyML]
  | x :: xs => by
    simp only [anyML, simulateQ_bind, h]
    congr 1; funext b; cases b <;> simp [simulateQ_anyML p q h xs]

theorem simulateQ_mapML {α β : Type} (f : α → OracleComp spec β) (g : α → OracleComp spec' β)
    (h : ∀ a, simulateQ impl (f a) = g a) :
    ∀ xs : List α, simulateQ impl (mapML f xs) = mapML g xs
  | [] => by simp [mapML]
  | x :: xs => by simp [mapML, h, simulateQ_mapML f g h xs]

theorem simulateQ_consumeFirstML {α : Type} (p : α → OracleComp spec Bool)
    (q : α → OracleComp spec' Bool) (mark : α → α) (h : ∀ a, simulateQ impl (p a) = q a) :
    ∀ xs : List α, simulateQ impl (consumeFirstML p mark xs) = consumeFirstML q mark xs
  | [] => by simp [consumeFirstML]
  | x :: xs => by
    simp only [consumeFirstML, simulateQ_bind, h]
    congr 1; funext b; cases b <;> simp [simulateQ_consumeFirstML p q mark h xs]

theorem simulateQ_foldML {α β : Type} (f : α → β → OracleComp spec β)
    (g : α → β → OracleComp spec' β) (h : ∀ a b, simulateQ impl (f a b) = g a b) :
    ∀ (b : β) (xs : List α), simulateQ impl (foldML f b xs) = foldML g b xs
  | b, [] => by simp [foldML]
  | b, x :: xs => by simp [foldML, h, simulateQ_foldML f g h]

end Loops

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- The coin path composes to `I.liftP`. -/
theorem simulateQ_wireCoins {α : Type} (p : ProbComp α) :
    simulateQ (wireBridge I) (simulateQ (wireCoins I) p) = I.liftP p := by
  rw [← QueryImpl.simulateQ_compose]
  unfold Iface.liftP
  congr 1
  apply QueryImpl.ext
  intro n
  simp [QueryImpl.compose, wireCoins, wireBridge]

/-- **The wire bridge is sound.** -/
theorem wireBridge_sound : WireBridgeSound I O := by
  intro Γ t c
  induction c with
  | ret e => intro ρ; simp [wireEval, Comp.eval]
  | bind c k ihc ihk => intro ρ; simp [wireEval, Comp.eval, ihc, ihk]
  | ite b c d ihc ihd =>
    intro ρ; simp only [wireEval, Comp.eval]; split <;> simp [ihc, ihd]
  | caseOpt e n s ihn ihs =>
    intro ρ; simp only [wireEval, Comp.eval]; rcases h : e.eval ρ with _ | x <;> simp [ihn, ihs]
  | caseSum e l r ihl ihr =>
    intro ρ; simp only [wireEval, Comp.eval]; rcases h : e.eval ρ with x | y <;> simp [ihl, ihr]
  | sample s e => intro ρ; simp only [wireEval, Comp.eval]; exact simulateQ_wireCoins _
  | query g e =>
    intro ρ; simp only [wireEval, Comp.eval]
    exact simulateQ_HasQuery_query (impl := wireBridge I) (Sum.inr ⟨g, e.eval ρ⟩)
  | iter n e body ih =>
    intro ρ; simp only [wireEval, Comp.eval]
    exact simulateQ_iterM _ _ _ (fun a => ih _) _ _
  | findM K l p ih =>
    intro ρ; simp only [wireEval, Comp.eval]
    exact simulateQ_findML _ _ _ (fun a => ih _) _
  | anyM K l p ih =>
    intro ρ; simp only [wireEval, Comp.eval]
    exact simulateQ_anyML _ _ _ (fun a => ih _) _
  | mapM K l f ih =>
    intro ρ; simp only [wireEval, Comp.eval]
    exact simulateQ_mapML _ _ _ (fun a => ih _) _
  | consumeFirstM K l p mk ih =>
    intro ρ; simp only [wireEval, Comp.eval]
    exact simulateQ_consumeFirstML _ _ _ _ (fun a => ih _) _
  | foldM K l z f ih =>
    intro ρ; simp only [wireEval, Comp.eval]
    exact simulateQ_foldML _ _ _ (fun a b => ih _) _ _

end Computational.Proofs.WordRAM.Compile.WireBridge
