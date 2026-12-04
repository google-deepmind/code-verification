/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.Link -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCkCpaKHRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine -- proof-setup: allow-public-import

/-!
# Unconditional Closure of `AuthCkCpaHElim`, `AuthPrfCpaHElim`, and Hoisted `KeyInd.shcr` `RunEqD2`

Packages the pure-DSL `primElim0` refinements of `AuthCkCpaKHRefine` and `KeyIndShcrKHProgRefine`
into the `Link`-level `RunEqD2` and `AuthCkCpaHElim` / `AuthPrfCpaHElim` obligations:

1. `runEqD2_of_primElim0_forget`: lifts two-stage `primElim0 P` refinement up to any intermediate
   state map `f : S₂ → S₁` (`Prod.map id f <$> ...` in stage 1, `a₂ (f m) y` in stage 2) directly
   to heterogeneous `RunEqD2` on `primBaseImpl P`.
2. `aeadCpa1KeyKindProgH_cpa_elim`, `authCkCpaHElim_proved`, and `authPrfCpaHElim_proved`:
   unconditionally discharge `Link.AuthCkCpaHElim S P b A` and `Link.AuthPrfCpaHElim S P b A`.
3. `shcrKeyInd1KeyKindAtomicProgH_shcr_elim`: heterogeneous `RunEqD2` between
   `shcrKeyInd1KeyKindAtomicProgH S b` and `shcrKeyInd1KeyKindAtomicProg S b` for any `YOK`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthElimClosed

open OracleComp OracleSpec
open _root_.SignalPqxdh (AuthAdversary BoundedAdv Bytes PrimBaseSpec Primitives QueryBudget Setup
  authSpec keyIndSpec primBaseImpl)
open Computational.Proofs.ReductionDsl.StepSimTwoStage (forgetMid)
open Computational.Proofs.ReductionDsl.StepSimUnder (simulateQ_simulateQ_of_absorb)
open Computational.Proofs.WordRAM.Compile.ReSampDist (liftImpl run_liftImpl)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (RunEqD2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (runEqD_of_primElim0)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcrKeyInd1KeyKindAtomicProg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (absorb_primBaseImpl
  primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHArmsRefine (liftK)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine (shcrKeyInd1KeyKindAtomicProgH_eval1_elim
  shcrKeyInd1KeyKindAtomicProgH_eval2_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (aeadCpa1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (aeadCpa1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCkCpaKHRefine (aeadCpa1KeyKindProgH_eval1_elim
  aeadCpa1KeyKindProgH_eval2_elim liftCpa prfCk1KeyKindProgH_elim)

private theorem absorb_liftImpl_primBaseImpl (P : Primitives) (t : PrimBaseSpec.Domain) :
    simulateQ (liftImpl (primBaseImpl P)) (primElim0 P t) = liftImpl (primBaseImpl P) t := by
  apply StateT.ext; intro u
  rw [run_liftImpl, absorb_primBaseImpl P t]
  dsimp only [liftImpl]
  rw [StateT.run_lift]
  simp only [map_eq_bind_pure_comp, Function.comp_def]

/-- Generic conversion from two-stage `primElim0 P` refinement up to an intermediate-state map
`f : S₂ → S₁` into heterogeneous `RunEqD2` over `primBaseImpl P`. -/
theorem runEqD2_of_primElim0_forget (P : Primitives)
    {C Y Out S₁ S₂ : Type} (YOK : Y → Prop) (f : S₂ → S₁)
    (a₁ : OracleComp PrimBaseSpec (C × S₁)) (a₂ : S₁ → Y → OracleComp PrimBaseSpec Out)
    (b₁ : OracleComp PrimBaseSpec (C × S₂)) (b₂ : S₂ → Y → OracleComp PrimBaseSpec Out)
    (h1 : simulateQ (primElim0 P) a₁ = Prod.map id f <$> simulateQ (primElim0 P) b₁)
    (h2 : ∀ m y, simulateQ (primElim0 P) (a₂ (f m) y) = simulateQ (primElim0 P) (b₂ m y)) :
    RunEqD2 (fun impl => impl = primBaseImpl P)
      (fun σ impl s => HEq σ Unit ∧ HEq impl (liftImpl (primBaseImpl P)) ∧ HEq s ())
      YOK a₁ a₂ b₁ b₂ := by
  intro impl himpl β Φ hΦ
  subst himpl
  have h1' : simulateQ (primBaseImpl P) a₁ =
      Prod.map id f <$> simulateQ (primBaseImpl P) b₁ := by
    rw [← simulateQ_simulateQ_of_absorb (primElim0 P) (primBaseImpl P) (absorb_primBaseImpl P) a₁,
      h1, simulateQ_map,
      simulateQ_simulateQ_of_absorb (primElim0 P) (primBaseImpl P) (absorb_primBaseImpl P) b₁]
  rw [h1', bind_map_left]
  refine EvalDistEq.bind_right _ fun cm => hΦ cm.1 _ _ fun y _ => ?_
  exact runEqD_of_primElim0 P
    (fun σ impl₂ s ⟨hσ, himpl₂, hs⟩ t => by
      cases hσ; cases himpl₂; cases hs
      exact absorb_liftImpl_primBaseImpl P t)
    (h2 cm.2 y)

/-- Two-stage `RunEqD2` equivalence between `aeadCpa1KeyKindProgH` and `aeadCpa1KeyKindProg`. -/
theorem aeadCpa1KeyKindProgH_cpa_elim (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    RunEqD2 (fun impl => impl = primBaseImpl P)
      (fun σ impl s => HEq σ Unit ∧ HEq impl (liftImpl (primBaseImpl P)) ∧ HEq s ())
      (fun _ => True)
      ((aeadCpa1KeyKindProgH S b).eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => (aeadCpa1KeyKindProgH S b).eval2 m y b.q_total false)
      ((aeadCpa1KeyKindProg S b).eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => (aeadCpa1KeyKindProg S b).eval2 m y b.q_total false) :=
  runEqD2_of_primElim0_forget P (fun _ => True) (forgetMid (G := authSpec S) id (liftCpa P))
    _ _ _ _
    (aeadCpa1KeyKindProgH_eval1_elim S b P (fun _ => A.1.run) () b.q_total false)
    (fun m y => aeadCpa1KeyKindProgH_eval2_elim S b P m y b.q_total false)

/-- Unconditional discharge of `Link.AuthCkCpaHElim`. -/
theorem authCkCpaHElim_proved (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    Computational.Proofs.WordRAM.Form1.Pqxdh.Link.AuthCkCpaHElim S P b A where
  ck_elim a c := prfCk1KeyKindProgH_elim S b P (fun _ => A.1.run) (a, c)
  cpa_elim := aeadCpa1KeyKindProgH_cpa_elim S P b A

/-- Unconditional discharge of `Link.AuthPrfCpaHElim`. -/
theorem authPrfCpaHElim_proved (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    Computational.Proofs.WordRAM.Form1.Pqxdh.Link.AuthPrfCpaHElim S P b A :=
  (authCkCpaHElim_proved S P b A).toAuthPrfCpaHElim

/-- Two-stage `RunEqD2` equivalence between `shcrKeyInd1KeyKindAtomicProgH` and
`shcrKeyInd1KeyKindAtomicProg` (cancelling `forgetMid id (liftK P)` across stages). -/
theorem shcrKeyInd1KeyKindAtomicProgH_shcr_elim (S : Setup) (P : Primitives) (b : QueryBudget)
    (YOK : Bytes × Bytes → Prop)
    (Adv : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (x : Bytes × Bytes) (fuel1 fuel2 : Nat) (dflt : Bool) :
    RunEqD2 (fun impl => impl = primBaseImpl P)
      (fun σ impl s => HEq σ Unit ∧ HEq impl (liftImpl (primBaseImpl P)) ∧ HEq s ())
      YOK
      ((shcrKeyInd1KeyKindAtomicProgH S b).eval1 Adv x fuel1 dflt)
      (fun m y => (shcrKeyInd1KeyKindAtomicProgH S b).eval2 m y fuel2 dflt)
      ((shcrKeyInd1KeyKindAtomicProg S b).eval1 Adv x fuel1 dflt)
      (fun m y => (shcrKeyInd1KeyKindAtomicProg S b).eval2 m y fuel2 dflt) :=
  runEqD2_of_primElim0_forget P YOK (forgetMid (G := keyIndSpec S) id (liftK P))
    _ _ _ _
    (shcrKeyInd1KeyKindAtomicProgH_eval1_elim S b P Adv x fuel1 dflt)
    (fun m y => shcrKeyInd1KeyKindAtomicProgH_eval2_elim S b P m y fuel2 dflt)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthElimClosed
