/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonPrfMkWidenX  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.LenAIRfl  -- proof-setup: allow-public-import

/-!
# Boolean `FuelPoly` Certificate Form (`polyB`, `polyB_sound`, `cert_of_polyB`) (`AuthMkSimStepDynXOnDefs`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Provides the boolean field-wise `FuelPoly` certificate predicate `polyB` (checked via `kernel_rfl`
without lazy-delta blowup) and its `canonPrfMkC` lifting lemma `cert_of_polyB`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs

open _root_.ReductionDsl (Comp Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqPrfMkIface)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (EnvBShp FuelPoly LoopCapTag
  evalCompDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkRawCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfMkC mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonPrfMkWidenX (canonPrfMkQueryX canonPrfMkC_eq_X)

/-- Boolean field-wise equality check of an evaluator result against a fuel polynomial. -/
@[expose] def polyB : Option FuelPoly → FuelPoly → Bool
  | none, _ => false
  | some p, q => p.c.beq q.c && p.kOn.beq q.kOn && p.kOn2.beq q.kOn2 && p.kDh.beq q.kDh &&
      p.kDh2.beq q.kDh2 && p.kRo.beq q.kRo && p.kH.beq q.kH && p.kL.beq q.kL &&
      p.kHL.beq q.kHL && p.kOnL.beq q.kOnL && p.kDhL.beq q.kDhL

theorem polyB_sound : ∀ (o : Option FuelPoly) (q : FuelPoly), polyB o q = true → o = some q
  | none, _, h => by simp [polyB] at h
  | some ⟨_, _, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _, _, _⟩, h => by
      simp only [polyB, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
      subst_vars; rfl

/-- A `polyB` certificate on the `mapQueryComp` form gives the `evalCompDXG` certificate on
`canonPrfMkC`. -/
theorem cert_of_polyB {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) (cs : List LoopCapTag) (sh : EnvBShp Γ) (p : FuelPoly)
    (h : polyB ((evalCompDXG auMkOpH auMkRawCH cs sh
      (mapQueryComp (fun g e => canonPrfMkQueryX tightWidths g e) c)).map (·.1)) p = true) :
    (evalCompDXG auMkOpH auMkRawCH cs sh (canonPrfMkC tightWidths c)).map (·.1) = some p := by
  rw [canonPrfMkC_eq_X]; exact polyB_sound _ _ h

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs
