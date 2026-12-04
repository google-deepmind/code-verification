/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.LegFixOkBase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigWire -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndShcrWire -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh -- proof-setup: allow-public-import

/-!
# LegFixOkKeyInd

**Checked by Lean.** Per-field `allOpsE legFixOkE` checks for the legacy KeyInd programs (sig, shcr, gapDh).
Split out of `LegFixOk` (which re-exports it) to keep each module under the 10G build cap.
-/
open Computational.Proofs.SignalPqxdh.PqFixLift (legFixOkE)
open ReductionDsl (Comp Ty Var)
open SignalPqxdh (QueryBudget Setup)
open SignalPqxdh.Security.ReductionDsl.KeyInd (Ext)

public section

namespace Computational.Proofs.SignalPqxdh.LegFixOkKeyInd

open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred)
open Computational.Proofs.SignalPqxdh.LegFixOkBase (allOpsE_bind_of allOpsE_cite_of allOpsE_ite_of)

set_option autoImplicit false

open _root_.ReductionDsl (Comp Expr Var Ty Iface CostedReduction TwoStageCostedReduction)
open SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface B)

/-! ## `fgKeyIndGapDh2Prog.init`: parameter samplers with `if S.N_* = 0` -/

section GapDh

theorem samplePrin2C_legFix (S : Setup) {Δ : List (Ty pqSig)} :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.samplePrin2C S (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold SignalPqxdh.Security.ReductionDsl.KeyInd.samplePrin2C; split <;> rfl
theorem sampleSpkPair2C_legFix (S : Setup) {Δ : List (Ty pqSig)} :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.sampleSpkPair2C S (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold SignalPqxdh.Security.ReductionDsl.KeyInd.sampleSpkPair2C; split <;> rfl
theorem sampleOpkTriple2C_legFix (S : Setup) {Δ : List (Ty pqSig)} :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.sampleOpkTriple2C S (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold SignalPqxdh.Security.ReductionDsl.KeyInd.sampleOpkTriple2C; split <;> rfl
theorem sampleSendOpkTarget2C_legFix (S : Setup) {Δ : List (Ty pqSig)} :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.sampleSendOpkTarget2C S (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold SignalPqxdh.Security.ReductionDsl.KeyInd.sampleSendOpkTarget2C; split <;> rfl
theorem sampleSendNoOpkTarget2C_legFix (S : Setup) {Δ : List (Ty pqSig)} :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.sampleSendNoOpkTarget2C S (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold SignalPqxdh.Security.ReductionDsl.KeyInd.sampleSendNoOpkTarget2C; split <;> rfl

theorem bernoulliRatioGdhC_legFix {Δ : List (Ty pqSig)} (A B' : Nat) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.bernoulliRatioGdhC (Δ := Δ) A B').allOpsE legFixOkE = true := by
  unfold SignalPqxdh.Security.ReductionDsl.KeyInd.bernoulliRatioGdhC
  repeat' split
  all_goals rfl

theorem chooseArm2C_legFix {Γ₁ Δ : List (Ty pqSig)} {α : Ty pqSig} [Ext Γ₁ Δ] (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ' : List (Ty pqSig)} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' α)
    (h1 : ∀ {Δ' : List (Ty pqSig)} [Ext Γ₁ Δ'], (c1 (Δ' := Δ')).allOpsE legFixOkE = true)
    (h2 : ∀ {Δ' : List (Ty pqSig)} [Ext Γ₁ Δ'], (c2 (Δ' := Δ')).allOpsE legFixOkE = true) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2).allOpsE legFixOkE = true := by
  unfold SignalPqxdh.Security.ReductionDsl.KeyInd.chooseArm2C
  split
  · exact h2
  split
  · exact h1
  exact allOpsE_bind_of (bernoulliRatioGdhC_legFix _ _) (allOpsE_cite_of rfl h1 h2)

theorem sampleSendTarget2C_legFix (S : Setup) {Δ : List (Ty pqSig)} :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.sampleSendTarget2C S (Δ := Δ)).allOpsE legFixOkE = true := by
  unfold SignalPqxdh.Security.ReductionDsl.KeyInd.sampleSendTarget2C
  split
  · rfl
  exact chooseArm2C_legFix _ _ _ _ (sampleSendOpkTarget2C_legFix S)
    (sampleSendNoOpkTarget2C_legFix S)

theorem initParams2C_legFix (S : Setup) {Γ₁ Δ : List (Ty pqSig)} [Ext Γ₁ Δ]
    (uv : Var Γ₁ (.prod (B 32) (B 32))) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.initParams2C S (Δ := Δ) uv).allOpsE legFixOkE = true := by
  unfold SignalPqxdh.Security.ReductionDsl.KeyInd.initParams2C
  split
  · rfl
  refine chooseArm2C_legFix _ _ _ _ (chooseArm2C_legFix _ _ _ _ ?_ ?_)
    (chooseArm2C_legFix _ _ _ _ ?_ ?_)
  · intros
    exact allOpsE_bind_of (samplePrin2C_legFix S) (allOpsE_bind_of (sampleSpkPair2C_legFix S) rfl)
  · intros
    exact allOpsE_bind_of (sampleSendTarget2C_legFix S)
      (allOpsE_bind_of (sampleSpkPair2C_legFix S) rfl)
  · intros
    exact allOpsE_bind_of (sampleSendTarget2C_legFix S)
      (allOpsE_bind_of (samplePrin2C_legFix S) rfl)
  · intros
    exact allOpsE_bind_of (sampleSendOpkTarget2C_legFix S)
      (allOpsE_bind_of (sampleOpkTriple2C_legFix S) rfl)

end GapDh

/-! ## Per-field checks -/

theorem sigKeyInd_init_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.sigKeyIndDslProg true S b).init.allOpsE legFixOkE = true := by
  rfl
theorem sigKeyInd_handle_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.sigKeyIndDslProg true S b).handle.allOpsE legFixOkE = true := by
  rfl
theorem sigKeyInd_finish_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.sigKeyIndDslProg true S b).finish.allOpsE legFixOkE = true := by
  dsimp only [SignalPqxdh.Security.ReductionDsl.KeyInd.sigKeyIndDslProg, SignalPqxdh.Security.ReductionDsl.KeyInd.sigKeyIndProg]; split <;> rfl

/-- `allOpsE legFixOkE` for the legacy `sigKeyInd` reduction program. -/
theorem sigKeyInd_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.sigKeyIndDslProg true S b).allOpsE legFixOkE = true :=
  Computational.Proofs.SignalPqxdh.LegFixOkBase.CostedReduction.allOpsE_of
    (sigKeyInd_init_legFix S b) (sigKeyInd_handle_legFix S b) (sigKeyInd_finish_legFix S b)

theorem shcrKeyInd_init_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.shcrKeyIndDslProg S b).init.allOpsE legFixOkE = true := by
  repeat' first | apply allOpsE_ite_of | apply allOpsE_bind_of | apply allOpsE_cite_of | rfl
theorem shcrKeyInd_handlePre_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.shcrKeyIndDslProg S b).handlePre.allOpsE legFixOkE = true := by
  rfl
theorem shcrKeyInd_handlePost_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.shcrKeyIndDslProg S b).handlePost.allOpsE legFixOkE = true := by
  rfl
theorem shcrKeyInd_chDone_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.shcrKeyIndDslProg S b).chDone.allOpsE legFixOkE = true := by
  rfl
theorem shcrKeyInd_resume_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.shcrKeyIndDslProg S b).resume.allOpsE legFixOkE = true := by
  rfl
theorem shcrKeyInd_finish_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.shcrKeyIndDslProg S b).finish.allOpsE legFixOkE = true := by
  rfl

/-- `allOpsE legFixOkE` for the legacy `shcrKeyInd` reduction program. -/
theorem shcrKeyInd_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.shcrKeyIndDslProg S b).allOpsE legFixOkE = true :=
  Computational.Proofs.SignalPqxdh.LegFixOkBase.TwoStageCostedReduction.allOpsE_of
    (shcrKeyInd_init_legFix S b) (shcrKeyInd_handlePre_legFix S b)
    (shcrKeyInd_handlePost_legFix S b) (shcrKeyInd_chDone_legFix S b) (shcrKeyInd_resume_legFix S b)
    (shcrKeyInd_finish_legFix S b)

theorem fgKeyIndGapDh_init_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.fgKeyIndGapDh2Prog S b.q_total).init.allOpsE legFixOkE = true := by
  exact allOpsE_bind_of (allOpsE_bind_of rfl (allOpsE_bind_of (initParams2C_legFix S _)
    (allOpsE_bind_of rfl rfl))) rfl
theorem fgKeyIndGapDh_handle_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.fgKeyIndGapDh2Prog S b.q_total).handle.allOpsE legFixOkE = true := by
  kernel_rfl
theorem fgKeyIndGapDh_finish_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.fgKeyIndGapDh2Prog S b.q_total).finish.allOpsE legFixOkE = true := by
  rfl

/-- `allOpsE legFixOkE` for the legacy `fgKeyIndGapDh` reduction program. -/
theorem fgKeyIndGapDh_legFix (S : Setup) (b : QueryBudget) :
    (SignalPqxdh.Security.ReductionDsl.KeyInd.fgKeyIndGapDh2Prog S b.q_total).allOpsE legFixOkE = true :=
  Computational.Proofs.SignalPqxdh.LegFixOkBase.CostedReduction.allOpsE_of
    (fgKeyIndGapDh_init_legFix S b) (fgKeyIndGapDh_handle_legFix S b)
    (fgKeyIndGapDh_finish_legFix S b)

end Computational.Proofs.SignalPqxdh.LegFixOkKeyInd
