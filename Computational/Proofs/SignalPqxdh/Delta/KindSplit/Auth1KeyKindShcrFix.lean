/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrFixPre
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrFixPost
import Computational.Proofs.SignalPqxdh.LegFixOkBase
import Computational.Proofs.SignalPqxdh.PqFixLift
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# Fixed-width operator side conditions for the one-key per-query-kind `Auth` `shcr` reduction

**Checked by Lean.** Proves `allOpsE pqFixOkE = true` for `shcrAuth1KeyKindProg`, one lemma per
stage. The only `Setup`-dependent branch (the `if` in the legacy `init`) is split explicitly; every
other stage is closed by `kernel_rfl` (the kernel evaluates the side condition; the elaborator's
`whnf` times out on these programs, which are open in `S`, `F`). The two heavy handler checks
`shcr_handlePre` and `shcr_handlePost` live in `Auth1KeyKindShcrFixPre` / `Auth1KeyKindShcrFixPost`
to keep each module under the 10G build cap.
-/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (shcrAuth1KeyKindProg shcrKindChDoneC shcrKindFinishC shcrKindInitC shcrKindResumeC)
open ReductionDsl (Iface Ops Sig TwoStageCostedReduction Ty)
open SignalPqxdh (QueryBudget Setup)

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrFix

open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrFixPost (shcr_handlePost)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrFixPre (shcr_handlePre)
open Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.ReductionDsl (Sig Ops Ty Comp Iface TwoStageCostedReduction)
open Computational.Proofs.SignalPqxdh.PqFixLift (mapComp_allOpsE queryFixOk_tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)

variable (S : Setup) (F : AuthKindFuels)

private theorem shcr_init (b : QueryBudget) : (shcrKindInitC S b).allOpsE pqFixOkE = true := by
  simp only [shcrKindInitC, _root_.ReductionDsl.Comp.allOpsE, Bool.and_eq_true]
  refine ⟨mapComp_allOpsE queryFixOk_tlAuthPrim _ ?_, rfl⟩
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC
  split <;> kernel_rfl

private theorem shcr_chDone : (shcrKindChDoneC S F).allOpsE pqFixOkE = true := by
  kernel_rfl

private theorem shcr_resume : (shcrKindResumeC S F).allOpsE pqFixOkE = true := by
  kernel_rfl

private theorem shcr_finish : (shcrKindFinishC S F).allOpsE pqFixOkE = true := by
  kernel_rfl

theorem shcrAuth1KeyKindProg_fix (b : QueryBudget) :
    (shcrAuth1KeyKindProg S b).allOpsE pqFixOkE = true :=
  Computational.Proofs.SignalPqxdh.LegFixOkBase.TwoStageCostedReduction.allOpsE_of
    (shcr_init S b) (shcr_handlePre S _) (shcr_handlePost S _)
    (shcr_chDone S _) (shcr_resume S _) (shcr_finish S _)

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrFix
