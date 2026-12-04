/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindCpaFixPre
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindCpaFixPost
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.SignalPqxdh.LegFixOkBase

/-!
# Fixed-width operator side conditions for the one-key per-query-kind `Auth` `cpa` reduction

**Checked by Lean.** Proves `allOpsE pqFixOkE = true` for `aeadCpa1KeyKindProg`, one lemma per
stage, each closed by `kernel_rfl` (the kernel evaluates the side condition; the elaborator's `whnf`
times out on these programs, which are open in `S`, `F`). The two heavy handler checks
`cpa_handlePre` and `cpa_handlePost` live in `Auth1KeyKindCpaFixPre` / `Auth1KeyKindCpaFixPost`
to keep each module under the 10G build cap.
-/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (aeadCpa1KeyKindProg cpaKindChDoneC cpaKindFinishC cpaKindInitC cpaKindResumeC)
open ReductionDsl (Iface Ops Sig TwoStageCostedReduction Ty)
open SignalPqxdh (QueryBudget Setup)

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindCpaFix

open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindCpaFixPost (cpa_handlePost)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindCpaFixPre (cpa_handlePre)
open Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.ReductionDsl (Sig Ops Ty Comp Iface TwoStageCostedReduction)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)

variable (S : Setup) (F : AuthKindFuels)

private theorem cpa_init (b : QueryBudget) : (cpaKindInitC S b).allOpsE pqFixOkE = true := by
  kernel_rfl

private theorem cpa_chDone : cpaKindChDoneC.allOpsE pqFixOkE = true := by
  kernel_rfl

private theorem cpa_resume : (cpaKindResumeC S).allOpsE pqFixOkE = true := by
  kernel_rfl

private theorem cpa_finish : (cpaKindFinishC S F).allOpsE pqFixOkE = true := by
  kernel_rfl

theorem aeadCpa1KeyKindProg_fix (b : QueryBudget) :
    (aeadCpa1KeyKindProg S b).allOpsE pqFixOkE = true :=
  Computational.Proofs.SignalPqxdh.LegFixOkBase.TwoStageCostedReduction.allOpsE_of
    (cpa_init S b) (cpa_handlePre S _) (cpa_handlePost S _)
    cpa_chDone (cpa_resume S) (cpa_finish S _)

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindCpaFix
