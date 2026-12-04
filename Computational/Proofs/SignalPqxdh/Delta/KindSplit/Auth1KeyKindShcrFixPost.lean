/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.SignalPqxdh.LegFixOkBase

/-!
# `allOpsE pqFixOkE` for `shcrKindHandlePostC` of the one-key per-query-kind `Auth` `shcr` reduction

**Checked by Lean.** Split out of `Auth1KeyKindShcrFix` (which uses it) to keep each module under
the 10G build cap: the `handlePost` `kernel_rfl` check is memory-heavy, and Lean checks the theorems of
one file in parallel. The handler is split per `dispatchAuthQ` arm (`allOpsE_caseSum_of`), each arm
closed by its own `kernel_rfl` aux lemma (the kernel evaluates the side condition; the elaborator's
`whnf` times out on this program, which is open in `S`, `F`). Mirrors `Auth1KeyKindCpaFixPost`.
-/
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (shcrKindHandlePostC)
open SignalPqxdh (Setup)

public section

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrFixPost

open Computational.Proofs.SignalPqxdh.LegFixOkBase (allOpsE_caseSum_of)
open Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)

set_option autoImplicit false

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  dispatchAuthQ)

variable (S : Setup) (F : AuthKindFuels)

theorem shcr_handlePost : (shcrKindHandlePostC S F).allOpsE pqFixOkE = true := by
  simp only [shcrKindHandlePostC, dispatchAuthQ]
  repeat' with_reducible refine allOpsE_caseSum_of ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrFixPost
