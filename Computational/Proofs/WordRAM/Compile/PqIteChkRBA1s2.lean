/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`compIteChkR` in the statements)
public import Computational.Proofs.WordRAM.Compile.PqIteNatSafe
-- proof-setup: allow-public-import (the kind program in the statements)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
import Computational.Proofs.WordRAM.Compile.CompIteChkRLemmas
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# `compIteChkR pqAnyB pqLenB` for `a1s2KindProg`

Untrusted, proofs-only. Every expression-ite arm and fold body passes the `armOk pqAnyB pqLenB`
site check, by `kernel_rfl` with the same splitting as the `compOpsB (opBlobB 2)` proofs in
`PqOpsBlob*` (generic lemmas from `CompIteChkRLemmas`).
-/

public section

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1s2KindHandle a1s2KindProg)

namespace Computational.Proofs.WordRAM.Compile.PqIteChkRBA1s2

open Computational.Proofs.WordRAM.Compile.CompIteChkRLemmas (compIteChkR_caseSum)
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.Compile.PqIteNatSafe (compIteChkR exprIteChkR pqAnyB pqLenB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (dispatchAuthQ)

open Computational.Proofs.SignalPqxdh.AtomicLift (exprRename compRename)

/-- `init` of `a1s2KindProg` passes `compIteChkR pqAnyB pqLenB`. -/
theorem a1s2_iteR_init (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compIteChkR pqAnyB pqLenB (a1s2KindProg S b).init = true := by
  kernel_rfl

/-- `handle` of `a1s2KindProg` passes `compIteChkR pqAnyB pqLenB`. -/
theorem a1s2_iteR_handle (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compIteChkR pqAnyB pqLenB (a1s2KindProg S b).handle = true := by
  simp only [a1s2KindProg, a1s2KindHandle, dispatchAuthQ]
  refine compIteChkR_caseSum ?_ ?_ ?_
  iterate 10 on_goal -1 => refine compIteChkR_caseSum ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

/-- `finish` of `a1s2KindProg` passes `compIteChkR pqAnyB pqLenB`. -/
theorem a1s2_iteR_finish (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compIteChkR pqAnyB pqLenB (a1s2KindProg S b).finish = true := by
  kernel_rfl

end Computational.Proofs.WordRAM.Compile.PqIteChkRBA1s2
