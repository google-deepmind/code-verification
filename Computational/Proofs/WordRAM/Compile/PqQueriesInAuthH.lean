/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqQueriesInAuth  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth

/-!
# `RedQueriesIn` for the hoisted Auth kind reductions (`PqQueriesInAuthH`, E8 lane A2)

Untrusted. Mirrors `PqQueriesInAuth` (sig, gdh) for the hoisted programs `a1s2KindProgH` /
`a1g2KindProgH` of `AuthGapDhKH`. Init and finish are shared with the unhoisted programs, so only
the handlers are re-walked (by the same structural walker `qin_pqa`).
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqQueriesInAuthH

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (TagSmall)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode pqAuthSigAndDdhTC)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuth (a1s2_init a1s2_finish a1g2_init
  a1g2_finish)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH
  a1s2KindProgH a1g2KindHandleH a1s2KindHandleH)
open _root_.SignalPqxdh (Setup QueryBudget)

variable {w : Nat} (S : Setup) (b : QueryBudget)

theorem a1s2H_handle (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthSigAndDdhTC.enc) (a1s2KindHandleH S b) := by
  qin_pqa hw

theorem a1g2H_handle (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthSigAndDdhTC.enc) (a1g2KindHandleH S b) := by
  qin_pqa hw

theorem a1s2H_red (hw : 64 ≤ w) :
    RedQueriesIn (TagSmall w pqAuthSigAndDdhTC.enc) (a1s2KindProgH S b) :=
  ⟨a1s2_init S b hw, a1s2H_handle S b hw, a1s2_finish S b hw⟩

theorem a1g2H_red (hw : 64 ≤ w) :
    RedQueriesIn (TagSmall w pqAuthSigAndDdhTC.enc) (a1g2KindProgH S b) :=
  ⟨a1g2_init S b hw, a1g2H_handle S b hw, a1g2_finish S b hw⟩

end Computational.Proofs.WordRAM.Compile.PqQueriesInAuthH
