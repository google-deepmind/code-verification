/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqQueriesInKeyInd  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs -- proof-setup: allow-public-import

/-!
# `RedQueriesIn (TagSmall w enc)` for the single-stage Auth kind reductions (`PqQueriesInAuth`)

Untrusted. For `64 ≤ w`, every (static) query tag of the single-stage one-key Auth kind
reductions `sig` (`a1s2KindProg`) and `gdh` (`a1g2KindProg`) of `pqxdhAuth1KeyKindCostedSims`
has a code `≤ wordCap w` under `pqAuthSigAndDdhTC`. Proved by the structural walker `qin_tac`
(through the PQXDH lifting combinators, including `Comp.liftChal` / `AuthPrf.liftPrimComp`),
closing each tag obligation by `decide`.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqQueriesInAuth

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (TagSmall)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode pqAuthSigAndDdhTC)

/-- `qin_pqa hw`: as `qin_pq`, with the Auth challenger lifts added. -/
macro "qin_pqa" hw:term : tactic => `(tactic| (
  qin_tac [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftBase,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftGdhToSigDdh,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftGdhComp,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftChal,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftPrimComp]
  all_goals exact Computational.Proofs.WordRAM.Compile.PqQueriesInKeyInd.tagSmall_of64 $hw (by decide)))

section AuthGdh

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindProg
  a1s2KindProg)
open _root_.SignalPqxdh (Setup QueryBudget)

variable {w : Nat} (S : Setup) (b : QueryBudget)

theorem a1s2_init (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthSigAndDdhTC.enc) (a1s2KindProg S b).init := by
  qin_pqa _hw

theorem a1s2_handle (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthSigAndDdhTC.enc) (a1s2KindProg S b).handle := by
  qin_pqa hw

theorem a1s2_finish (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthSigAndDdhTC.enc) (a1s2KindProg S b).finish := by
  qin_pqa _hw

theorem a1g2_init (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthSigAndDdhTC.enc) (a1g2KindProg S b).init := by
  qin_pqa _hw

theorem a1g2_handle (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthSigAndDdhTC.enc) (a1g2KindProg S b).handle := by
  qin_pqa hw

theorem a1g2_finish (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthSigAndDdhTC.enc) (a1g2KindProg S b).finish := by
  qin_pqa hw

theorem a1s2_red (hw : 64 ≤ w) :
    RedQueriesIn (TagSmall w pqAuthSigAndDdhTC.enc) (a1s2KindProg S b) :=
  ⟨a1s2_init S b hw, a1s2_handle S b hw, a1s2_finish S b hw⟩

theorem a1g2_red (hw : 64 ≤ w) :
    RedQueriesIn (TagSmall w pqAuthSigAndDdhTC.enc) (a1g2KindProg S b) :=
  ⟨a1g2_init S b hw, a1g2_handle S b hw, a1g2_finish S b hw⟩

end AuthGdh

end Computational.Proofs.WordRAM.Compile.PqQueriesInAuth
