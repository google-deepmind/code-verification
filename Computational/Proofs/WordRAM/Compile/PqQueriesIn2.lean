/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim2On  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth

/-!
# `RedQueriesIn2 (TagSmall w enc)` for the two-stage PQXDH kind reductions (`PqQueriesIn2`)

Untrusted. For `64 ≤ w`, every (static) query tag of the three two-stage kind reductions has a
code `≤ wordCap w`:

* KeyInd `shcr` (`shcrKeyInd1KeyKindAtomicProg`, `pqPrimTC`);
* Auth `shcr` (`shcrAuth1KeyKindProg`, `pqAuthPrimTC`);
* Auth `cpa` (`aeadCpa1KeyKindProg`, `pqAuthPrimTC`).

Proved by the structural walkers `qin_pq` / `qin_pqa` / `qin_pqh`, closing each tag obligation by
`decide`.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqQueriesIn2

set_option autoImplicit false

open _root_.SignalPqxdh (Setup QueryBudget)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (TagSmall)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode pqPrimTC pqAuthPrimTC)

variable {w : Nat} (S : Setup) (b : QueryBudget)

/-! ## 1. KeyInd `shcr` -/

section ShcrKeyInd

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcrKeyInd1KeyKindAtomicProg)

theorem shcrK_init (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrimTC.enc) (shcrKeyInd1KeyKindAtomicProg S b).init := by
  qin_pq _hw

theorem shcrK_chDone (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrimTC.enc) (shcrKeyInd1KeyKindAtomicProg S b).chDone := by
  qin_pq _hw

theorem shcrK_finish (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrimTC.enc) (shcrKeyInd1KeyKindAtomicProg S b).finish := by
  qin_pq _hw

end ShcrKeyInd

/-! ## 2. Auth `shcr` -/

section ShcrAuth

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (aeadCpa1KeyKindProg
  shcrAuth1KeyKindProg)

end ShcrAuth

/-! ## 3. Auth `cpa` -/

section CpaAuth

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (aeadCpa1KeyKindProg
  shcrAuth1KeyKindProg)

theorem cpa_init (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (aeadCpa1KeyKindProg S b).init := by
  qin_pqa _hw

theorem cpa_handlePre (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (aeadCpa1KeyKindProg S b).handlePre := by
  qin_pqa _hw

theorem cpa_chDone (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (aeadCpa1KeyKindProg S b).chDone := by
  qin_pqa _hw

theorem cpa_resume (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (aeadCpa1KeyKindProg S b).resume := by
  qin_pqa _hw

theorem cpa_handlePost (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (aeadCpa1KeyKindProg S b).handlePost := by
  qin_pqa _hw

theorem cpa_finish (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (aeadCpa1KeyKindProg S b).finish := by
  qin_pqa _hw

end CpaAuth

end Computational.Proofs.WordRAM.Compile.PqQueriesIn2
