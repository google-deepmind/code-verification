/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqQueriesIn2  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth

/-!
# `RedQueriesIn2` for the hoisted two-stage Auth kind reductions (`PqQueriesIn2AuthH`)

Untrusted, E8 lane A2. Mirrors the Auth `shcr` / `cpa` sections of `PqQueriesIn2` for the hoisted
programs `shcrAuth1KeyKindProgH` / `aeadCpa1KeyKindProgH` of `AuthCoreKArmsH`, by the same
structural walker `qin_pqa`.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqQueriesIn2AuthH

set_option autoImplicit false

open _root_.SignalPqxdh (Setup QueryBudget)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (TagSmall)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode pqPrimTC pqAuthPrimTC)

variable {w : Nat} (S : Setup) (b : QueryBudget)

/-! ## 1. Auth `shcr` -/

section ShcrAuth

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (aeadCpa1KeyKindProgH
  shcrAuth1KeyKindProgH)

theorem shcrAH_init (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (shcrAuth1KeyKindProgH S b).init := by
  qin_pqa _hw

theorem shcrAH_handlePre (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (shcrAuth1KeyKindProgH S b).handlePre := by
  qin_pqa _hw

theorem shcrAH_chDone (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (shcrAuth1KeyKindProgH S b).chDone := by
  qin_pqa _hw

theorem shcrAH_resume (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (shcrAuth1KeyKindProgH S b).resume := by
  qin_pqa _hw

theorem shcrAH_handlePost (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (shcrAuth1KeyKindProgH S b).handlePost := by
  qin_pqa _hw

theorem shcrAH_finish (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (shcrAuth1KeyKindProgH S b).finish := by
  qin_pqa _hw

theorem shcrAH_red (hw : 64 ≤ w) :
    RedQueriesIn2 (TagSmall w pqAuthPrimTC.enc) (shcrAuth1KeyKindProgH S b) :=
  ⟨shcrAH_init S b hw, shcrAH_handlePre S b hw, shcrAH_chDone S b hw,
    shcrAH_resume S b hw, shcrAH_handlePost S b hw, shcrAH_finish S b hw⟩

end ShcrAuth

/-! ## 2. Auth `cpa` -/

section CpaAuth

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (aeadCpa1KeyKindProgH
  shcrAuth1KeyKindProgH)

theorem cpaH_init (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (aeadCpa1KeyKindProgH S b).init := by
  qin_pqa _hw

theorem cpaH_handlePre (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (aeadCpa1KeyKindProgH S b).handlePre := by
  qin_pqa _hw

theorem cpaH_chDone (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (aeadCpa1KeyKindProgH S b).chDone := by
  qin_pqa _hw

theorem cpaH_resume (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (aeadCpa1KeyKindProgH S b).resume := by
  qin_pqa _hw

theorem cpaH_handlePost (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (aeadCpa1KeyKindProgH S b).handlePost := by
  qin_pqa _hw

theorem cpaH_finish (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqAuthPrimTC.enc) (aeadCpa1KeyKindProgH S b).finish := by
  qin_pqa _hw

theorem cpaH_red (hw : 64 ≤ w) :
    RedQueriesIn2 (TagSmall w pqAuthPrimTC.enc) (aeadCpa1KeyKindProgH S b) :=
  ⟨cpaH_init S b hw, cpaH_handlePre S b hw, cpaH_chDone S b hw,
    cpaH_resume S b hw, cpaH_handlePost S b hw, cpaH_finish S b hw⟩

end CpaAuth

end Computational.Proofs.WordRAM.Compile.PqQueriesIn2AuthH
