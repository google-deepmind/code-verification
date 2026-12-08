/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.StepSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5G4ToG5 -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaBound
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindEqBase

public section

set_option autoImplicit false

/-!
# Shallow-to-DSL Bridge for the Audit M5 One-Key `Auth` `cpa` Reduction

**Checked by Lean.** Exports `boundedAdv_isQueryBoundP_auth` and the shallow-to-DSL advantage bound
`pqxdhAuth1KeyKind_cpa_le` for the M5 RO-persisting `aeadCpaM5_1KeyKindProg`.
-/

open OracleComp OracleSpec
open SignalPqxdh (Setup QueryBudget BoundedAdv AuthAdversary Primitives
  AuthQuery authSpec AeadIndCpa)
open Computational.Proofs.ReductionDsl.StepSim (isGamePred instDecidablePredIsGamePred)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (authSimPred authSimBounds instDecidablePredAuthSimPred)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs
  (pqxdhAuth1KeyKindCostedSims)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaBound
  (aeadCpaM5_1KeyKind_le)
open _root_.Proofs.SignalPqxdh.Security
  (aeadCpaReductionAuthM5_1Key)

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindCpaEq

/-- Transfers `BoundedAdv` query bounds on `A` to the 4-slot `authSimPred` budget family. -/
theorem boundedAdv_isQueryBoundP_auth (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ∀ (_ : Unit) (j : Fin 4),
      A.1.run.IsQueryBoundP
        (isGamePred (G := authSpec S) (authSimPred S j))
        (authSimBounds b j) :=
  Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindEqBase.boundedAdv_isQueryBoundP_auth S b A

/-- Shallow-to-DSL `AeadIndCpa` advantage bound for `(pqxdhAuth1KeyKindCostedSims S).eval.cpa`. -/
theorem pqxdhAuth1KeyKind_cpa_le
    (Prim : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    AeadIndCpa Prim (aeadCpaReductionAuthM5_1Key S b A) ≤
      AeadIndCpa Prim ((pqxdhAuth1KeyKindCostedSims S).eval.cpa b A) :=
  aeadCpaM5_1KeyKind_le Prim S b A

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindCpaEq
