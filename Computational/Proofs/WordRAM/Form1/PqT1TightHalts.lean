/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets  -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Security.BoundsNative  -- proof-setup: allow-public-import
public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM  -- proof-setup: allow-public-import

/-!
# `stepCostBudget` / `stepCostBudgetRAM` agreement (`PqT1TightHalts`)

Untrusted, proofs only. Provides `stepCostBudget_eq_RAM`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqT1TightHalts

/-- The DSL `stepCostBudget` and its trusted RAM literal copy `stepCostBudgetRAM` agree. -/
theorem stepCostBudget_eq_RAM (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    SignalPqxdh.Security.stepCostBudget S b = SignalPqxdh.Security.stepCostBudgetRAM S b := by
  unfold SignalPqxdh.Security.stepCostBudget SignalPqxdh.Security.stepCostBudgetRAM
    SignalPqxdh.Security.stepCostLead SignalPqxdh.Security.stepCostLeadExtra
  rfl

end Computational.Proofs.WordRAM.Form1.PqT1TightHalts
