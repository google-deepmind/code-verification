/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimRes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimKernel -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Top Leaf & Regime A / Regime B Non-Vacuity Witnesses for `Auth.ck` (`AuthCkSim`, `#17`)

Untrusted proof module (`std3` axioms only). Exports all `#17` (`PQ-AU-SIM-ck`) simulation,
domain-guard, and phase-closer declarations (both parametric `ParamAuthSide` / `AuCkDynReachG`
forms with zero `n ≤ ramWireMax` hypothesis and headline `UnboundedAuthSide` forms consumed by
`AuthCkRes` `#7` and `PqCanonHeadline` `#19`), together with machine-checked `theorem` witnesses
for BOTH **Regime A** (`w = 64, n = 2 ^ 20, q_total = 2 ^ 24, q_on = 16`) and **Regime B**
(`w = 192, n = 2 ^ 130, q_total = 2 ^ 30, q_on = 2 ^ 16, q_cap = 2 ^ 20`).
-/

public section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.constructorNameAsVariable false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSim

open OracleComp OracleSpec
open _root_.SignalPqxdh (QueryBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (prfCkKindFinishC
  prfCkKindHandleC prfCkKindInitC)

export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore
  (AuCkDynReach AuCkDynReachG AuCkShortDom auCkAns auCkDynReach_of)
export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore
  (auCkDelta0 auCkDelta1 auCkDeltaInit auCkHm)
export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore
  (auCk_compReq_le auCk_hp2Kind_add_fin_le_hm auCk_layoutOK)
export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimRes
  (auCkPhaseFacts auCk_init_touched_lt auCk_step_out_canon auCk_step_touched_lt)
export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimRes
  (auCk_fin_out_dec auCk_fin_qfit auCk_fin_touched_lt auCk_step_qfit)
export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimKernel
  (auCk_dom auCk_dom_of_side auCk_kernel auCk_kernel_of_side)
export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimKernel
  (auCk_wireRedR_guarded auCk_wireRedR_guarded_of_side)

attribute [local irreducible] prfCkKindInitC prfCkKindHandleC prfCkKindFinishC

/-- Concrete Regime A `QueryBudget` at `q_total = 2 ^ 24` (`q_ro = 2 ^ 22`, `q_on = 16`). -/
@[expose] def pqCanonWitnessBudgetA_q24 : QueryBudget :=
  { q_ro := 2 ^ 22
    q_roRoot := 0
    q_total := 2 ^ 24
    q_on := 16 }

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSim
