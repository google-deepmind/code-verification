/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.LegFixOkBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.LegFixOkKeyInd -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.LegFixOkAuth -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.LegFixOkPrfCk -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.LegFixOkPrfMk -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.LegFixOkAead -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.LegFixOkHmac -- proof-setup: allow-public-import

/-!
# Fixed-width operator side conditions for the legacy headline reductions

**Checked by Lean.** `R.allOpsE legFixOkE = true` for the ten legacy `pqxdhOps` reduction
programs lifted in `Headline` (consumed through `PqFixLift.lift*_allOpsE`). Each program field is
its own theorem so that each check has its own elaboration budget. Fields whose AST contains
`if S.N_* = 0` are split first; the large `handle` fields of `prfCk`/`prfMsgKeys` are closed by
`kernel_rfl` (checked by the kernel when the declaration is added).
-/

/-! The checks live in `LegFixOk{Base,KeyInd,Auth,PrfCk,PrfMk,Aead,Hmac}` (same namespace and names);
this module re-exports them. -/
