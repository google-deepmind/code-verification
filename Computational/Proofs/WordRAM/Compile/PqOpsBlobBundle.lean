/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`compOpsB`, `opBlobB` and the kind program in the statement)
public import Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndSig

/-!
# Per-reduction `compOpsB (opBlobB 2)` bundle (`PqOpsBlobBundle`)

Untrusted, proofs-only. Assembles `sig_opsB1` from `PqOpsLinKeyIndInit` and `PqOpsLinKeyIndSig`.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqOpsBlobBundle

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (sigKeyInd1KeyKindAtomicProg)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (compOpsB)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (opBlobB)

/-- `sigKeyInd1KeyKindAtomicProg` uses only `opBlobB 2` operators in every phase. -/
theorem sig_opsB1 (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB (opBlobB 2) (sigKeyInd1KeyKindAtomicProg S b).init = true ∧
      compOpsB (opBlobB 2) (sigKeyInd1KeyKindAtomicProg S b).handle = true ∧
      compOpsB (opBlobB 2) (sigKeyInd1KeyKindAtomicProg S b).finish = true :=
  ⟨PqOpsLinKeyIndInit.sig_init_blob S b, PqOpsLinKeyIndSig.sig_handle_blob S b,
    PqOpsLinKeyIndSig.sig_finish_blob S b⟩

end Computational.Proofs.WordRAM.Compile.PqOpsBlobBundle
