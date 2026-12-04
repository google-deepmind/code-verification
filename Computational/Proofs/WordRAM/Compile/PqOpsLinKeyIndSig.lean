/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (statement dependencies)
public import Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit

/-!
# `opBlobB 2` / `opLinB` op filters: `handle` and `finish` of `sigKeyInd1KeyKindAtomicProg`
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndSig

open Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit (compOpsB_dispatch opBlobB_opLinB)

open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (sig1KeyKindHandleC
  sigKeyInd1KeyKindAtomicProg)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (compOpsB exprOpsB)
open Computational.Proofs.WordRAM.Compile.PqSitesBudget (opLinB)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (opBlobB)
open Computational.Proofs.WordRAM.Compile.CompOpsBLemmas (compOpsB_mono)

theorem sig_handle_blob (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB (opBlobB 2) (sigKeyInd1KeyKindAtomicProg S b).handle = true := by
  show compOpsB (opBlobB 2) (sig1KeyKindHandleC S b) = true
  refine compOpsB_dispatch S rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

theorem sig_finish_blob (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB (opBlobB 2) (sigKeyInd1KeyKindAtomicProg S b).finish = true := by
  as_aux_lemma => kernel_rfl

theorem sig_handle_lin (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB opLinB (sigKeyInd1KeyKindAtomicProg S b).handle = true :=
  compOpsB_mono opBlobB_opLinB _ (sig_handle_blob S b)

theorem sig_finish_lin (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB opLinB (sigKeyInd1KeyKindAtomicProg S b).finish = true :=
  compOpsB_mono opBlobB_opLinB _ (sig_finish_blob S b)

end Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndSig
