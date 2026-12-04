/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (statement dependencies)
public import Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth
-- proof-setup: allow-public-import (statement dependencies)
public import Computational.Proofs.WordRAM.Compile.PqOpsBlobA1s2
-- proof-setup: allow-public-import (statement dependencies)
public import Computational.Proofs.WordRAM.Compile.PqOpsBlobA1g2
-- proof-setup: allow-public-import (statement dependencies)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# `opBlobB 2` / `opLinB` op filters for the hoisted `a1s2KindProgH` / `a1g2KindProgH`

Untrusted, proof-side only. `init` / `finish` are shared with the unhoisted programs
(`PqOpsBlobA1s2` / `PqOpsBlobA1g2`); the handlers are split per `dispatchAuthQ` arm.
-/

public section

namespace Computational.Proofs.WordRAM.Form1.PqOpsLinAuthA1H

open Computational.Proofs.WordRAM.Compile.SitesBudgetV (compOpsB)
open Computational.Proofs.WordRAM.Compile.PqSitesBudget (opLinB)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (opBlobB)
open Computational.Proofs.WordRAM.Compile.CompOpsBLemmas (compOpsB_mono)
open Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit (opBlobB_opLinB)
open Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth (compOpsB_dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1s2KindProgH a1g2KindProgH a1s2KindHandleH a1g2KindHandleH)

theorem a1s2H_blob_handle (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB (opBlobB 2) (a1s2KindProgH S b).handle = true := by
  show compOpsB (opBlobB 2) (a1s2KindHandleH S b) = true
  refine compOpsB_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

theorem a1g2H_blob_handle (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB (opBlobB 2) (a1g2KindProgH S b).handle = true := by
  show compOpsB (opBlobB 2) (a1g2KindHandleH S b) = true
  refine compOpsB_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

theorem a1s2H_init_lin (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB opLinB (a1s2KindProgH S b).init = true :=
  compOpsB_mono opBlobB_opLinB _ (Computational.Proofs.WordRAM.Compile.PqOpsBlobA1s2.a1s2_blob_init S b)

theorem a1s2H_handle_lin (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB opLinB (a1s2KindProgH S b).handle = true :=
  compOpsB_mono opBlobB_opLinB _ (a1s2H_blob_handle S b)

theorem a1s2H_finish_lin (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB opLinB (a1s2KindProgH S b).finish = true :=
  compOpsB_mono opBlobB_opLinB _
    (Computational.Proofs.WordRAM.Compile.PqOpsBlobA1s2.a1s2_blob_finish S b)

theorem a1g2H_init_lin (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB opLinB (a1g2KindProgH S b).init = true :=
  compOpsB_mono opBlobB_opLinB _ (Computational.Proofs.WordRAM.Compile.PqOpsBlobA1g2.a1g2_blob_init S b)

theorem a1g2H_handle_lin (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB opLinB (a1g2KindProgH S b).handle = true :=
  compOpsB_mono opBlobB_opLinB _ (a1g2H_blob_handle S b)

theorem a1g2H_finish_lin (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB opLinB (a1g2KindProgH S b).finish = true :=
  compOpsB_mono opBlobB_opLinB _
    (Computational.Proofs.WordRAM.Compile.PqOpsBlobA1g2.a1g2_blob_finish S b)

end Computational.Proofs.WordRAM.Form1.PqOpsLinAuthA1H
