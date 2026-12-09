/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Bound
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline  -- proof-setup: allow-public-import

/-!
# Per-Query-Kind Costed Reduction Family for One-Key PQXDH `Auth`

Packages the ten shadow-indexed per-query-kind `pqAtomicOps` reductions from `AuthGapDhK`,
`AuthGapDhKSend`, `AuthGapDhKRecv`, `AuthCoreKArms`, `AuthM5KSend`, `AuthM5KSlot`, `AuthM5KCpa`,
and `AuthM5KInt` into `pqxdhAuth1KeyKindCostedSims : Auth1KeyCostedReductionFamily S`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Security (Auth1KeyCostedReductionFamily)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms
  (shcrAuth1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1s2KindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKSend
  (a1g2SendKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv
  (a1g2RecvKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa
  (aeadCpaM5_1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt
  (prfHmacM5_1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend
  (prfCkSend1KeyKindProg prfMkSend1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot
  (prfCkRecv1KeyKindProg prfMkRecv1KeyKindProg)

/-- Shadow-indexed per-query-kind `Auth1KeyCostedReductionFamily` over `pqAtomicOps`. -/
@[expose] def pqxdhAuth1KeyKindCostedSims (S : Setup) : Auth1KeyCostedReductionFamily S where
  sig     b := a1s2KindProg S b
  shcr    b := shcrAuth1KeyKindProg S b
  gdhSend b := a1g2SendKindProg S b
  gdhRecv b := a1g2RecvKindProg S b
  ckSend  b := prfCkSend1KeyKindProg S b
  ckRecv  b := prfCkRecv1KeyKindProg S b
  mkSend  b := prfMkSend1KeyKindProg S b
  mkRecv  b := prfMkRecv1KeyKindProg S b
  cpa     b := aeadCpaM5_1KeyKindProg S b
  int     b := prfHmacM5_1KeyKindProg S b

theorem pqxdhAuth1KeyKindCostedSims_sig (S : Setup) (b : QueryBudget) :
    (pqxdhAuth1KeyKindCostedSims S).sig b = a1s2KindProg S b := rfl

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs
