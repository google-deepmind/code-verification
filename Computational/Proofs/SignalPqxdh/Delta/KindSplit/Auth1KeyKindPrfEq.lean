/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5CkSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5ForgeryInt -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5MkSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5SlotPrf -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntBound
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendSim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotBound

public section

set_option autoImplicit false

/-!
# Shallow-to-DSL Bridges for the Audit M5 One-Key Auth `ck`, `mk`, and `int` Reductions

**Checked by Lean.** Exports semantic query-bound compliance (`*_bounded`) and shallow-to-DSL
advantage transfers (`*_le`) for `ckSend`, `ckRecv`, `mkSend`, `mkRecv`, and `int`.
-/

open SignalPqxdh (Setup QueryBudget BoundedAdv AuthAdversary Primitives
  PrfChainKey PrfMsgKeys PrfHmac)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindProgs
  (pqxdhAuth1KeyKindCostedSims)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntBound
  (prfHmacM5_1KeyKindDslAdv_bounded prfHmacM5_1KeyKindDslAdv_prfHmac_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendSim
  (prfCkSend1KeyKind_bounded prfCkSend1KeyKind_le prfMkSend1KeyKind_bounded prfMkSend1KeyKind_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotBound
  (prfCkRecv1KeyKindAdv_bounded prfCkRecv1KeyKind_le
   prfMkRecv1KeyKindAdv_bounded prfMkRecv1KeyKind_le)
open _root_.Proofs.SignalPqxdh.Security
  (prfCkSendReductionAuth1Key prfMkSendReductionAuth1Key
   prfCkRecvReductionAuth1Key prfMkRecvReductionAuth1Key
   prfHmacReductionAuthM5)

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfEq

theorem pqxdhAuth1KeyKind_ckSend_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ((pqxdhAuth1KeyKindCostedSims S).eval.ckSend b A).Bounded :=
  prfCkSend1KeyKind_bounded S b A

theorem pqxdhAuth1KeyKind_ckSend_le (Prim : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    PrfChainKey Prim (prfCkSendReductionAuth1Key S b A) ≤
      PrfChainKey Prim ((pqxdhAuth1KeyKindCostedSims S).eval.ckSend b A) :=
  prfCkSend1KeyKind_le S b Prim A

theorem pqxdhAuth1KeyKind_ckRecv_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ((pqxdhAuth1KeyKindCostedSims S).eval.ckRecv b A).Bounded :=
  prfCkRecv1KeyKindAdv_bounded S b A

theorem pqxdhAuth1KeyKind_ckRecv_le (Prim : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    PrfChainKey Prim (prfCkRecvReductionAuth1Key S b A) ≤
      PrfChainKey Prim ((pqxdhAuth1KeyKindCostedSims S).eval.ckRecv b A) :=
  prfCkRecv1KeyKind_le Prim S b A

theorem pqxdhAuth1KeyKind_mkSend_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ((pqxdhAuth1KeyKindCostedSims S).eval.mkSend b A).Bounded :=
  prfMkSend1KeyKind_bounded S b A

theorem pqxdhAuth1KeyKind_mkSend_le (Prim : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    PrfMsgKeys Prim (prfMkSendReductionAuth1Key S b A) ≤
      PrfMsgKeys Prim ((pqxdhAuth1KeyKindCostedSims S).eval.mkSend b A) :=
  prfMkSend1KeyKind_le S b Prim A

theorem pqxdhAuth1KeyKind_mkRecv_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ((pqxdhAuth1KeyKindCostedSims S).eval.mkRecv b A).Bounded :=
  prfMkRecv1KeyKindAdv_bounded S b A

theorem pqxdhAuth1KeyKind_mkRecv_le (Prim : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    PrfMsgKeys Prim (prfMkRecvReductionAuth1Key S b A) ≤
      PrfMsgKeys Prim ((pqxdhAuth1KeyKindCostedSims S).eval.mkRecv b A) :=
  prfMkRecv1KeyKind_le Prim S b A

theorem pqxdhAuth1KeyKind_int_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ((pqxdhAuth1KeyKindCostedSims S).eval.int b A).Bounded :=
  prfHmacM5_1KeyKindDslAdv_bounded S b A

theorem pqxdhAuth1KeyKind_int_le (Prim : Primitives) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    PrfHmac Prim (prfHmacReductionAuthM5 S b A) ≤
      PrfHmac Prim ((pqxdhAuth1KeyKindCostedSims S).eval.int b A) :=
  prfHmacM5_1KeyKindDslAdv_prfHmac_le S b Prim A

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfEq
