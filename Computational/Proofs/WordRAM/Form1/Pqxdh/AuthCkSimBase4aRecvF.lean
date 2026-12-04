/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 -- proof-setup: allow-public-import

/-!
# `recvNoOPK` (`opk = false`) `evalCompCk` `kernel_rfl` Certificates (`AuthCkSimBase4aRecvF`, `#17`)

Untrusted proof module (`std3` axioms only). Isolates `cert_recv_f_T` and `cert_recv_f_L` into
their own Lean process.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4aRecvF

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.SignalPqxdh.AtomicLift (mapComp tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (evalCompCk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (chkSendRecvPostL chkSendRecvPostT
  ckRecvPreLegC ckRecvQShp ckStShp)

theorem cert_recv_f_T (S : Setup) (F : AuthKindFuels) :
    chkSendRecvPostT F
      (evalCompCk 30000 true false (.cons ((ckStShp.1.1, ckRecvQShp), ckStShp.2) .nil)
        (mapComp tlAuthPrim (ckRecvPreLegC S F false))) = true := by kernel_rfl

theorem cert_recv_f_L (S : Setup) (F : AuthKindFuels) :
    chkSendRecvPostL F
      (evalCompCk 932068 false false (.cons ((ckStShp.1.1, ckRecvQShp), ckStShp.2) .nil)
        (mapComp tlAuthPrim (ckRecvPreLegC S F false))) = true := by kernel_rfl

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4aRecvF
