/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4b0 -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4bT
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4bF

/-!
# `Auth.mk` Receive & RO 1-Variable `kernel_rfl` Arm Certificates (`AuthMkSimEval4b`, `#18`)

Untrusted proof module (`std3` axioms only). Re-exports `AuthMkSimEval4b0` (`mkRecvPreC`,
`cert_ro1`, `cert_ro2`) and combines `AuthMkSimEval4bT` + `AuthMkSimEval4bF` into `cert_recv`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4b

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (evalCompMk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (ckRecvQShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4a (RecvInTy chkSendRecvPostB
  chkSendRecvPostB_of_parts mkStShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4b0 (cert_ro1 cert_ro2 mkRecvPreC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4bT (cert_recv_t_L cert_recv_t_T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4bF (cert_recv_f_L cert_recv_f_T)

export Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4b0 (cert_ro1 cert_ro2 mkRecvPreC)

theorem cert_recv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    chkSendRecvPostB F
      (evalCompMk 30000 true false (.cons (t := embedTy RecvInTy) ((mkStShp.1.1, ckRecvQShp), mkStShp.2) .nil)
        (mapComp (Γ := [RecvInTy]) tlPrfMk (mkRecvPreC S F opk)))
      (evalCompMk 932068 false false (.cons (t := embedTy RecvInTy) ((mkStShp.1.1, ckRecvQShp), mkStShp.2) .nil)
        (mapComp (Γ := [RecvInTy]) tlPrfMk (mkRecvPreC S F opk))) = true := by
  cases opk
  · exact chkSendRecvPostB_of_parts F (cert_recv_f_T S F) (cert_recv_f_L S F)
  · exact chkSendRecvPostB_of_parts F (cert_recv_t_T S F) (cert_recv_t_L S F)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimEval4b
