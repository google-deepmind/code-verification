/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 -- proof-setup: allow-public-import

/-!
# Send-Arm `evalCompCk` `kernel_rfl` Certificates (`AuthCkSimBase4aSend`, `#17`)

Untrusted proof module (`std3` axioms only). Isolates `cert_send` (`opk = true/false`, tight and
loose passes) into its own Lean process.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4aSend

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.SignalPqxdh.AtomicLift (mapComp tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase2 (evalCompCk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (chkSendRecvPostB chkSendRecvPostL
  chkSendRecvPostT ckSendPreLegC ckSendQShp ckStShp)

private theorem cert_send_t_T (S : Setup) (F : AuthKindFuels) :
    chkSendRecvPostT F
      (evalCompCk 30000 true false (.cons ((ckStShp.1.1, ckSendQShp), ckStShp.2) .nil)
        (mapComp tlAuthPrim (ckSendPreLegC S F true))) = true := by kernel_rfl

private theorem cert_send_t_L (S : Setup) (F : AuthKindFuels) :
    chkSendRecvPostL F
      (evalCompCk 932068 false false (.cons ((ckStShp.1.1, ckSendQShp), ckStShp.2) .nil)
        (mapComp tlAuthPrim (ckSendPreLegC S F true))) = true := by kernel_rfl

private theorem cert_send_f_T (S : Setup) (F : AuthKindFuels) :
    chkSendRecvPostT F
      (evalCompCk 30000 true false (.cons ((ckStShp.1.1, ckSendQShp), ckStShp.2) .nil)
        (mapComp tlAuthPrim (ckSendPreLegC S F false))) = true := by kernel_rfl

private theorem cert_send_f_L (S : Setup) (F : AuthKindFuels) :
    chkSendRecvPostL F
      (evalCompCk 932068 false false (.cons ((ckStShp.1.1, ckSendQShp), ckStShp.2) .nil)
        (mapComp tlAuthPrim (ckSendPreLegC S F false))) = true := by kernel_rfl

theorem cert_send (S : Setup) (F : AuthKindFuels) : ∀ (opk : Bool),
    chkSendRecvPostB F
      (evalCompCk 30000 true false (.cons ((ckStShp.1.1, ckSendQShp), ckStShp.2) .nil)
        (mapComp tlAuthPrim (ckSendPreLegC S F opk)))
      (evalCompCk 932068 false false (.cons ((ckStShp.1.1, ckSendQShp), ckStShp.2) .nil)
        (mapComp tlAuthPrim (ckSendPreLegC S F opk))) = true
  | true => Bool.and_eq_true_iff.2 ⟨cert_send_t_T S F, cert_send_t_L S F⟩
  | false => Bool.and_eq_true_iff.2 ⟨cert_send_f_T S F, cert_send_f_L S F⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4aSend
