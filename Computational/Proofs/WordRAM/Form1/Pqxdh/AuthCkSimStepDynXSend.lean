/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSRDefs -- proof-setup: allow-public-import

/-!
# Send-Arm `evalCompDXG` Certificate (`AuthCkSimStepDynXSend`, `#17`)

Untrusted proof module (`std3` axioms only). Proves `ckSendArmQ_cert` and `ckSendArm_cert`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSend

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authSendQAtomicTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompWidenX (canonAuthPrimC_eq_X)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (evalCompDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore (auCkOpH auCkRawCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms (ckSendArmC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSRDefs (ckArmEnvShpQ ckArmEnvShpS
  ckSendArmQ ckSendPoly ckSendTags)

theorem ckSendArmQ_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (evalCompDXG auCkOpH auCkRawCH ckSendTags (ckArmEnvShpQ authSendQAtomicTy)
      (canonAuthPrimC tightWidths (ckSendArmQ S F opk))).map (·.1) = some ckSendPoly := by
  rw [canonAuthPrimC_eq_X]
  cases opk <;> as_aux_lemma => kernel_rfl

theorem ckSendArm_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (evalCompDXG auCkOpH auCkRawCH ckSendTags (ckArmEnvShpS S authSendQAtomicTy)
      (canonAuthPrimC tightWidths (ckSendArmC S F opk))).map (·.1) = some ckSendPoly :=
  ckSendArmQ_cert S F opk

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSend
