/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSRDefs -- proof-setup: allow-public-import

/-!
# `recvNoOPK` (`opk = false`) `evalCompDXG` Certificate (`AuthCkSimStepDynXRecvF`, `#17`)

Untrusted proof module (`std3` axioms only). Isolates `ckRecvArmQ_cert_false` into its own Lean
process to halve peak WHNF arena RSS and compile latency.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXRecvF

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authRecvQAtomicTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompWidenX (canonAuthPrimC_eq_X)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (evalCompDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore (auCkOpH auCkRawCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSRDefs (ckArmEnvShpQ ckRecvArmQ
  ckRecvPolyB ckRecvTags)

theorem ckRecvArmQ_cert_false (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auCkOpH auCkRawCH (ckRecvTags false) (ckArmEnvShpQ authRecvQAtomicTy)
      (canonAuthPrimC tightWidths (ckRecvArmQ S F false))).map (·.1) = some (ckRecvPolyB false) := by
  rw [canonAuthPrimC_eq_X]
  as_aux_lemma => kernel_rfl

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXRecvF
