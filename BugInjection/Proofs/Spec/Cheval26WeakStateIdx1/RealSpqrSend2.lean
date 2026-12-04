/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealSpqrCertsData

/-!
# Real SPQR V1 Call-2 (`send2_s1`) Certificate for `Cheval26WeakStateIdx1`
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrSend2

open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (spqrSendFast)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCertsData

theorem send2_s1_fast :
    spqrSendFast defaultKyberFuel st1Cert_s1 [] =
      some (st2Cert_s1, salt2RawCert_s1, pqMsg2Cert_s1) := by
  decide +kernel

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrSend2
