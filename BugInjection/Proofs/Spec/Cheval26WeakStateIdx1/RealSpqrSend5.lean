/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealSpqrCertsData

/-!
# Real SPQR V1 Call-5 (`send5_s2`) Certificate for `Cheval26WeakStateIdx1`
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrSend5

open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCertsData

theorem send5_s2_hybrid :
    spqrSendHybridFast st0Cert_s2 rng79Cert =
      some (st1Cert_s2, key5Cert_s2, pqMsg1Cert_s2) := by
  decide +kernel

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrSend5
