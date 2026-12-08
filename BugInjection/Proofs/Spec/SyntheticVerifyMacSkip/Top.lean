/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.RealDisproof

/-!
# Spec-Half Disproof for `VerifyMacSkipCli`

Exports `spec_half_real`, `coinsFresh_verifyMacSkipCli_real`,
`cliSetupMatchesRealPinned_satisfiable`, and `not_signalSessionSecureReal_of_implHalf` for
`VerifyMacSkipCli`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.Top

export Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof
  (spec_half_real coinsFresh_verifyMacSkipCli_real cliSetupMatchesRealPinned_satisfiable
   not_signalSessionSecureReal_of_implHalf)

end Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.Top
