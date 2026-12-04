/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.N33PrekeyOmittedOtpkRemoval.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `N33PrekeyOmittedOtpkRemoval`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.Files

export Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.FastInputs (
  n33FastKgInpA n33KgFilesA n33FastKgInpB n33KgFilesB n33FastInp0 n33Files0
  n33FastInp1 n33Files1 n33FastOut1 n33FastInp2 n33Files2 n33FastOut2
  n33FastInp3 n33Files3 n33FastInp4 n33Files4 n33FastOut4 n33FastInp5
  n33Files5 n33FastOut5
)

end Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.Files
