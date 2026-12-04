/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.PromotedPrekeyHeaders.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `PromotedPrekeyHeaders`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Files

export Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.FastInputs (
  pphFastKgInpA pphKgFilesA pphFastKgInpB pphKgFilesB pphFastInp0 pphFiles0
  pphFastInp1 pphFiles1 pphFastOut1 pphFastInp2 pphFiles2 pphFastOut2
  pphFastInp3 pphFiles3 pphFastOut3 pphFastInp4 pphFiles4 pphFastOut4
)

end Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Files
