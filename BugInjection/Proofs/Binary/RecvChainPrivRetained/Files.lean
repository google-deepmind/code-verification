/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.RecvChainPrivRetained.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `RecvChainPrivRetained`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Files

export Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.FastInputs (
  rcprFastKgInpA rcprKgFilesA rcprFastKgInpB rcprKgFilesB rcprFastInp0 rcprFiles0
  rcprFastInp1 rcprFiles1 rcprFastOut1 rcprFastInp2 rcprFiles2 rcprFastOut2
  rcprFastInp3 rcprFiles3 rcprFastOut3 rcprFastInp4 rcprFiles4 rcprFastOut4
  rcprFastInp5 rcprFiles5
)

end Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Files
