/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.WeakState.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `WeakState`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.WeakState.Files

export Symbolic.BugInjection.Disproofs.Impl.WeakState.FastInputs (
  wsFastKgInpA wsKgFilesA wsFastKgInpB wsKgFilesB wsFastInp0 wsFiles0
  wsFastInp1 wsFiles1 wsFastOut1 wsFastInp2 wsFiles2 wsFastOut2
  wsFastInp3 wsFiles3 wsFastOut3 wsFastInp4 wsFiles4 wsFastInp5
  wsFiles5 wsFastOut5 wsFastInp6 wsFiles6 wsFastOut6
)

end Symbolic.BugInjection.Disproofs.Impl.WeakState.Files
