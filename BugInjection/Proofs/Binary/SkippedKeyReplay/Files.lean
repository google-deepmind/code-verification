/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.SkippedKeyReplay.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `SkippedKeyReplay`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Files

export Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.FastInputs (
  skrFastKgInpA skrKgFilesA skrFastKgInpB skrKgFilesB skrFastInp0 skrFiles0
  skrFastInp1 skrFiles1 skrFastOut1 skrFastInp2 skrFiles2 skrFastOut2
  skrFastInp3 skrFiles3 skrFastOut3 skrFastInp4 skrFiles4 skrFastOut4
  skrFastInp5 skrFiles5 skrFastOut5
)

end Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Files
