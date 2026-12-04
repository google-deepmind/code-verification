/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `N20SkippedMessageKeyFindWithoutRemove`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Files

export Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.FastInputs (
  n20FastKgInpA n20KgFilesA n20FastKgInpB n20KgFilesB n20FastInp0 n20Files0
  n20FastInp1 n20Files1 n20FastOut1 n20FastInp2 n20Files2 n20FastOut2
  n20FastInp3 n20Files3 n20FastOut3 n20FastInp4 n20Files4 n20FastOut4
  n20FastInp5 n20Files5
)

end Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Files
