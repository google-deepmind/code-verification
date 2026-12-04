/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.N05KemCiphertextPrefixSlice.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `N05KemCiphertextPrefixSlice`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.Files

export Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.FastInputs (
  n05FastKgInpA n05KgFilesA n05FastKgInpB n05KgFilesB n05FastInp0 n05Files0
  n05FastInp1 n05Files1 n05FastOut1 n05FastInp2 n05Files2 n05FastOut2
)

end Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.Files
