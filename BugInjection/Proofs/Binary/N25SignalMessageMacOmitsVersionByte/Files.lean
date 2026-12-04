/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.N25SignalMessageMacOmitsVersionByte.FastInputs

/-! Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for `N25SignalMessageMacOmitsVersionByte`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N25SignalMessageMacOmitsVersionByte.Files

export Symbolic.BugInjection.Disproofs.Impl.N25SignalMessageMacOmitsVersionByte.FastInputs (
  n25FastKgInpA n25KgFilesA n25FastKgInpB n25KgFilesB n25FastInp0 n25Files0
  n25FastInp1 n25Files1 n25FastOut1
)

end Symbolic.BugInjection.Disproofs.Impl.N25SignalMessageMacOmitsVersionByte.Files
