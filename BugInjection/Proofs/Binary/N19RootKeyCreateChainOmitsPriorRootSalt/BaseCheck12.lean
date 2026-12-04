/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutantImage
meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import BugInjection.Proofs.Binary.N19RootKeyCreateChainOmitsPriorRootSalt.BaseLines12

/-! Kernel check of depth-4 direct-ELF `baseLines` subtree `12` (`1/16` slice) for `Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt` (Rule 3). -/

@[expose] public section
set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.BaseCheck12

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoVerification.BugInjection (mutantCliElfAddrs mutantCliElfImage)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (extractElfBaseLinesElf treeSub4)
open Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.BaseLines12 (sub12)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem base_sub12 : treeSub4 12 (extractElfBaseLinesElf mutantCliElfAddrs mutantCliElfImage) = sub12 := by
  rfl_kernel

end Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.BaseCheck12
