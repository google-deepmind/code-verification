/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Binary.CkptMacro

/-! Pre-elaborated hooked stub tree (`baseHooks`) for `Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt` (Rule 2: image-free). -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.BaseData

open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (BinTree)
open scoped Symbolic.BugInjection.Disproofs.Impl.CkptMacro

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 2000000 in
def baseHooks : BinTree String :=
  ckpt_hooks [
    "E"
  ]

end Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.BaseData
