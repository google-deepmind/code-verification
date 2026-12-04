/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealDag7003DataBase
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Kernel Pairwise Non-Collision Certificate for `RealDag7003Data`
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003DataPairwise

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Defs (dagPairwiseOkExcept)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data (opOf)
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003DataBase
  (realDagSize realBytesOf)

theorem realDagPairwiseNoCollide :
    dagPairwiseOkExcept realDagSize opOf realBytesOf 999 = true := by
  rfl_kernel

end Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003DataPairwise
