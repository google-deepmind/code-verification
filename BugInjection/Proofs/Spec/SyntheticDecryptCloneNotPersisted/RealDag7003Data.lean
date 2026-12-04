/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealDag7003DataBase
import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealDag7003DataCheck0
import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealDag7003DataCheck1
import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealDag7003DataCheck2
import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealDag7003DataCheck3
import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealDag7003DataPairwise

/-!
# Concrete 187-Node Real-Primitive Byte Table and Kernel Certificates (`RealDag7003Data.lean`)

Aggregates `RealDag7003DataBase`, the four range-sharded node certificates
`RealDag7003DataCheck{0,1,2,3}`, and `RealDag7003DataPairwise` into `realDagAllNodesOk` and
`realDagPairwiseNoCollide` so every compilation unit stays well below `-M 4096`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003Data

open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Defs (dagPairwiseOkExcept)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data (opOf)

export Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003DataBase
  (realDagDepth realDagSize realBytesTree realBytesOf)
export Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003DataBase
  (x25519PubBytesFast7003 x25519DhBytesFast7003 x25519PubBytesFast7003_eq x25519DhBytesFast7003_eq)
export Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003DataBase
  (realDagOpBytesOk realDagNodeOk realCheckAllDagNodes)

private theorem range_187_split :
    List.range realDagSize =
      List.range' 0 57 ++ List.range' 57 81 ++ List.range' 138 25 ++ List.range' 163 24 := by
  decide

theorem realDagAllNodesOk : realCheckAllDagNodes = true := by
  unfold realCheckAllDagNodes
  rw [range_187_split, List.all_append, List.all_append, List.all_append,
      RealDag7003DataCheck0.check0_ok, RealDag7003DataCheck1.check1_ok,
      RealDag7003DataCheck2.check2_ok, RealDag7003DataCheck3.check3_ok]
  rfl

theorem realDagPairwiseNoCollide :
    dagPairwiseOkExcept realDagSize opOf realBytesOf 999 = true :=
  RealDag7003DataPairwise.realDagPairwiseNoCollide

end Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003Data
