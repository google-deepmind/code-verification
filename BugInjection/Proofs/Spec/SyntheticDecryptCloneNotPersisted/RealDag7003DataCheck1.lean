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
# Kernel Certificate Shard 1 (`57..137`) for `RealDag7003Data`
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003DataCheck1

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003DataBase
  (realDagNodeOk)

private theorem sub0_ok : (List.range' 57 64).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub1_ok : (List.range' 121 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub2_ok : (List.range' 123 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub3_ok : (List.range' 125 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub4_ok : (List.range' 127 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub5_ok : (List.range' 129 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub6_ok : (List.range' 131 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub7_ok : (List.range' 133 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub8_ok : (List.range' 135 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub9_ok : (List.range' 137 1).all realDagNodeOk = true := by
  rfl_kernel

theorem check1_ok : (List.range' 57 81).all realDagNodeOk = true := by
  have hsplit : List.range' 57 81 = List.range' 57 64 ++ List.range' 121 2 ++ List.range' 123 2 ++ List.range' 125 2 ++ List.range' 127 2 ++ List.range' 129 2 ++ List.range' 131 2 ++ List.range' 133 2 ++ List.range' 135 2 ++ List.range' 137 1 := by decide
  rw [hsplit, List.all_append, List.all_append, List.all_append, List.all_append, List.all_append, List.all_append, List.all_append, List.all_append, List.all_append, sub0_ok, sub1_ok, sub2_ok, sub3_ok, sub4_ok, sub5_ok, sub6_ok, sub7_ok, sub8_ok, sub9_ok]
  rfl

end Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003DataCheck1
