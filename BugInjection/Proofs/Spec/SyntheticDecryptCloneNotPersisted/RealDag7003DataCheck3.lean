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
# Kernel Certificate Shard 3 (`163..186`) for `RealDag7003Data`
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003DataCheck3

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003DataBase
  (realDagNodeOk)

private theorem sub0_ok : (List.range' 163 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub1_ok : (List.range' 165 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub2_ok : (List.range' 167 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub3_ok : (List.range' 169 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub4_ok : (List.range' 171 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub5_ok : (List.range' 173 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub6_ok : (List.range' 175 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub7_ok : (List.range' 177 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub8_ok : (List.range' 179 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub9_ok : (List.range' 181 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub10_ok : (List.range' 183 2).all realDagNodeOk = true := by
  rfl_kernel

private theorem sub11_ok : (List.range' 185 2).all realDagNodeOk = true := by
  rfl_kernel

theorem check3_ok : (List.range' 163 24).all realDagNodeOk = true := by
  have hsplit : List.range' 163 24 = List.range' 163 2 ++ List.range' 165 2 ++ List.range' 167 2 ++ List.range' 169 2 ++ List.range' 171 2 ++ List.range' 173 2 ++ List.range' 175 2 ++ List.range' 177 2 ++ List.range' 179 2 ++ List.range' 181 2 ++ List.range' 183 2 ++ List.range' 185 2 := by decide
  rw [hsplit, List.all_append, List.all_append, List.all_append, List.all_append, List.all_append, List.all_append, List.all_append, List.all_append, List.all_append, List.all_append, List.all_append, sub0_ok, sub1_ok, sub2_ok, sub3_ok, sub4_ok, sub5_ok, sub6_ok, sub7_ok, sub8_ok, sub9_ok, sub10_ok, sub11_ok]
  rfl

end Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003DataCheck3
