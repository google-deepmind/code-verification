/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagBase
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # `RealDag` Node Certificate Slice 1 (`[100, 198)`) -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagCert1

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
  (dagSize dagOp)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagBase
  (realDagBytes dagNodeOkReal)

private theorem ok_100_125 :
    (List.range 25).all (fun k => dagNodeOkReal dagOp realDagBytes (100 + k)) = true := by
  rfl_kernel

private theorem ok_125_150 :
    (List.range 25).all (fun k => dagNodeOkReal dagOp realDagBytes (125 + k)) = true := by
  rfl_kernel

private theorem ok_150_175 :
    (List.range 25).all (fun k => dagNodeOkReal dagOp realDagBytes (150 + k)) = true := by
  rfl_kernel

private theorem ok_175_198 :
    (List.range (dagSize - 175)).all (fun k => dagNodeOkReal dagOp realDagBytes (175 + k)) = true := by
  rfl_kernel

theorem realDag_nodes_ok_hi :
    (List.range (dagSize - 100)).all (fun k => dagNodeOkReal dagOp realDagBytes (100 + k)) = true := by
  rw [List.all_eq_true]
  intro k hk
  have hlt : k < dagSize - 100 := List.mem_range.mp hk
  by_cases h1 : k < 25
  · exact List.all_eq_true.mp ok_100_125 k (List.mem_range.mpr h1)
  · by_cases h2 : k < 50
    · have h := List.all_eq_true.mp ok_125_150 (k - 25) (List.mem_range.mpr (by omega))
      rwa [show 125 + (k - 25) = 100 + k by omega] at h
    · by_cases h3 : k < 75
      · have h := List.all_eq_true.mp ok_150_175 (k - 50) (List.mem_range.mpr (by omega))
        rwa [show 150 + (k - 50) = 100 + k by omega] at h
      · have h := List.all_eq_true.mp ok_175_198 (k - 75) (List.mem_range.mpr (by omega))
        rwa [show 175 + (k - 75) = 100 + k by omega] at h

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagCert1
