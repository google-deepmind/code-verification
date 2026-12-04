/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.SpqrEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagBase
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrDefs
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # Real SPQR V1 Certificate Slice 1 (Bob `init` + Call 2 `recv` + Call 3 `send`) -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrCert1

open scoped LibsignalBinary.Proofs.Common.RflKernel
open DY.Libsignal.Composed.Refinement (spqrKeyBytes)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (spqrInitFast spqrRecvFuelOk spqrRecvStateFast spqrSendFuelOk spqrSendFast
   spqrSendStateFast spqrSendKeyFast spqrSendMsgFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData (dagBytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagBase
  (realDagBytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrDefs
  (stB0SpqrBytes stB2SpqrBytes stB3SpqrBytes k1RawSpqrBytes)

theorem stB0SpqrBytes_eq :
    spqrInitFast (realDagBytes 87) [0x01#8] = stB0SpqrBytes :=
  beq_iff_eq.mp (by rfl_kernel)

theorem spqr_recv0_fuel :
    spqrRecvFuelOk 4 stB0SpqrBytes (realDagBytes 101) = true := by
  rfl_kernel

theorem spqr_recv0_state :
    spqrRecvStateFast 4 stB0SpqrBytes (realDagBytes 101) = stB2SpqrBytes :=
  beq_iff_eq.mp (by rfl_kernel)

theorem spqr_send1_fuel :
    spqrSendFuelOk 4 stB2SpqrBytes (realDagBytes 123) = true := by
  rfl_kernel

theorem spqr_send1_eval :
    spqrSendFast 4 stB2SpqrBytes (realDagBytes 123) =
      some (stB3SpqrBytes, k1RawSpqrBytes, dagBytes 127) :=
  beq_iff_eq.mp (by rfl_kernel)

theorem k1RawSpqrBytes_key :
    spqrKeyBytes k1RawSpqrBytes = dagBytes 126 :=
  beq_iff_eq.mp (by rfl_kernel)

theorem spqr_send1_state :
    spqrSendStateFast 4 stB2SpqrBytes (realDagBytes 123) = stB3SpqrBytes := by
  unfold spqrSendStateFast; rw [spqr_send1_eval]

theorem spqr_send1_key :
    spqrKeyBytes (spqrSendKeyFast 4 stB2SpqrBytes (realDagBytes 123)) = dagBytes 126 := by
  unfold spqrSendKeyFast; rw [spqr_send1_eval, k1RawSpqrBytes_key]

theorem spqr_send1_msg :
    spqrSendMsgFast 4 stB2SpqrBytes (realDagBytes 123) = dagBytes 127 := by
  unfold spqrSendMsgFast; rw [spqr_send1_eval]

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrCert1
