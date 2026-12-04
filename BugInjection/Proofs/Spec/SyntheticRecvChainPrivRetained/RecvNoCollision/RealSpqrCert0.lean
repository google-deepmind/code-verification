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

/-! # Real SPQR V1 Certificate Slice 0 (Alice `init` + Call 1 `send`) -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrCert0

open scoped LibsignalBinary.Proofs.Common.RflKernel
open DY.Libsignal.Composed.Refinement (spqrKeyBytes)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (spqrInitFast spqrChainKeyFast spqrSendFuelOk spqrSendStateFast spqrSendMsgFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData (dagBytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagBase
  (realDagBytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrDefs
  (stA0SpqrBytes stA1SpqrBytes)

theorem stA0SpqrBytes_eq :
    spqrInitFast (realDagBytes 87) [0x00#8] = stA0SpqrBytes :=
  beq_iff_eq.mp (by rfl_kernel)

theorem spqr_ck0_eval :
    spqrKeyBytes (spqrChainKeyFast (realDagBytes 87) [0x00#8] [0x01#8, 0x00#8, 0x00#8, 0x00#8]) =
      dagBytes 100 :=
  beq_iff_eq.mp (by rfl_kernel)

theorem spqr_send0_fuel :
    spqrSendFuelOk 4 stA0SpqrBytes (realDagBytes 97) = true := by
  rfl_kernel

theorem spqr_send0_state :
    spqrSendStateFast 4 stA0SpqrBytes (realDagBytes 97) = stA1SpqrBytes :=
  rfl

theorem spqr_send0_msg :
    spqrSendMsgFast 4 stA0SpqrBytes (realDagBytes 97) = dagBytes 101 :=
  beq_iff_eq.mp (by rfl_kernel)

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrCert0
