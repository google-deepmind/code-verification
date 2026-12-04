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

/-! # Real SPQR V1 Certificate Slice 2 (Call 4 `recvKey` & Trial MAC Checks) -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrCert2

open scoped LibsignalBinary.Proofs.Common.RflKernel
open DY.Libsignal.Composed.Refinement (spqrKeyBytes)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (spqrRecvFuelOk spqrRecvKeyFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagBase
  (realDagBytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrDefs
  (stA0SpqrBytes stA1SpqrBytes stB2SpqrBytes stB3SpqrBytes
   aliceOwnSalt0Bytes aliceOwnSalt1Bytes bobOwnSalt2Bytes bobOwnSalt3Bytes
   aliceSaltCovered bobSaltNeMac)

theorem spqr_recv4_fuel :
    spqrRecvFuelOk 4 stA0SpqrBytes (realDagBytes 127) = true ∧
    spqrRecvFuelOk 4 stA1SpqrBytes (realDagBytes 127) = true ∧
    spqrRecvFuelOk 4 stB2SpqrBytes (realDagBytes 127) = true ∧
    spqrRecvFuelOk 4 stB3SpqrBytes (realDagBytes 127) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl_kernel

theorem spqr_recv4_keys :
    spqrKeyBytes (spqrRecvKeyFast 4 stA0SpqrBytes (realDagBytes 127)) = aliceOwnSalt0Bytes ∧
    spqrKeyBytes (spqrRecvKeyFast 4 stA1SpqrBytes (realDagBytes 127)) = aliceOwnSalt1Bytes ∧
    spqrKeyBytes (spqrRecvKeyFast 4 stB2SpqrBytes (realDagBytes 127)) = bobOwnSalt2Bytes ∧
    spqrKeyBytes (spqrRecvKeyFast 4 stB3SpqrBytes (realDagBytes 127)) = bobOwnSalt3Bytes := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact beq_iff_eq.mp (by rfl_kernel)

theorem call4_mac_certs :
    aliceSaltCovered aliceOwnSalt0Bytes = true ∧
    aliceSaltCovered aliceOwnSalt1Bytes = true ∧
    bobSaltNeMac bobOwnSalt2Bytes = true ∧
    bobSaltNeMac bobOwnSalt3Bytes = true ∧
    bobSaltNeMac (realDagBytes 8) = true ∧
    bobSaltNeMac (realDagBytes 100) = true ∧
    bobSaltNeMac (realDagBytes 126) = true ∧
    (realDagBytes 124 != realDagBytes 146) = true := by
  decide +kernel

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrCert2
