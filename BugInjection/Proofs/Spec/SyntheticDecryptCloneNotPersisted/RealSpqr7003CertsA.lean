/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.SpqrEval
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.TraceEvents7003
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Kernel SPQR Certificates Part A (`RealSpqr7003CertsA.lean`)

Isolates `spqrInitFast`, `spqrChainKeyFast`, `spqrSendFuelOk`, `spqrSendMsgFast`, and initial-state
`spqrRecvFast` kernel evaluations on `pqrBytes` and `coins1Bytes.take 64` so every module stays well
below `-M 4096`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealSpqr7003CertsA

open scoped LibsignalBinary.Proofs.Common.RflKernel
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (spqrKeyBytes)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (spqrInitFast spqrChainKeyFast spqrSendFuelOk spqrSendMsgFast spqrRecvFuelOk spqrRecvKeyFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
  (pqrBytes coins1Bytes salt1Bytes pqMsg1Bytes)

@[expose] def kRecvABytes : HwBytes :=
  [131#8, 153#8, 97#8, 146#8, 205#8, 126#8, 76#8, 136#8,
   170#8, 32#8, 250#8, 65#8, 87#8, 27#8, 158#8, 236#8,
   46#8, 6#8, 120#8, 232#8, 31#8, 174#8, 155#8, 158#8,
   51#8, 96#8, 92#8, 193#8, 43#8, 121#8, 41#8, 134#8]

theorem spqrSendFuelOk_pqr_a2b_2 :
    spqrSendFuelOk 2 (spqrInitFast pqrBytes [0#8]) (coins1Bytes.take 64) = true := by
  rfl_kernel

private theorem spqrChainKeyFast_pqr_a2b_1_beq :
    (spqrKeyBytes (spqrChainKeyFast pqrBytes [0#8] [1#8, 0#8, 0#8, 0#8]) == salt1Bytes) = true := by
  rfl_kernel

theorem spqrChainKeyFast_pqr_a2b_1 :
    spqrKeyBytes (spqrChainKeyFast pqrBytes [0#8] [1#8, 0#8, 0#8, 0#8]) = salt1Bytes :=
  beq_iff_eq.mp spqrChainKeyFast_pqr_a2b_1_beq

private theorem spqrSendMsgFast_pqr_a2b_2_beq :
    (spqrSendMsgFast 2 (spqrInitFast pqrBytes [0#8]) (coins1Bytes.take 64) == pqMsg1Bytes) = true := by
  rfl_kernel

theorem spqrSendMsgFast_pqr_a2b_2 :
    spqrSendMsgFast 2 (spqrInitFast pqrBytes [0#8]) (coins1Bytes.take 64) = pqMsg1Bytes :=
  beq_iff_eq.mp spqrSendMsgFast_pqr_a2b_2_beq

theorem spqrRecvFuelOk_stA0_0 :
    spqrRecvFuelOk 0 (spqrInitFast pqrBytes [0#8]) pqMsg1Bytes = true := by
  rfl_kernel

private theorem spqrRecvKeyFast_stA0_0_beq :
    (spqrRecvKeyFast 0 (spqrInitFast pqrBytes [0#8]) pqMsg1Bytes == kRecvABytes) = true := by
  rfl_kernel

theorem spqrRecvKeyFast_stA0_0 :
    spqrRecvKeyFast 0 (spqrInitFast pqrBytes [0#8]) pqMsg1Bytes = kRecvABytes :=
  beq_iff_eq.mp spqrRecvKeyFast_stA0_0_beq

end Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealSpqr7003CertsA
