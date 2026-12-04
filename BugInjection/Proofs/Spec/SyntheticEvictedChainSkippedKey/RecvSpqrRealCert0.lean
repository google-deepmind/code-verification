/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealLits -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# SPQR V1 Clean-Step Kernel Certificates (`RecvSpqrRealCert0`)
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert0

open scoped LibsignalBinary.Proofs.Common.RflKernel
open DY.Libsignal.Composed.Refinement (spqrKeyBytes)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (spqrChainKeyFast spqrInitFast)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagFastSha (bytesEq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData (dagBytesReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealLits
  (authKeyReal checkRecvStepHybrid checkSend0Hybrid checkSendStepHybrid litInitB2A
   litSt0 litSt1 litSt2 litSt3 litSt4 litSt5 litSt6 litSt7 litSt8 litSt9 litSt10 litSt11 litSt12 litSt13 litSt14 litSt15 litSt16 litSt17 litSt18 litSt19 litSt20 litSt21 litSt22 litSt23)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

theorem initA2B_ok : bytesEq (spqrInitFast authKeyReal [0x00#8]) litSt0 = true := by rfl_kernel
theorem initB2A_ok : bytesEq (spqrInitFast authKeyReal [0x01#8]) litInitB2A = true := by rfl_kernel
theorem send0_step_ok : checkSend0Hybrid = true := by rfl_kernel
theorem send1_step_ok : checkSendStepHybrid litSt1 litSt2 1 = true := by rfl_kernel
theorem bob3_recv_ok : checkRecvStepHybrid litInitB2A litSt3 1 = true := by rfl_kernel
theorem bob3_ck2_ok :
    bytesEq
      (spqrKeyBytes (spqrChainKeyFast authKeyReal [0x00#8] [0x02#8, 0x00#8, 0x00#8, 0x00#8]))
      (dagBytesReal 120) = true := by rfl_kernel
theorem hr_send_0_ok : checkSendStepHybrid litSt3 litSt4 2 = true := by rfl_kernel
theorem hr_recv_0_ok : checkRecvStepHybrid litSt2 litSt5 2 = true := by rfl_kernel
theorem hr_send_1_ok : checkSendStepHybrid litSt5 litSt6 3 = true := by rfl_kernel
theorem hr_recv_1_ok : checkRecvStepHybrid litSt4 litSt7 3 = true := by rfl_kernel
theorem hr_send_2_ok : checkSendStepHybrid litSt7 litSt8 4 = true := by rfl_kernel
theorem hr_recv_2_ok : checkRecvStepHybrid litSt6 litSt9 4 = true := by rfl_kernel
theorem hr_send_3_ok : checkSendStepHybrid litSt9 litSt10 5 = true := by rfl_kernel
theorem hr_recv_3_ok : checkRecvStepHybrid litSt8 litSt11 5 = true := by rfl_kernel
theorem hr_send_4_ok : checkSendStepHybrid litSt11 litSt12 6 = true := by rfl_kernel
theorem hr_recv_4_ok : checkRecvStepHybrid litSt10 litSt13 6 = true := by rfl_kernel
theorem hr_send_5_ok : checkSendStepHybrid litSt13 litSt14 7 = true := by rfl_kernel
theorem hr_recv_5_ok : checkRecvStepHybrid litSt12 litSt15 7 = true := by rfl_kernel
theorem hr_send_6_ok : checkSendStepHybrid litSt15 litSt16 8 = true := by rfl_kernel
theorem hr_recv_6_ok : checkRecvStepHybrid litSt14 litSt17 8 = true := by rfl_kernel
theorem hr_send_7_ok : checkSendStepHybrid litSt17 litSt18 9 = true := by rfl_kernel
theorem hr_recv_7_ok : checkRecvStepHybrid litSt16 litSt19 9 = true := by rfl_kernel
theorem hr_send_8_ok : checkSendStepHybrid litSt19 litSt20 10 = true := by rfl_kernel
theorem hr_recv_8_ok : checkRecvStepHybrid litSt18 litSt21 10 = true := by rfl_kernel
theorem hr_send_9_ok : checkSendStepHybrid litSt21 litSt22 11 = true := by rfl_kernel
theorem hr_recv_9_ok : checkRecvStepHybrid litSt20 litSt23 11 = true := by rfl_kernel

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert0
