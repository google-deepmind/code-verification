/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # Real-Primitive Per-Node DAG Certificate Shard 1 (`420 ≤ id < 840`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert1

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagOpReal dagBytesReal certRangeOkReal certRangeOkReal_trans dagNodeOkReal_of_certRangeOkReal)

public section

set_option autoImplicit false

private theorem s0 : certRangeOkReal 420 430 = true := by rfl_kernel
private theorem s1 : certRangeOkReal 430 440 = true := by rfl_kernel
private theorem s2 : certRangeOkReal 440 450 = true := by rfl_kernel
private theorem s3 : certRangeOkReal 450 460 = true := by rfl_kernel
private theorem s4 : certRangeOkReal 460 470 = true := by rfl_kernel
private theorem s5 : certRangeOkReal 470 480 = true := by rfl_kernel
private theorem s6 : certRangeOkReal 480 490 = true := by rfl_kernel
private theorem s7 : certRangeOkReal 490 500 = true := by rfl_kernel
private theorem s8 : certRangeOkReal 500 510 = true := by rfl_kernel
private theorem s9 : certRangeOkReal 510 520 = true := by rfl_kernel
private theorem s10 : certRangeOkReal 520 530 = true := by rfl_kernel
private theorem s11 : certRangeOkReal 530 540 = true := by rfl_kernel
private theorem s12 : certRangeOkReal 540 550 = true := by rfl_kernel
private theorem s13 : certRangeOkReal 550 560 = true := by rfl_kernel
private theorem s14 : certRangeOkReal 560 570 = true := by rfl_kernel
private theorem s15 : certRangeOkReal 570 580 = true := by rfl_kernel
private theorem s16 : certRangeOkReal 580 590 = true := by rfl_kernel
private theorem s17 : certRangeOkReal 590 600 = true := by rfl_kernel
private theorem s18 : certRangeOkReal 600 610 = true := by rfl_kernel
private theorem s19 : certRangeOkReal 610 620 = true := by rfl_kernel
private theorem s20 : certRangeOkReal 620 630 = true := by rfl_kernel
private theorem s21 : certRangeOkReal 630 640 = true := by rfl_kernel
private theorem s22 : certRangeOkReal 640 650 = true := by rfl_kernel
private theorem s23 : certRangeOkReal 650 660 = true := by rfl_kernel
private theorem s24 : certRangeOkReal 660 670 = true := by rfl_kernel
private theorem s25 : certRangeOkReal 670 680 = true := by rfl_kernel
private theorem s26 : certRangeOkReal 680 690 = true := by rfl_kernel
private theorem s27 : certRangeOkReal 690 700 = true := by rfl_kernel
private theorem s28 : certRangeOkReal 700 710 = true := by rfl_kernel
private theorem s29 : certRangeOkReal 710 720 = true := by rfl_kernel
private theorem s30 : certRangeOkReal 720 730 = true := by rfl_kernel
private theorem s31 : certRangeOkReal 730 740 = true := by rfl_kernel
private theorem s32 : certRangeOkReal 740 750 = true := by rfl_kernel
private theorem s33 : certRangeOkReal 750 760 = true := by rfl_kernel
private theorem s34 : certRangeOkReal 760 770 = true := by rfl_kernel
private theorem s35 : certRangeOkReal 770 780 = true := by rfl_kernel
private theorem s36 : certRangeOkReal 780 790 = true := by rfl_kernel
private theorem s37 : certRangeOkReal 790 800 = true := by rfl_kernel
private theorem s38 : certRangeOkReal 800 810 = true := by rfl_kernel
private theorem s39 : certRangeOkReal 810 820 = true := by rfl_kernel
private theorem s40 : certRangeOkReal 820 830 = true := by rfl_kernel
private theorem s41 : certRangeOkReal 830 840 = true := by rfl_kernel

private theorem shard_1 : certRangeOkReal 420 840 = true :=
  (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s0 s1) (certRangeOkReal_trans s2 (certRangeOkReal_trans s3 s4))) (certRangeOkReal_trans (certRangeOkReal_trans s5 s6) (certRangeOkReal_trans s7 (certRangeOkReal_trans s8 s9)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s10 s11) (certRangeOkReal_trans s12 (certRangeOkReal_trans s13 s14))) (certRangeOkReal_trans (certRangeOkReal_trans s15 (certRangeOkReal_trans s16 s17)) (certRangeOkReal_trans s18 (certRangeOkReal_trans s19 s20))))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s21 s22) (certRangeOkReal_trans s23 (certRangeOkReal_trans s24 s25))) (certRangeOkReal_trans (certRangeOkReal_trans s26 s27) (certRangeOkReal_trans s28 (certRangeOkReal_trans s29 s30)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s31 s32) (certRangeOkReal_trans s33 (certRangeOkReal_trans s34 s35))) (certRangeOkReal_trans (certRangeOkReal_trans s36 (certRangeOkReal_trans s37 s38)) (certRangeOkReal_trans s39 (certRangeOkReal_trans s40 s41))))))

theorem certRangeOkReal_1 {i : Nat} (hlo : 420 ≤ i) (hhi : i < 840) :
    dagNodeOkReal dagOpReal dagBytesReal i = true :=
  dagNodeOkReal_of_certRangeOkReal shard_1 hlo hhi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert1
