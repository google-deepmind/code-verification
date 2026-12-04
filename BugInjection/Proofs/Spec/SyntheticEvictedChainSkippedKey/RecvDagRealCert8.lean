/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # Real-Primitive Per-Node DAG Certificate Shard 8 (`3360 ≤ id < 3780`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert8

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagOpReal dagBytesReal certRangeOkReal certRangeOkReal_trans dagNodeOkReal_of_certRangeOkReal)

public section

set_option autoImplicit false

private theorem s0 : certRangeOkReal 3360 3370 = true := by rfl_kernel
private theorem s1 : certRangeOkReal 3370 3380 = true := by rfl_kernel
private theorem s2 : certRangeOkReal 3380 3390 = true := by rfl_kernel
private theorem s3 : certRangeOkReal 3390 3400 = true := by rfl_kernel
private theorem s4 : certRangeOkReal 3400 3410 = true := by rfl_kernel
private theorem s5 : certRangeOkReal 3410 3420 = true := by rfl_kernel
private theorem s6 : certRangeOkReal 3420 3430 = true := by rfl_kernel
private theorem s7 : certRangeOkReal 3430 3440 = true := by rfl_kernel
private theorem s8 : certRangeOkReal 3440 3450 = true := by rfl_kernel
private theorem s9 : certRangeOkReal 3450 3460 = true := by rfl_kernel
private theorem s10 : certRangeOkReal 3460 3470 = true := by rfl_kernel
private theorem s11 : certRangeOkReal 3470 3480 = true := by rfl_kernel
private theorem s12 : certRangeOkReal 3480 3490 = true := by rfl_kernel
private theorem s13 : certRangeOkReal 3490 3500 = true := by rfl_kernel
private theorem s14 : certRangeOkReal 3500 3510 = true := by rfl_kernel
private theorem s15 : certRangeOkReal 3510 3520 = true := by rfl_kernel
private theorem s16 : certRangeOkReal 3520 3530 = true := by rfl_kernel
private theorem s17 : certRangeOkReal 3530 3540 = true := by rfl_kernel
private theorem s18 : certRangeOkReal 3540 3550 = true := by rfl_kernel
private theorem s19 : certRangeOkReal 3550 3560 = true := by rfl_kernel
private theorem s20 : certRangeOkReal 3560 3570 = true := by rfl_kernel
private theorem s21 : certRangeOkReal 3570 3580 = true := by rfl_kernel
private theorem s22 : certRangeOkReal 3580 3590 = true := by rfl_kernel
private theorem s23 : certRangeOkReal 3590 3600 = true := by rfl_kernel
private theorem s24 : certRangeOkReal 3600 3610 = true := by rfl_kernel
private theorem s25 : certRangeOkReal 3610 3620 = true := by rfl_kernel
private theorem s26 : certRangeOkReal 3620 3630 = true := by rfl_kernel
private theorem s27 : certRangeOkReal 3630 3640 = true := by rfl_kernel
private theorem s28 : certRangeOkReal 3640 3650 = true := by rfl_kernel
private theorem s29 : certRangeOkReal 3650 3660 = true := by rfl_kernel
private theorem s30 : certRangeOkReal 3660 3670 = true := by rfl_kernel
private theorem s31 : certRangeOkReal 3670 3680 = true := by rfl_kernel
private theorem s32 : certRangeOkReal 3680 3690 = true := by rfl_kernel
private theorem s33 : certRangeOkReal 3690 3700 = true := by rfl_kernel
private theorem s34 : certRangeOkReal 3700 3710 = true := by rfl_kernel
private theorem s35 : certRangeOkReal 3710 3720 = true := by rfl_kernel
private theorem s36 : certRangeOkReal 3720 3730 = true := by rfl_kernel
private theorem s37 : certRangeOkReal 3730 3740 = true := by rfl_kernel
private theorem s38 : certRangeOkReal 3740 3750 = true := by rfl_kernel
private theorem s39 : certRangeOkReal 3750 3760 = true := by rfl_kernel
private theorem s40 : certRangeOkReal 3760 3770 = true := by rfl_kernel
private theorem s41 : certRangeOkReal 3770 3780 = true := by rfl_kernel

private theorem shard_8 : certRangeOkReal 3360 3780 = true :=
  (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s0 s1) (certRangeOkReal_trans s2 (certRangeOkReal_trans s3 s4))) (certRangeOkReal_trans (certRangeOkReal_trans s5 s6) (certRangeOkReal_trans s7 (certRangeOkReal_trans s8 s9)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s10 s11) (certRangeOkReal_trans s12 (certRangeOkReal_trans s13 s14))) (certRangeOkReal_trans (certRangeOkReal_trans s15 (certRangeOkReal_trans s16 s17)) (certRangeOkReal_trans s18 (certRangeOkReal_trans s19 s20))))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s21 s22) (certRangeOkReal_trans s23 (certRangeOkReal_trans s24 s25))) (certRangeOkReal_trans (certRangeOkReal_trans s26 s27) (certRangeOkReal_trans s28 (certRangeOkReal_trans s29 s30)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s31 s32) (certRangeOkReal_trans s33 (certRangeOkReal_trans s34 s35))) (certRangeOkReal_trans (certRangeOkReal_trans s36 (certRangeOkReal_trans s37 s38)) (certRangeOkReal_trans s39 (certRangeOkReal_trans s40 s41))))))

theorem certRangeOkReal_8 {i : Nat} (hlo : 3360 ≤ i) (hhi : i < 3780) :
    dagNodeOkReal dagOpReal dagBytesReal i = true :=
  dagNodeOkReal_of_certRangeOkReal shard_8 hlo hhi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert8
