/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # Real-Primitive Per-Node DAG Certificate Shard 13 (`5460 ≤ id < 5880`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert13

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagOpReal dagBytesReal certRangeOkReal certRangeOkReal_trans dagNodeOkReal_of_certRangeOkReal)

public section

set_option autoImplicit false

private theorem s0 : certRangeOkReal 5460 5470 = true := by rfl_kernel
private theorem s1 : certRangeOkReal 5470 5480 = true := by rfl_kernel
private theorem s2 : certRangeOkReal 5480 5490 = true := by rfl_kernel
private theorem s3 : certRangeOkReal 5490 5500 = true := by rfl_kernel
private theorem s4 : certRangeOkReal 5500 5510 = true := by rfl_kernel
private theorem s5 : certRangeOkReal 5510 5520 = true := by rfl_kernel
private theorem s6 : certRangeOkReal 5520 5530 = true := by rfl_kernel
private theorem s7 : certRangeOkReal 5530 5540 = true := by rfl_kernel
private theorem s8 : certRangeOkReal 5540 5550 = true := by rfl_kernel
private theorem s9 : certRangeOkReal 5550 5560 = true := by rfl_kernel
private theorem s10 : certRangeOkReal 5560 5570 = true := by rfl_kernel
private theorem s11 : certRangeOkReal 5570 5580 = true := by rfl_kernel
private theorem s12 : certRangeOkReal 5580 5590 = true := by rfl_kernel
private theorem s13 : certRangeOkReal 5590 5600 = true := by rfl_kernel
private theorem s14 : certRangeOkReal 5600 5610 = true := by rfl_kernel
private theorem s15 : certRangeOkReal 5610 5620 = true := by rfl_kernel
private theorem s16 : certRangeOkReal 5620 5630 = true := by rfl_kernel
private theorem s17 : certRangeOkReal 5630 5640 = true := by rfl_kernel
private theorem s18 : certRangeOkReal 5640 5650 = true := by rfl_kernel
private theorem s19 : certRangeOkReal 5650 5660 = true := by rfl_kernel
private theorem s20 : certRangeOkReal 5660 5670 = true := by rfl_kernel
private theorem s21 : certRangeOkReal 5670 5680 = true := by rfl_kernel
private theorem s22 : certRangeOkReal 5680 5690 = true := by rfl_kernel
private theorem s23 : certRangeOkReal 5690 5700 = true := by rfl_kernel
private theorem s24 : certRangeOkReal 5700 5710 = true := by rfl_kernel
private theorem s25 : certRangeOkReal 5710 5720 = true := by rfl_kernel
private theorem s26 : certRangeOkReal 5720 5730 = true := by rfl_kernel
private theorem s27 : certRangeOkReal 5730 5740 = true := by rfl_kernel
private theorem s28 : certRangeOkReal 5740 5750 = true := by rfl_kernel
private theorem s29 : certRangeOkReal 5750 5760 = true := by rfl_kernel
private theorem s30 : certRangeOkReal 5760 5770 = true := by rfl_kernel
private theorem s31 : certRangeOkReal 5770 5780 = true := by rfl_kernel
private theorem s32 : certRangeOkReal 5780 5790 = true := by rfl_kernel
private theorem s33 : certRangeOkReal 5790 5800 = true := by rfl_kernel
private theorem s34 : certRangeOkReal 5800 5810 = true := by rfl_kernel
private theorem s35 : certRangeOkReal 5810 5820 = true := by rfl_kernel
private theorem s36 : certRangeOkReal 5820 5830 = true := by rfl_kernel
private theorem s37 : certRangeOkReal 5830 5840 = true := by rfl_kernel
private theorem s38 : certRangeOkReal 5840 5850 = true := by rfl_kernel
private theorem s39 : certRangeOkReal 5850 5860 = true := by rfl_kernel
private theorem s40 : certRangeOkReal 5860 5870 = true := by rfl_kernel
private theorem s41 : certRangeOkReal 5870 5880 = true := by rfl_kernel

private theorem shard_13 : certRangeOkReal 5460 5880 = true :=
  (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s0 s1) (certRangeOkReal_trans s2 (certRangeOkReal_trans s3 s4))) (certRangeOkReal_trans (certRangeOkReal_trans s5 s6) (certRangeOkReal_trans s7 (certRangeOkReal_trans s8 s9)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s10 s11) (certRangeOkReal_trans s12 (certRangeOkReal_trans s13 s14))) (certRangeOkReal_trans (certRangeOkReal_trans s15 (certRangeOkReal_trans s16 s17)) (certRangeOkReal_trans s18 (certRangeOkReal_trans s19 s20))))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s21 s22) (certRangeOkReal_trans s23 (certRangeOkReal_trans s24 s25))) (certRangeOkReal_trans (certRangeOkReal_trans s26 s27) (certRangeOkReal_trans s28 (certRangeOkReal_trans s29 s30)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s31 s32) (certRangeOkReal_trans s33 (certRangeOkReal_trans s34 s35))) (certRangeOkReal_trans (certRangeOkReal_trans s36 (certRangeOkReal_trans s37 s38)) (certRangeOkReal_trans s39 (certRangeOkReal_trans s40 s41))))))

theorem certRangeOkReal_13 {i : Nat} (hlo : 5460 ≤ i) (hhi : i < 5880) :
    dagNodeOkReal dagOpReal dagBytesReal i = true :=
  dagNodeOkReal_of_certRangeOkReal shard_13 hlo hhi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert13
