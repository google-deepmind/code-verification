/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # Real-Primitive Per-Node DAG Certificate Shard 6 (`2520 ≤ id < 2940`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert6

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagOpReal dagBytesReal certRangeOkReal certRangeOkReal_trans dagNodeOkReal_of_certRangeOkReal)

public section

set_option autoImplicit false

private theorem s0 : certRangeOkReal 2520 2530 = true := by rfl_kernel
private theorem s1 : certRangeOkReal 2530 2540 = true := by rfl_kernel
private theorem s2 : certRangeOkReal 2540 2550 = true := by rfl_kernel
private theorem s3 : certRangeOkReal 2550 2560 = true := by rfl_kernel
private theorem s4 : certRangeOkReal 2560 2570 = true := by rfl_kernel
private theorem s5 : certRangeOkReal 2570 2580 = true := by rfl_kernel
private theorem s6 : certRangeOkReal 2580 2590 = true := by rfl_kernel
private theorem s7 : certRangeOkReal 2590 2600 = true := by rfl_kernel
private theorem s8 : certRangeOkReal 2600 2610 = true := by rfl_kernel
private theorem s9 : certRangeOkReal 2610 2620 = true := by rfl_kernel
private theorem s10 : certRangeOkReal 2620 2630 = true := by rfl_kernel
private theorem s11 : certRangeOkReal 2630 2640 = true := by rfl_kernel
private theorem s12 : certRangeOkReal 2640 2650 = true := by rfl_kernel
private theorem s13 : certRangeOkReal 2650 2660 = true := by rfl_kernel
private theorem s14 : certRangeOkReal 2660 2670 = true := by rfl_kernel
private theorem s15 : certRangeOkReal 2670 2680 = true := by rfl_kernel
private theorem s16 : certRangeOkReal 2680 2690 = true := by rfl_kernel
private theorem s17 : certRangeOkReal 2690 2700 = true := by rfl_kernel
private theorem s18 : certRangeOkReal 2700 2710 = true := by rfl_kernel
private theorem s19 : certRangeOkReal 2710 2720 = true := by rfl_kernel
private theorem s20 : certRangeOkReal 2720 2730 = true := by rfl_kernel
private theorem s21 : certRangeOkReal 2730 2740 = true := by rfl_kernel
private theorem s22 : certRangeOkReal 2740 2750 = true := by rfl_kernel
private theorem s23 : certRangeOkReal 2750 2760 = true := by rfl_kernel
private theorem s24 : certRangeOkReal 2760 2770 = true := by rfl_kernel
private theorem s25 : certRangeOkReal 2770 2780 = true := by rfl_kernel
private theorem s26 : certRangeOkReal 2780 2790 = true := by rfl_kernel
private theorem s27 : certRangeOkReal 2790 2800 = true := by rfl_kernel
private theorem s28 : certRangeOkReal 2800 2810 = true := by rfl_kernel
private theorem s29 : certRangeOkReal 2810 2820 = true := by rfl_kernel
private theorem s30 : certRangeOkReal 2820 2830 = true := by rfl_kernel
private theorem s31 : certRangeOkReal 2830 2840 = true := by rfl_kernel
private theorem s32 : certRangeOkReal 2840 2850 = true := by rfl_kernel
private theorem s33 : certRangeOkReal 2850 2860 = true := by rfl_kernel
private theorem s34 : certRangeOkReal 2860 2870 = true := by rfl_kernel
private theorem s35 : certRangeOkReal 2870 2880 = true := by rfl_kernel
private theorem s36 : certRangeOkReal 2880 2890 = true := by rfl_kernel
private theorem s37 : certRangeOkReal 2890 2900 = true := by rfl_kernel
private theorem s38 : certRangeOkReal 2900 2910 = true := by rfl_kernel
private theorem s39 : certRangeOkReal 2910 2920 = true := by rfl_kernel
private theorem s40 : certRangeOkReal 2920 2930 = true := by rfl_kernel
private theorem s41 : certRangeOkReal 2930 2940 = true := by rfl_kernel

private theorem shard_6 : certRangeOkReal 2520 2940 = true :=
  (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s0 s1) (certRangeOkReal_trans s2 (certRangeOkReal_trans s3 s4))) (certRangeOkReal_trans (certRangeOkReal_trans s5 s6) (certRangeOkReal_trans s7 (certRangeOkReal_trans s8 s9)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s10 s11) (certRangeOkReal_trans s12 (certRangeOkReal_trans s13 s14))) (certRangeOkReal_trans (certRangeOkReal_trans s15 (certRangeOkReal_trans s16 s17)) (certRangeOkReal_trans s18 (certRangeOkReal_trans s19 s20))))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s21 s22) (certRangeOkReal_trans s23 (certRangeOkReal_trans s24 s25))) (certRangeOkReal_trans (certRangeOkReal_trans s26 s27) (certRangeOkReal_trans s28 (certRangeOkReal_trans s29 s30)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s31 s32) (certRangeOkReal_trans s33 (certRangeOkReal_trans s34 s35))) (certRangeOkReal_trans (certRangeOkReal_trans s36 (certRangeOkReal_trans s37 s38)) (certRangeOkReal_trans s39 (certRangeOkReal_trans s40 s41))))))

theorem certRangeOkReal_6 {i : Nat} (hlo : 2520 ≤ i) (hhi : i < 2940) :
    dagNodeOkReal dagOpReal dagBytesReal i = true :=
  dagNodeOkReal_of_certRangeOkReal shard_6 hlo hhi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert6
