/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # Real-Primitive Per-Node DAG Certificate Shard 9 (`3780 ≤ id < 4200`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert9

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagOpReal dagBytesReal certRangeOkReal certRangeOkReal_trans dagNodeOkReal_of_certRangeOkReal)

public section

set_option autoImplicit false

private theorem s0 : certRangeOkReal 3780 3790 = true := by rfl_kernel
private theorem s1 : certRangeOkReal 3790 3800 = true := by rfl_kernel
private theorem s2 : certRangeOkReal 3800 3810 = true := by rfl_kernel
private theorem s3 : certRangeOkReal 3810 3820 = true := by rfl_kernel
private theorem s4 : certRangeOkReal 3820 3830 = true := by rfl_kernel
private theorem s5 : certRangeOkReal 3830 3840 = true := by rfl_kernel
private theorem s6 : certRangeOkReal 3840 3850 = true := by rfl_kernel
private theorem s7 : certRangeOkReal 3850 3860 = true := by rfl_kernel
private theorem s8 : certRangeOkReal 3860 3870 = true := by rfl_kernel
private theorem s9 : certRangeOkReal 3870 3880 = true := by rfl_kernel
private theorem s10 : certRangeOkReal 3880 3890 = true := by rfl_kernel
private theorem s11 : certRangeOkReal 3890 3900 = true := by rfl_kernel
private theorem s12 : certRangeOkReal 3900 3910 = true := by rfl_kernel
private theorem s13 : certRangeOkReal 3910 3920 = true := by rfl_kernel
private theorem s14 : certRangeOkReal 3920 3930 = true := by rfl_kernel
private theorem s15 : certRangeOkReal 3930 3940 = true := by rfl_kernel
private theorem s16 : certRangeOkReal 3940 3950 = true := by rfl_kernel
private theorem s17 : certRangeOkReal 3950 3960 = true := by rfl_kernel
private theorem s18 : certRangeOkReal 3960 3970 = true := by rfl_kernel
private theorem s19 : certRangeOkReal 3970 3980 = true := by rfl_kernel
private theorem s20 : certRangeOkReal 3980 3990 = true := by rfl_kernel
private theorem s21 : certRangeOkReal 3990 4000 = true := by rfl_kernel
private theorem s22 : certRangeOkReal 4000 4010 = true := by rfl_kernel
private theorem s23 : certRangeOkReal 4010 4020 = true := by rfl_kernel
private theorem s24 : certRangeOkReal 4020 4030 = true := by rfl_kernel
private theorem s25 : certRangeOkReal 4030 4040 = true := by rfl_kernel
private theorem s26 : certRangeOkReal 4040 4050 = true := by rfl_kernel
private theorem s27 : certRangeOkReal 4050 4060 = true := by rfl_kernel
private theorem s28 : certRangeOkReal 4060 4070 = true := by rfl_kernel
private theorem s29 : certRangeOkReal 4070 4080 = true := by rfl_kernel
private theorem s30 : certRangeOkReal 4080 4090 = true := by rfl_kernel
private theorem s31 : certRangeOkReal 4090 4100 = true := by rfl_kernel
private theorem s32 : certRangeOkReal 4100 4110 = true := by rfl_kernel
private theorem s33 : certRangeOkReal 4110 4120 = true := by rfl_kernel
private theorem s34 : certRangeOkReal 4120 4130 = true := by rfl_kernel
private theorem s35 : certRangeOkReal 4130 4140 = true := by rfl_kernel
private theorem s36 : certRangeOkReal 4140 4150 = true := by rfl_kernel
private theorem s37 : certRangeOkReal 4150 4160 = true := by rfl_kernel
private theorem s38 : certRangeOkReal 4160 4170 = true := by rfl_kernel
private theorem s39 : certRangeOkReal 4170 4180 = true := by rfl_kernel
private theorem s40 : certRangeOkReal 4180 4190 = true := by rfl_kernel
private theorem s41 : certRangeOkReal 4190 4200 = true := by rfl_kernel

private theorem shard_9 : certRangeOkReal 3780 4200 = true :=
  (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s0 s1) (certRangeOkReal_trans s2 (certRangeOkReal_trans s3 s4))) (certRangeOkReal_trans (certRangeOkReal_trans s5 s6) (certRangeOkReal_trans s7 (certRangeOkReal_trans s8 s9)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s10 s11) (certRangeOkReal_trans s12 (certRangeOkReal_trans s13 s14))) (certRangeOkReal_trans (certRangeOkReal_trans s15 (certRangeOkReal_trans s16 s17)) (certRangeOkReal_trans s18 (certRangeOkReal_trans s19 s20))))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s21 s22) (certRangeOkReal_trans s23 (certRangeOkReal_trans s24 s25))) (certRangeOkReal_trans (certRangeOkReal_trans s26 s27) (certRangeOkReal_trans s28 (certRangeOkReal_trans s29 s30)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s31 s32) (certRangeOkReal_trans s33 (certRangeOkReal_trans s34 s35))) (certRangeOkReal_trans (certRangeOkReal_trans s36 (certRangeOkReal_trans s37 s38)) (certRangeOkReal_trans s39 (certRangeOkReal_trans s40 s41))))))

theorem certRangeOkReal_9 {i : Nat} (hlo : 3780 ≤ i) (hhi : i < 4200) :
    dagNodeOkReal dagOpReal dagBytesReal i = true :=
  dagNodeOkReal_of_certRangeOkReal shard_9 hlo hhi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert9
