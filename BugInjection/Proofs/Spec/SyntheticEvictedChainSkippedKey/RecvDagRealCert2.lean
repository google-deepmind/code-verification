/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # Real-Primitive Per-Node DAG Certificate Shard 2 (`840 ≤ id < 1260`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert2

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagOpReal dagBytesReal certRangeOkReal certRangeOkReal_trans dagNodeOkReal_of_certRangeOkReal)

public section

set_option autoImplicit false

private theorem s0 : certRangeOkReal 840 850 = true := by rfl_kernel
private theorem s1 : certRangeOkReal 850 860 = true := by rfl_kernel
private theorem s2 : certRangeOkReal 860 870 = true := by rfl_kernel
private theorem s3 : certRangeOkReal 870 880 = true := by rfl_kernel
private theorem s4 : certRangeOkReal 880 890 = true := by rfl_kernel
private theorem s5 : certRangeOkReal 890 900 = true := by rfl_kernel
private theorem s6 : certRangeOkReal 900 910 = true := by rfl_kernel
private theorem s7 : certRangeOkReal 910 920 = true := by rfl_kernel
private theorem s8 : certRangeOkReal 920 930 = true := by rfl_kernel
private theorem s9 : certRangeOkReal 930 940 = true := by rfl_kernel
private theorem s10 : certRangeOkReal 940 950 = true := by rfl_kernel
private theorem s11 : certRangeOkReal 950 960 = true := by rfl_kernel
private theorem s12 : certRangeOkReal 960 970 = true := by rfl_kernel
private theorem s13 : certRangeOkReal 970 980 = true := by rfl_kernel
private theorem s14 : certRangeOkReal 980 990 = true := by rfl_kernel
private theorem s15 : certRangeOkReal 990 1000 = true := by rfl_kernel
private theorem s16 : certRangeOkReal 1000 1010 = true := by rfl_kernel
private theorem s17 : certRangeOkReal 1010 1020 = true := by rfl_kernel
private theorem s18 : certRangeOkReal 1020 1030 = true := by rfl_kernel
private theorem s19 : certRangeOkReal 1030 1040 = true := by rfl_kernel
private theorem s20 : certRangeOkReal 1040 1050 = true := by rfl_kernel
private theorem s21 : certRangeOkReal 1050 1060 = true := by rfl_kernel
private theorem s22 : certRangeOkReal 1060 1070 = true := by rfl_kernel
private theorem s23 : certRangeOkReal 1070 1080 = true := by rfl_kernel
private theorem s24 : certRangeOkReal 1080 1090 = true := by rfl_kernel
private theorem s25 : certRangeOkReal 1090 1100 = true := by rfl_kernel
private theorem s26 : certRangeOkReal 1100 1110 = true := by rfl_kernel
private theorem s27 : certRangeOkReal 1110 1120 = true := by rfl_kernel
private theorem s28 : certRangeOkReal 1120 1130 = true := by rfl_kernel
private theorem s29 : certRangeOkReal 1130 1140 = true := by rfl_kernel
private theorem s30 : certRangeOkReal 1140 1150 = true := by rfl_kernel
private theorem s31 : certRangeOkReal 1150 1160 = true := by rfl_kernel
private theorem s32 : certRangeOkReal 1160 1170 = true := by rfl_kernel
private theorem s33 : certRangeOkReal 1170 1180 = true := by rfl_kernel
private theorem s34 : certRangeOkReal 1180 1190 = true := by rfl_kernel
private theorem s35 : certRangeOkReal 1190 1200 = true := by rfl_kernel
private theorem s36 : certRangeOkReal 1200 1210 = true := by rfl_kernel
private theorem s37 : certRangeOkReal 1210 1220 = true := by rfl_kernel
private theorem s38 : certRangeOkReal 1220 1230 = true := by rfl_kernel
private theorem s39 : certRangeOkReal 1230 1240 = true := by rfl_kernel
private theorem s40 : certRangeOkReal 1240 1250 = true := by rfl_kernel
private theorem s41 : certRangeOkReal 1250 1260 = true := by rfl_kernel

private theorem shard_2 : certRangeOkReal 840 1260 = true :=
  (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s0 s1) (certRangeOkReal_trans s2 (certRangeOkReal_trans s3 s4))) (certRangeOkReal_trans (certRangeOkReal_trans s5 s6) (certRangeOkReal_trans s7 (certRangeOkReal_trans s8 s9)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s10 s11) (certRangeOkReal_trans s12 (certRangeOkReal_trans s13 s14))) (certRangeOkReal_trans (certRangeOkReal_trans s15 (certRangeOkReal_trans s16 s17)) (certRangeOkReal_trans s18 (certRangeOkReal_trans s19 s20))))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s21 s22) (certRangeOkReal_trans s23 (certRangeOkReal_trans s24 s25))) (certRangeOkReal_trans (certRangeOkReal_trans s26 s27) (certRangeOkReal_trans s28 (certRangeOkReal_trans s29 s30)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s31 s32) (certRangeOkReal_trans s33 (certRangeOkReal_trans s34 s35))) (certRangeOkReal_trans (certRangeOkReal_trans s36 (certRangeOkReal_trans s37 s38)) (certRangeOkReal_trans s39 (certRangeOkReal_trans s40 s41))))))

theorem certRangeOkReal_2 {i : Nat} (hlo : 840 ≤ i) (hhi : i < 1260) :
    dagNodeOkReal dagOpReal dagBytesReal i = true :=
  dagNodeOkReal_of_certRangeOkReal shard_2 hlo hhi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert2
