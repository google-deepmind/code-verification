/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # Real-Primitive Per-Node DAG Certificate Shard 14 (`5880 ≤ id < 6300`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert14

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagOpReal dagBytesReal certRangeOkReal certRangeOkReal_trans dagNodeOkReal_of_certRangeOkReal)

public section

set_option autoImplicit false

private theorem s0 : certRangeOkReal 5880 5890 = true := by rfl_kernel
private theorem s1 : certRangeOkReal 5890 5900 = true := by rfl_kernel
private theorem s2 : certRangeOkReal 5900 5910 = true := by rfl_kernel
private theorem s3 : certRangeOkReal 5910 5920 = true := by rfl_kernel
private theorem s4 : certRangeOkReal 5920 5930 = true := by rfl_kernel
private theorem s5 : certRangeOkReal 5930 5940 = true := by rfl_kernel
private theorem s6 : certRangeOkReal 5940 5950 = true := by rfl_kernel
private theorem s7 : certRangeOkReal 5950 5960 = true := by rfl_kernel
private theorem s8 : certRangeOkReal 5960 5970 = true := by rfl_kernel
private theorem s9 : certRangeOkReal 5970 5980 = true := by rfl_kernel
private theorem s10 : certRangeOkReal 5980 5990 = true := by rfl_kernel
private theorem s11 : certRangeOkReal 5990 6000 = true := by rfl_kernel
private theorem s12 : certRangeOkReal 6000 6010 = true := by rfl_kernel
private theorem s13 : certRangeOkReal 6010 6020 = true := by rfl_kernel
private theorem s14 : certRangeOkReal 6020 6030 = true := by rfl_kernel
private theorem s15 : certRangeOkReal 6030 6040 = true := by rfl_kernel
private theorem s16 : certRangeOkReal 6040 6050 = true := by rfl_kernel
private theorem s17 : certRangeOkReal 6050 6060 = true := by rfl_kernel
private theorem s18 : certRangeOkReal 6060 6070 = true := by rfl_kernel
private theorem s19 : certRangeOkReal 6070 6080 = true := by rfl_kernel
private theorem s20 : certRangeOkReal 6080 6090 = true := by rfl_kernel
private theorem s21 : certRangeOkReal 6090 6100 = true := by rfl_kernel
private theorem s22 : certRangeOkReal 6100 6110 = true := by rfl_kernel
private theorem s23 : certRangeOkReal 6110 6120 = true := by rfl_kernel
private theorem s24 : certRangeOkReal 6120 6130 = true := by rfl_kernel
private theorem s25 : certRangeOkReal 6130 6140 = true := by rfl_kernel
private theorem s26 : certRangeOkReal 6140 6150 = true := by rfl_kernel
private theorem s27 : certRangeOkReal 6150 6160 = true := by rfl_kernel
private theorem s28 : certRangeOkReal 6160 6170 = true := by rfl_kernel
private theorem s29 : certRangeOkReal 6170 6180 = true := by rfl_kernel
private theorem s30 : certRangeOkReal 6180 6190 = true := by rfl_kernel
private theorem s31 : certRangeOkReal 6190 6200 = true := by rfl_kernel
private theorem s32 : certRangeOkReal 6200 6210 = true := by rfl_kernel
private theorem s33 : certRangeOkReal 6210 6220 = true := by rfl_kernel
private theorem s34 : certRangeOkReal 6220 6230 = true := by rfl_kernel
private theorem s35 : certRangeOkReal 6230 6240 = true := by rfl_kernel
private theorem s36 : certRangeOkReal 6240 6250 = true := by rfl_kernel
private theorem s37 : certRangeOkReal 6250 6260 = true := by rfl_kernel
private theorem s38 : certRangeOkReal 6260 6270 = true := by rfl_kernel
private theorem s39 : certRangeOkReal 6270 6280 = true := by rfl_kernel
private theorem s40 : certRangeOkReal 6280 6290 = true := by rfl_kernel
private theorem s41 : certRangeOkReal 6290 6300 = true := by rfl_kernel

private theorem shard_14 : certRangeOkReal 5880 6300 = true :=
  (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s0 s1) (certRangeOkReal_trans s2 (certRangeOkReal_trans s3 s4))) (certRangeOkReal_trans (certRangeOkReal_trans s5 s6) (certRangeOkReal_trans s7 (certRangeOkReal_trans s8 s9)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s10 s11) (certRangeOkReal_trans s12 (certRangeOkReal_trans s13 s14))) (certRangeOkReal_trans (certRangeOkReal_trans s15 (certRangeOkReal_trans s16 s17)) (certRangeOkReal_trans s18 (certRangeOkReal_trans s19 s20))))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s21 s22) (certRangeOkReal_trans s23 (certRangeOkReal_trans s24 s25))) (certRangeOkReal_trans (certRangeOkReal_trans s26 s27) (certRangeOkReal_trans s28 (certRangeOkReal_trans s29 s30)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s31 s32) (certRangeOkReal_trans s33 (certRangeOkReal_trans s34 s35))) (certRangeOkReal_trans (certRangeOkReal_trans s36 (certRangeOkReal_trans s37 s38)) (certRangeOkReal_trans s39 (certRangeOkReal_trans s40 s41))))))

theorem certRangeOkReal_14 {i : Nat} (hlo : 5880 ≤ i) (hhi : i < 6300) :
    dagNodeOkReal dagOpReal dagBytesReal i = true :=
  dagNodeOkReal_of_certRangeOkReal shard_14 hlo hhi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert14
