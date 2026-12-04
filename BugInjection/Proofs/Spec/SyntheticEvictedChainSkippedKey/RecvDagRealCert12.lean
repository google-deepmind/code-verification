/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # Real-Primitive Per-Node DAG Certificate Shard 12 (`5040 ≤ id < 5460`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert12

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagOpReal dagBytesReal certRangeOkReal certRangeOkReal_trans dagNodeOkReal_of_certRangeOkReal)

public section

set_option autoImplicit false

private theorem s0 : certRangeOkReal 5040 5050 = true := by rfl_kernel
private theorem s1 : certRangeOkReal 5050 5060 = true := by rfl_kernel
private theorem s2 : certRangeOkReal 5060 5070 = true := by rfl_kernel
private theorem s3 : certRangeOkReal 5070 5080 = true := by rfl_kernel
private theorem s4 : certRangeOkReal 5080 5090 = true := by rfl_kernel
private theorem s5 : certRangeOkReal 5090 5100 = true := by rfl_kernel
private theorem s6 : certRangeOkReal 5100 5110 = true := by rfl_kernel
private theorem s7 : certRangeOkReal 5110 5120 = true := by rfl_kernel
private theorem s8 : certRangeOkReal 5120 5130 = true := by rfl_kernel
private theorem s9 : certRangeOkReal 5130 5140 = true := by rfl_kernel
private theorem s10 : certRangeOkReal 5140 5150 = true := by rfl_kernel
private theorem s11 : certRangeOkReal 5150 5160 = true := by rfl_kernel
private theorem s12 : certRangeOkReal 5160 5170 = true := by rfl_kernel
private theorem s13 : certRangeOkReal 5170 5180 = true := by rfl_kernel
private theorem s14 : certRangeOkReal 5180 5190 = true := by rfl_kernel
private theorem s15 : certRangeOkReal 5190 5200 = true := by rfl_kernel
private theorem s16 : certRangeOkReal 5200 5210 = true := by rfl_kernel
private theorem s17 : certRangeOkReal 5210 5220 = true := by rfl_kernel
private theorem s18 : certRangeOkReal 5220 5230 = true := by rfl_kernel
private theorem s19 : certRangeOkReal 5230 5240 = true := by rfl_kernel
private theorem s20 : certRangeOkReal 5240 5250 = true := by rfl_kernel
private theorem s21 : certRangeOkReal 5250 5260 = true := by rfl_kernel
private theorem s22 : certRangeOkReal 5260 5270 = true := by rfl_kernel
private theorem s23 : certRangeOkReal 5270 5280 = true := by rfl_kernel
private theorem s24 : certRangeOkReal 5280 5290 = true := by rfl_kernel
private theorem s25 : certRangeOkReal 5290 5300 = true := by rfl_kernel
private theorem s26 : certRangeOkReal 5300 5310 = true := by rfl_kernel
private theorem s27 : certRangeOkReal 5310 5320 = true := by rfl_kernel
private theorem s28 : certRangeOkReal 5320 5330 = true := by rfl_kernel
private theorem s29 : certRangeOkReal 5330 5340 = true := by rfl_kernel
private theorem s30 : certRangeOkReal 5340 5350 = true := by rfl_kernel
private theorem s31 : certRangeOkReal 5350 5360 = true := by rfl_kernel
private theorem s32 : certRangeOkReal 5360 5370 = true := by rfl_kernel
private theorem s33 : certRangeOkReal 5370 5380 = true := by rfl_kernel
private theorem s34 : certRangeOkReal 5380 5390 = true := by rfl_kernel
private theorem s35 : certRangeOkReal 5390 5400 = true := by rfl_kernel
private theorem s36 : certRangeOkReal 5400 5410 = true := by rfl_kernel
private theorem s37 : certRangeOkReal 5410 5420 = true := by rfl_kernel
private theorem s38 : certRangeOkReal 5420 5430 = true := by rfl_kernel
private theorem s39 : certRangeOkReal 5430 5440 = true := by rfl_kernel
private theorem s40 : certRangeOkReal 5440 5450 = true := by rfl_kernel
private theorem s41 : certRangeOkReal 5450 5460 = true := by rfl_kernel

private theorem shard_12 : certRangeOkReal 5040 5460 = true :=
  (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s0 s1) (certRangeOkReal_trans s2 (certRangeOkReal_trans s3 s4))) (certRangeOkReal_trans (certRangeOkReal_trans s5 s6) (certRangeOkReal_trans s7 (certRangeOkReal_trans s8 s9)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s10 s11) (certRangeOkReal_trans s12 (certRangeOkReal_trans s13 s14))) (certRangeOkReal_trans (certRangeOkReal_trans s15 (certRangeOkReal_trans s16 s17)) (certRangeOkReal_trans s18 (certRangeOkReal_trans s19 s20))))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s21 s22) (certRangeOkReal_trans s23 (certRangeOkReal_trans s24 s25))) (certRangeOkReal_trans (certRangeOkReal_trans s26 s27) (certRangeOkReal_trans s28 (certRangeOkReal_trans s29 s30)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s31 s32) (certRangeOkReal_trans s33 (certRangeOkReal_trans s34 s35))) (certRangeOkReal_trans (certRangeOkReal_trans s36 (certRangeOkReal_trans s37 s38)) (certRangeOkReal_trans s39 (certRangeOkReal_trans s40 s41))))))

theorem certRangeOkReal_12 {i : Nat} (hlo : 5040 ≤ i) (hhi : i < 5460) :
    dagNodeOkReal dagOpReal dagBytesReal i = true :=
  dagNodeOkReal_of_certRangeOkReal shard_12 hlo hhi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert12
