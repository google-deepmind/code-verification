/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # Real-Primitive Per-Node DAG Certificate Shard 5 (`2100 ≤ id < 2520`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert5

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagOpReal dagBytesReal certRangeOkReal certRangeOkReal_trans dagNodeOkReal_of_certRangeOkReal)

public section

set_option autoImplicit false

private theorem s0 : certRangeOkReal 2100 2110 = true := by rfl_kernel
private theorem s1 : certRangeOkReal 2110 2120 = true := by rfl_kernel
private theorem s2 : certRangeOkReal 2120 2130 = true := by rfl_kernel
private theorem s3 : certRangeOkReal 2130 2140 = true := by rfl_kernel
private theorem s4 : certRangeOkReal 2140 2150 = true := by rfl_kernel
private theorem s5 : certRangeOkReal 2150 2160 = true := by rfl_kernel
private theorem s6 : certRangeOkReal 2160 2170 = true := by rfl_kernel
private theorem s7 : certRangeOkReal 2170 2180 = true := by rfl_kernel
private theorem s8 : certRangeOkReal 2180 2190 = true := by rfl_kernel
private theorem s9 : certRangeOkReal 2190 2200 = true := by rfl_kernel
private theorem s10 : certRangeOkReal 2200 2210 = true := by rfl_kernel
private theorem s11 : certRangeOkReal 2210 2220 = true := by rfl_kernel
private theorem s12 : certRangeOkReal 2220 2230 = true := by rfl_kernel
private theorem s13 : certRangeOkReal 2230 2240 = true := by rfl_kernel
private theorem s14 : certRangeOkReal 2240 2250 = true := by rfl_kernel
private theorem s15 : certRangeOkReal 2250 2260 = true := by rfl_kernel
private theorem s16 : certRangeOkReal 2260 2270 = true := by rfl_kernel
private theorem s17 : certRangeOkReal 2270 2280 = true := by rfl_kernel
private theorem s18 : certRangeOkReal 2280 2290 = true := by rfl_kernel
private theorem s19 : certRangeOkReal 2290 2300 = true := by rfl_kernel
private theorem s20 : certRangeOkReal 2300 2310 = true := by rfl_kernel
private theorem s21 : certRangeOkReal 2310 2320 = true := by rfl_kernel
private theorem s22 : certRangeOkReal 2320 2330 = true := by rfl_kernel
private theorem s23 : certRangeOkReal 2330 2340 = true := by rfl_kernel
private theorem s24 : certRangeOkReal 2340 2350 = true := by rfl_kernel
private theorem s25 : certRangeOkReal 2350 2360 = true := by rfl_kernel
private theorem s26 : certRangeOkReal 2360 2370 = true := by rfl_kernel
private theorem s27 : certRangeOkReal 2370 2380 = true := by rfl_kernel
private theorem s28 : certRangeOkReal 2380 2390 = true := by rfl_kernel
private theorem s29 : certRangeOkReal 2390 2400 = true := by rfl_kernel
private theorem s30 : certRangeOkReal 2400 2410 = true := by rfl_kernel
private theorem s31 : certRangeOkReal 2410 2420 = true := by rfl_kernel
private theorem s32 : certRangeOkReal 2420 2430 = true := by rfl_kernel
private theorem s33 : certRangeOkReal 2430 2440 = true := by rfl_kernel
private theorem s34 : certRangeOkReal 2440 2450 = true := by rfl_kernel
private theorem s35 : certRangeOkReal 2450 2460 = true := by rfl_kernel
private theorem s36 : certRangeOkReal 2460 2470 = true := by rfl_kernel
private theorem s37 : certRangeOkReal 2470 2480 = true := by rfl_kernel
private theorem s38 : certRangeOkReal 2480 2490 = true := by rfl_kernel
private theorem s39 : certRangeOkReal 2490 2500 = true := by rfl_kernel
private theorem s40 : certRangeOkReal 2500 2510 = true := by rfl_kernel
private theorem s41 : certRangeOkReal 2510 2520 = true := by rfl_kernel

private theorem shard_5 : certRangeOkReal 2100 2520 = true :=
  (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s0 s1) (certRangeOkReal_trans s2 (certRangeOkReal_trans s3 s4))) (certRangeOkReal_trans (certRangeOkReal_trans s5 s6) (certRangeOkReal_trans s7 (certRangeOkReal_trans s8 s9)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s10 s11) (certRangeOkReal_trans s12 (certRangeOkReal_trans s13 s14))) (certRangeOkReal_trans (certRangeOkReal_trans s15 (certRangeOkReal_trans s16 s17)) (certRangeOkReal_trans s18 (certRangeOkReal_trans s19 s20))))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s21 s22) (certRangeOkReal_trans s23 (certRangeOkReal_trans s24 s25))) (certRangeOkReal_trans (certRangeOkReal_trans s26 s27) (certRangeOkReal_trans s28 (certRangeOkReal_trans s29 s30)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s31 s32) (certRangeOkReal_trans s33 (certRangeOkReal_trans s34 s35))) (certRangeOkReal_trans (certRangeOkReal_trans s36 (certRangeOkReal_trans s37 s38)) (certRangeOkReal_trans s39 (certRangeOkReal_trans s40 s41))))))

theorem certRangeOkReal_5 {i : Nat} (hlo : 2100 ≤ i) (hhi : i < 2520) :
    dagNodeOkReal dagOpReal dagBytesReal i = true :=
  dagNodeOkReal_of_certRangeOkReal shard_5 hlo hhi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert5
