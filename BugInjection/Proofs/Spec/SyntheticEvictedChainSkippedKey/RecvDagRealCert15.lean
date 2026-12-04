/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # Real-Primitive Per-Node DAG Certificate Shard 15 (`6300 ≤ id < 6716`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert15

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagOpReal dagBytesReal certRangeOkReal certRangeOkReal_trans dagNodeOkReal_of_certRangeOkReal)

public section

set_option autoImplicit false

private theorem s0 : certRangeOkReal 6300 6310 = true := by rfl_kernel
private theorem s1 : certRangeOkReal 6310 6320 = true := by rfl_kernel
private theorem s2 : certRangeOkReal 6320 6330 = true := by rfl_kernel
private theorem s3 : certRangeOkReal 6330 6340 = true := by rfl_kernel
private theorem s4 : certRangeOkReal 6340 6350 = true := by rfl_kernel
private theorem s5 : certRangeOkReal 6350 6360 = true := by rfl_kernel
private theorem s6 : certRangeOkReal 6360 6370 = true := by rfl_kernel
private theorem s7 : certRangeOkReal 6370 6380 = true := by rfl_kernel
private theorem s8 : certRangeOkReal 6380 6390 = true := by rfl_kernel
private theorem s9 : certRangeOkReal 6390 6400 = true := by rfl_kernel
private theorem s10 : certRangeOkReal 6400 6410 = true := by rfl_kernel
private theorem s11 : certRangeOkReal 6410 6420 = true := by rfl_kernel
private theorem s12 : certRangeOkReal 6420 6430 = true := by rfl_kernel
private theorem s13 : certRangeOkReal 6430 6440 = true := by rfl_kernel
private theorem s14 : certRangeOkReal 6440 6450 = true := by rfl_kernel
private theorem s15 : certRangeOkReal 6450 6460 = true := by rfl_kernel
private theorem s16 : certRangeOkReal 6460 6470 = true := by rfl_kernel
private theorem s17 : certRangeOkReal 6470 6480 = true := by rfl_kernel
private theorem s18 : certRangeOkReal 6480 6490 = true := by rfl_kernel
private theorem s19 : certRangeOkReal 6490 6500 = true := by rfl_kernel
private theorem s20 : certRangeOkReal 6500 6510 = true := by rfl_kernel
private theorem s21 : certRangeOkReal 6510 6520 = true := by rfl_kernel
private theorem s22 : certRangeOkReal 6520 6530 = true := by rfl_kernel
private theorem s23 : certRangeOkReal 6530 6540 = true := by rfl_kernel
private theorem s24 : certRangeOkReal 6540 6550 = true := by rfl_kernel
private theorem s25 : certRangeOkReal 6550 6560 = true := by rfl_kernel
private theorem s26 : certRangeOkReal 6560 6570 = true := by rfl_kernel
private theorem s27 : certRangeOkReal 6570 6580 = true := by rfl_kernel
private theorem s28 : certRangeOkReal 6580 6590 = true := by rfl_kernel
private theorem s29 : certRangeOkReal 6590 6600 = true := by rfl_kernel
private theorem s30 : certRangeOkReal 6600 6610 = true := by rfl_kernel
private theorem s31 : certRangeOkReal 6610 6620 = true := by rfl_kernel
private theorem s32 : certRangeOkReal 6620 6630 = true := by rfl_kernel
private theorem s33 : certRangeOkReal 6630 6640 = true := by rfl_kernel
private theorem s34 : certRangeOkReal 6640 6650 = true := by rfl_kernel
private theorem s35 : certRangeOkReal 6650 6660 = true := by rfl_kernel
private theorem s36 : certRangeOkReal 6660 6670 = true := by rfl_kernel
private theorem s37 : certRangeOkReal 6670 6680 = true := by rfl_kernel
private theorem s38 : certRangeOkReal 6680 6690 = true := by rfl_kernel
private theorem s39 : certRangeOkReal 6690 6700 = true := by rfl_kernel
private theorem s40 : certRangeOkReal 6700 6710 = true := by rfl_kernel
private theorem s41 : certRangeOkReal 6710 6716 = true := by rfl_kernel

private theorem shard_15 : certRangeOkReal 6300 6716 = true :=
  (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s0 s1) (certRangeOkReal_trans s2 (certRangeOkReal_trans s3 s4))) (certRangeOkReal_trans (certRangeOkReal_trans s5 s6) (certRangeOkReal_trans s7 (certRangeOkReal_trans s8 s9)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s10 s11) (certRangeOkReal_trans s12 (certRangeOkReal_trans s13 s14))) (certRangeOkReal_trans (certRangeOkReal_trans s15 (certRangeOkReal_trans s16 s17)) (certRangeOkReal_trans s18 (certRangeOkReal_trans s19 s20))))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s21 s22) (certRangeOkReal_trans s23 (certRangeOkReal_trans s24 s25))) (certRangeOkReal_trans (certRangeOkReal_trans s26 s27) (certRangeOkReal_trans s28 (certRangeOkReal_trans s29 s30)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s31 s32) (certRangeOkReal_trans s33 (certRangeOkReal_trans s34 s35))) (certRangeOkReal_trans (certRangeOkReal_trans s36 (certRangeOkReal_trans s37 s38)) (certRangeOkReal_trans s39 (certRangeOkReal_trans s40 s41))))))

theorem certRangeOkReal_15 {i : Nat} (hlo : 6300 ≤ i) (hhi : i < 6716) :
    dagNodeOkReal dagOpReal dagBytesReal i = true :=
  dagNodeOkReal_of_certRangeOkReal shard_15 hlo hhi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert15
