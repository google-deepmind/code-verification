/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # Real-Primitive Per-Node DAG Certificate Shard 10 (`4200 ≤ id < 4620`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert10

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagOpReal dagBytesReal certRangeOkReal certRangeOkReal_trans dagNodeOkReal_of_certRangeOkReal)

public section

set_option autoImplicit false

private theorem s0 : certRangeOkReal 4200 4210 = true := by rfl_kernel
private theorem s1 : certRangeOkReal 4210 4220 = true := by rfl_kernel
private theorem s2 : certRangeOkReal 4220 4230 = true := by rfl_kernel
private theorem s3 : certRangeOkReal 4230 4240 = true := by rfl_kernel
private theorem s4 : certRangeOkReal 4240 4250 = true := by rfl_kernel
private theorem s5 : certRangeOkReal 4250 4260 = true := by rfl_kernel
private theorem s6 : certRangeOkReal 4260 4270 = true := by rfl_kernel
private theorem s7 : certRangeOkReal 4270 4280 = true := by rfl_kernel
private theorem s8 : certRangeOkReal 4280 4290 = true := by rfl_kernel
private theorem s9 : certRangeOkReal 4290 4300 = true := by rfl_kernel
private theorem s10 : certRangeOkReal 4300 4310 = true := by rfl_kernel
private theorem s11 : certRangeOkReal 4310 4320 = true := by rfl_kernel
private theorem s12 : certRangeOkReal 4320 4330 = true := by rfl_kernel
private theorem s13 : certRangeOkReal 4330 4340 = true := by rfl_kernel
private theorem s14 : certRangeOkReal 4340 4350 = true := by rfl_kernel
private theorem s15 : certRangeOkReal 4350 4360 = true := by rfl_kernel
private theorem s16 : certRangeOkReal 4360 4370 = true := by rfl_kernel
private theorem s17 : certRangeOkReal 4370 4380 = true := by rfl_kernel
private theorem s18 : certRangeOkReal 4380 4390 = true := by rfl_kernel
private theorem s19 : certRangeOkReal 4390 4400 = true := by rfl_kernel
private theorem s20 : certRangeOkReal 4400 4410 = true := by rfl_kernel
private theorem s21 : certRangeOkReal 4410 4420 = true := by rfl_kernel
private theorem s22 : certRangeOkReal 4420 4430 = true := by rfl_kernel
private theorem s23 : certRangeOkReal 4430 4440 = true := by rfl_kernel
private theorem s24 : certRangeOkReal 4440 4450 = true := by rfl_kernel
private theorem s25 : certRangeOkReal 4450 4460 = true := by rfl_kernel
private theorem s26 : certRangeOkReal 4460 4470 = true := by rfl_kernel
private theorem s27 : certRangeOkReal 4470 4480 = true := by rfl_kernel
private theorem s28 : certRangeOkReal 4480 4490 = true := by rfl_kernel
private theorem s29 : certRangeOkReal 4490 4500 = true := by rfl_kernel
private theorem s30 : certRangeOkReal 4500 4510 = true := by rfl_kernel
private theorem s31 : certRangeOkReal 4510 4520 = true := by rfl_kernel
private theorem s32 : certRangeOkReal 4520 4530 = true := by rfl_kernel
private theorem s33 : certRangeOkReal 4530 4540 = true := by rfl_kernel
private theorem s34 : certRangeOkReal 4540 4550 = true := by rfl_kernel
private theorem s35 : certRangeOkReal 4550 4560 = true := by rfl_kernel
private theorem s36 : certRangeOkReal 4560 4570 = true := by rfl_kernel
private theorem s37 : certRangeOkReal 4570 4580 = true := by rfl_kernel
private theorem s38 : certRangeOkReal 4580 4590 = true := by rfl_kernel
private theorem s39 : certRangeOkReal 4590 4600 = true := by rfl_kernel
private theorem s40 : certRangeOkReal 4600 4610 = true := by rfl_kernel
private theorem s41 : certRangeOkReal 4610 4620 = true := by rfl_kernel

private theorem shard_10 : certRangeOkReal 4200 4620 = true :=
  (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s0 s1) (certRangeOkReal_trans s2 (certRangeOkReal_trans s3 s4))) (certRangeOkReal_trans (certRangeOkReal_trans s5 s6) (certRangeOkReal_trans s7 (certRangeOkReal_trans s8 s9)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s10 s11) (certRangeOkReal_trans s12 (certRangeOkReal_trans s13 s14))) (certRangeOkReal_trans (certRangeOkReal_trans s15 (certRangeOkReal_trans s16 s17)) (certRangeOkReal_trans s18 (certRangeOkReal_trans s19 s20))))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s21 s22) (certRangeOkReal_trans s23 (certRangeOkReal_trans s24 s25))) (certRangeOkReal_trans (certRangeOkReal_trans s26 s27) (certRangeOkReal_trans s28 (certRangeOkReal_trans s29 s30)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s31 s32) (certRangeOkReal_trans s33 (certRangeOkReal_trans s34 s35))) (certRangeOkReal_trans (certRangeOkReal_trans s36 (certRangeOkReal_trans s37 s38)) (certRangeOkReal_trans s39 (certRangeOkReal_trans s40 s41))))))

theorem certRangeOkReal_10 {i : Nat} (hlo : 4200 ≤ i) (hhi : i < 4620) :
    dagNodeOkReal dagOpReal dagBytesReal i = true :=
  dagNodeOkReal_of_certRangeOkReal shard_10 hlo hhi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert10
