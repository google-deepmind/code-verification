/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # Real-Primitive Per-Node DAG Certificate Shard 0 (`0 ≤ id < 420`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert0

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagOpReal dagBytesReal certRangeOkReal certRangeOkReal_trans dagNodeOkReal_of_certRangeOkReal)

public section

set_option autoImplicit false

private theorem s0 : certRangeOkReal 0 10 = true := by rfl_kernel
private theorem s1 : certRangeOkReal 10 20 = true := by rfl_kernel
private theorem s2 : certRangeOkReal 20 30 = true := by rfl_kernel
private theorem s3 : certRangeOkReal 30 40 = true := by rfl_kernel
private theorem s4 : certRangeOkReal 40 50 = true := by rfl_kernel
private theorem s5 : certRangeOkReal 50 60 = true := by rfl_kernel
private theorem s6 : certRangeOkReal 60 70 = true := by rfl_kernel
private theorem s7 : certRangeOkReal 70 80 = true := by rfl_kernel
private theorem s8 : certRangeOkReal 80 90 = true := by rfl_kernel
private theorem s9 : certRangeOkReal 90 100 = true := by rfl_kernel
private theorem s10 : certRangeOkReal 100 110 = true := by rfl_kernel
private theorem s11 : certRangeOkReal 110 120 = true := by rfl_kernel
private theorem s12 : certRangeOkReal 120 130 = true := by rfl_kernel
private theorem s13 : certRangeOkReal 130 140 = true := by rfl_kernel
private theorem s14 : certRangeOkReal 140 150 = true := by rfl_kernel
private theorem s15 : certRangeOkReal 150 160 = true := by rfl_kernel
private theorem s16 : certRangeOkReal 160 170 = true := by rfl_kernel
private theorem s17 : certRangeOkReal 170 180 = true := by rfl_kernel
private theorem s18 : certRangeOkReal 180 190 = true := by rfl_kernel
private theorem s19 : certRangeOkReal 190 200 = true := by rfl_kernel
private theorem s20 : certRangeOkReal 200 210 = true := by rfl_kernel
private theorem s21 : certRangeOkReal 210 220 = true := by rfl_kernel
private theorem s22 : certRangeOkReal 220 230 = true := by rfl_kernel
private theorem s23 : certRangeOkReal 230 240 = true := by rfl_kernel
private theorem s24 : certRangeOkReal 240 250 = true := by rfl_kernel
private theorem s25 : certRangeOkReal 250 260 = true := by rfl_kernel
private theorem s26 : certRangeOkReal 260 270 = true := by rfl_kernel
private theorem s27 : certRangeOkReal 270 280 = true := by rfl_kernel
private theorem s28 : certRangeOkReal 280 290 = true := by rfl_kernel
private theorem s29 : certRangeOkReal 290 300 = true := by rfl_kernel
private theorem s30 : certRangeOkReal 300 310 = true := by rfl_kernel
private theorem s31 : certRangeOkReal 310 320 = true := by rfl_kernel
private theorem s32 : certRangeOkReal 320 330 = true := by rfl_kernel
private theorem s33 : certRangeOkReal 330 340 = true := by rfl_kernel
private theorem s34 : certRangeOkReal 340 350 = true := by rfl_kernel
private theorem s35 : certRangeOkReal 350 360 = true := by rfl_kernel
private theorem s36 : certRangeOkReal 360 370 = true := by rfl_kernel
private theorem s37 : certRangeOkReal 370 380 = true := by rfl_kernel
private theorem s38 : certRangeOkReal 380 390 = true := by rfl_kernel
private theorem s39 : certRangeOkReal 390 400 = true := by rfl_kernel
private theorem s40 : certRangeOkReal 400 410 = true := by rfl_kernel
private theorem s41 : certRangeOkReal 410 420 = true := by rfl_kernel

private theorem shard_0 : certRangeOkReal 0 420 = true :=
  (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s0 s1) (certRangeOkReal_trans s2 (certRangeOkReal_trans s3 s4))) (certRangeOkReal_trans (certRangeOkReal_trans s5 s6) (certRangeOkReal_trans s7 (certRangeOkReal_trans s8 s9)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s10 s11) (certRangeOkReal_trans s12 (certRangeOkReal_trans s13 s14))) (certRangeOkReal_trans (certRangeOkReal_trans s15 (certRangeOkReal_trans s16 s17)) (certRangeOkReal_trans s18 (certRangeOkReal_trans s19 s20))))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s21 s22) (certRangeOkReal_trans s23 (certRangeOkReal_trans s24 s25))) (certRangeOkReal_trans (certRangeOkReal_trans s26 s27) (certRangeOkReal_trans s28 (certRangeOkReal_trans s29 s30)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s31 s32) (certRangeOkReal_trans s33 (certRangeOkReal_trans s34 s35))) (certRangeOkReal_trans (certRangeOkReal_trans s36 (certRangeOkReal_trans s37 s38)) (certRangeOkReal_trans s39 (certRangeOkReal_trans s40 s41))))))

theorem certRangeOkReal_0 {i : Nat} (hlo : 0 ≤ i) (hhi : i < 420) :
    dagNodeOkReal dagOpReal dagBytesReal i = true :=
  dagNodeOkReal_of_certRangeOkReal shard_0 hlo hhi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert0
