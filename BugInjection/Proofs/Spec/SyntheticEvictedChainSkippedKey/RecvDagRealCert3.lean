/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # Real-Primitive Per-Node DAG Certificate Shard 3 (`1260 ≤ id < 1680`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert3

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagOpReal dagBytesReal certRangeOkReal certRangeOkReal_trans dagNodeOkReal_of_certRangeOkReal)

public section

set_option autoImplicit false

private theorem s0 : certRangeOkReal 1260 1270 = true := by rfl_kernel
private theorem s1 : certRangeOkReal 1270 1280 = true := by rfl_kernel
private theorem s2 : certRangeOkReal 1280 1290 = true := by rfl_kernel
private theorem s3 : certRangeOkReal 1290 1300 = true := by rfl_kernel
private theorem s4 : certRangeOkReal 1300 1310 = true := by rfl_kernel
private theorem s5 : certRangeOkReal 1310 1320 = true := by rfl_kernel
private theorem s6 : certRangeOkReal 1320 1330 = true := by rfl_kernel
private theorem s7 : certRangeOkReal 1330 1340 = true := by rfl_kernel
private theorem s8 : certRangeOkReal 1340 1350 = true := by rfl_kernel
private theorem s9 : certRangeOkReal 1350 1360 = true := by rfl_kernel
private theorem s10 : certRangeOkReal 1360 1370 = true := by rfl_kernel
private theorem s11 : certRangeOkReal 1370 1380 = true := by rfl_kernel
private theorem s12 : certRangeOkReal 1380 1390 = true := by rfl_kernel
private theorem s13 : certRangeOkReal 1390 1400 = true := by rfl_kernel
private theorem s14 : certRangeOkReal 1400 1410 = true := by rfl_kernel
private theorem s15 : certRangeOkReal 1410 1420 = true := by rfl_kernel
private theorem s16 : certRangeOkReal 1420 1430 = true := by rfl_kernel
private theorem s17 : certRangeOkReal 1430 1440 = true := by rfl_kernel
private theorem s18 : certRangeOkReal 1440 1450 = true := by rfl_kernel
private theorem s19 : certRangeOkReal 1450 1460 = true := by rfl_kernel
private theorem s20 : certRangeOkReal 1460 1470 = true := by rfl_kernel
private theorem s21 : certRangeOkReal 1470 1480 = true := by rfl_kernel
private theorem s22 : certRangeOkReal 1480 1490 = true := by rfl_kernel
private theorem s23 : certRangeOkReal 1490 1500 = true := by rfl_kernel
private theorem s24 : certRangeOkReal 1500 1510 = true := by rfl_kernel
private theorem s25 : certRangeOkReal 1510 1520 = true := by rfl_kernel
private theorem s26 : certRangeOkReal 1520 1530 = true := by rfl_kernel
private theorem s27 : certRangeOkReal 1530 1540 = true := by rfl_kernel
private theorem s28 : certRangeOkReal 1540 1550 = true := by rfl_kernel
private theorem s29 : certRangeOkReal 1550 1560 = true := by rfl_kernel
private theorem s30 : certRangeOkReal 1560 1570 = true := by rfl_kernel
private theorem s31 : certRangeOkReal 1570 1580 = true := by rfl_kernel
private theorem s32 : certRangeOkReal 1580 1590 = true := by rfl_kernel
private theorem s33 : certRangeOkReal 1590 1600 = true := by rfl_kernel
private theorem s34 : certRangeOkReal 1600 1610 = true := by rfl_kernel
private theorem s35 : certRangeOkReal 1610 1620 = true := by rfl_kernel
private theorem s36 : certRangeOkReal 1620 1630 = true := by rfl_kernel
private theorem s37 : certRangeOkReal 1630 1640 = true := by rfl_kernel
private theorem s38 : certRangeOkReal 1640 1650 = true := by rfl_kernel
private theorem s39 : certRangeOkReal 1650 1660 = true := by rfl_kernel
private theorem s40 : certRangeOkReal 1660 1670 = true := by rfl_kernel
private theorem s41 : certRangeOkReal 1670 1680 = true := by rfl_kernel

private theorem shard_3 : certRangeOkReal 1260 1680 = true :=
  (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s0 s1) (certRangeOkReal_trans s2 (certRangeOkReal_trans s3 s4))) (certRangeOkReal_trans (certRangeOkReal_trans s5 s6) (certRangeOkReal_trans s7 (certRangeOkReal_trans s8 s9)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s10 s11) (certRangeOkReal_trans s12 (certRangeOkReal_trans s13 s14))) (certRangeOkReal_trans (certRangeOkReal_trans s15 (certRangeOkReal_trans s16 s17)) (certRangeOkReal_trans s18 (certRangeOkReal_trans s19 s20))))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s21 s22) (certRangeOkReal_trans s23 (certRangeOkReal_trans s24 s25))) (certRangeOkReal_trans (certRangeOkReal_trans s26 s27) (certRangeOkReal_trans s28 (certRangeOkReal_trans s29 s30)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s31 s32) (certRangeOkReal_trans s33 (certRangeOkReal_trans s34 s35))) (certRangeOkReal_trans (certRangeOkReal_trans s36 (certRangeOkReal_trans s37 s38)) (certRangeOkReal_trans s39 (certRangeOkReal_trans s40 s41))))))

theorem certRangeOkReal_3 {i : Nat} (hlo : 1260 ≤ i) (hhi : i < 1680) :
    dagNodeOkReal dagOpReal dagBytesReal i = true :=
  dagNodeOkReal_of_certRangeOkReal shard_3 hlo hhi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert3
