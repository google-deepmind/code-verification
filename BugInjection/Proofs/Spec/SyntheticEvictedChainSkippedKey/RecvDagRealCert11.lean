/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # Real-Primitive Per-Node DAG Certificate Shard 11 (`4620 ≤ id < 5040`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert11

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagOpReal dagBytesReal certRangeOkReal certRangeOkReal_trans dagNodeOkReal_of_certRangeOkReal)

public section

set_option autoImplicit false

private theorem s0 : certRangeOkReal 4620 4630 = true := by rfl_kernel
private theorem s1 : certRangeOkReal 4630 4640 = true := by rfl_kernel
private theorem s2 : certRangeOkReal 4640 4650 = true := by rfl_kernel
private theorem s3 : certRangeOkReal 4650 4660 = true := by rfl_kernel
private theorem s4 : certRangeOkReal 4660 4670 = true := by rfl_kernel
private theorem s5 : certRangeOkReal 4670 4680 = true := by rfl_kernel
private theorem s6 : certRangeOkReal 4680 4690 = true := by rfl_kernel
private theorem s7 : certRangeOkReal 4690 4700 = true := by rfl_kernel
private theorem s8 : certRangeOkReal 4700 4710 = true := by rfl_kernel
private theorem s9 : certRangeOkReal 4710 4720 = true := by rfl_kernel
private theorem s10 : certRangeOkReal 4720 4730 = true := by rfl_kernel
private theorem s11 : certRangeOkReal 4730 4740 = true := by rfl_kernel
private theorem s12 : certRangeOkReal 4740 4750 = true := by rfl_kernel
private theorem s13 : certRangeOkReal 4750 4760 = true := by rfl_kernel
private theorem s14 : certRangeOkReal 4760 4770 = true := by rfl_kernel
private theorem s15 : certRangeOkReal 4770 4780 = true := by rfl_kernel
private theorem s16 : certRangeOkReal 4780 4790 = true := by rfl_kernel
private theorem s17 : certRangeOkReal 4790 4800 = true := by rfl_kernel
private theorem s18 : certRangeOkReal 4800 4810 = true := by rfl_kernel
private theorem s19 : certRangeOkReal 4810 4820 = true := by rfl_kernel
private theorem s20 : certRangeOkReal 4820 4830 = true := by rfl_kernel
private theorem s21 : certRangeOkReal 4830 4840 = true := by rfl_kernel
private theorem s22 : certRangeOkReal 4840 4850 = true := by rfl_kernel
private theorem s23 : certRangeOkReal 4850 4860 = true := by rfl_kernel
private theorem s24 : certRangeOkReal 4860 4870 = true := by rfl_kernel
private theorem s25 : certRangeOkReal 4870 4880 = true := by rfl_kernel
private theorem s26 : certRangeOkReal 4880 4890 = true := by rfl_kernel
private theorem s27 : certRangeOkReal 4890 4900 = true := by rfl_kernel
private theorem s28 : certRangeOkReal 4900 4910 = true := by rfl_kernel
private theorem s29 : certRangeOkReal 4910 4920 = true := by rfl_kernel
private theorem s30 : certRangeOkReal 4920 4930 = true := by rfl_kernel
private theorem s31 : certRangeOkReal 4930 4940 = true := by rfl_kernel
private theorem s32 : certRangeOkReal 4940 4950 = true := by rfl_kernel
private theorem s33 : certRangeOkReal 4950 4960 = true := by rfl_kernel
private theorem s34 : certRangeOkReal 4960 4970 = true := by rfl_kernel
private theorem s35 : certRangeOkReal 4970 4980 = true := by rfl_kernel
private theorem s36 : certRangeOkReal 4980 4990 = true := by rfl_kernel
private theorem s37 : certRangeOkReal 4990 5000 = true := by rfl_kernel
private theorem s38 : certRangeOkReal 5000 5010 = true := by rfl_kernel
private theorem s39 : certRangeOkReal 5010 5020 = true := by rfl_kernel
private theorem s40 : certRangeOkReal 5020 5030 = true := by rfl_kernel
private theorem s41 : certRangeOkReal 5030 5040 = true := by rfl_kernel

private theorem shard_11 : certRangeOkReal 4620 5040 = true :=
  (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s0 s1) (certRangeOkReal_trans s2 (certRangeOkReal_trans s3 s4))) (certRangeOkReal_trans (certRangeOkReal_trans s5 s6) (certRangeOkReal_trans s7 (certRangeOkReal_trans s8 s9)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s10 s11) (certRangeOkReal_trans s12 (certRangeOkReal_trans s13 s14))) (certRangeOkReal_trans (certRangeOkReal_trans s15 (certRangeOkReal_trans s16 s17)) (certRangeOkReal_trans s18 (certRangeOkReal_trans s19 s20))))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s21 s22) (certRangeOkReal_trans s23 (certRangeOkReal_trans s24 s25))) (certRangeOkReal_trans (certRangeOkReal_trans s26 s27) (certRangeOkReal_trans s28 (certRangeOkReal_trans s29 s30)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s31 s32) (certRangeOkReal_trans s33 (certRangeOkReal_trans s34 s35))) (certRangeOkReal_trans (certRangeOkReal_trans s36 (certRangeOkReal_trans s37 s38)) (certRangeOkReal_trans s39 (certRangeOkReal_trans s40 s41))))))

theorem certRangeOkReal_11 {i : Nat} (hlo : 4620 ≤ i) (hhi : i < 5040) :
    dagNodeOkReal dagOpReal dagBytesReal i = true :=
  dagNodeOkReal_of_certRangeOkReal shard_11 hlo hhi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert11
