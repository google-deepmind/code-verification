/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-! # Real-Primitive Per-Node DAG Certificate Shard 4 (`1680 ≤ id < 2100`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert4

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagOpReal dagBytesReal certRangeOkReal certRangeOkReal_trans dagNodeOkReal_of_certRangeOkReal)

public section

set_option autoImplicit false

private theorem s0 : certRangeOkReal 1680 1690 = true := by rfl_kernel
private theorem s1 : certRangeOkReal 1690 1700 = true := by rfl_kernel
private theorem s2 : certRangeOkReal 1700 1710 = true := by rfl_kernel
private theorem s3 : certRangeOkReal 1710 1720 = true := by rfl_kernel
private theorem s4 : certRangeOkReal 1720 1730 = true := by rfl_kernel
private theorem s5 : certRangeOkReal 1730 1740 = true := by rfl_kernel
private theorem s6 : certRangeOkReal 1740 1750 = true := by rfl_kernel
private theorem s7 : certRangeOkReal 1750 1760 = true := by rfl_kernel
private theorem s8 : certRangeOkReal 1760 1770 = true := by rfl_kernel
private theorem s9 : certRangeOkReal 1770 1780 = true := by rfl_kernel
private theorem s10 : certRangeOkReal 1780 1790 = true := by rfl_kernel
private theorem s11 : certRangeOkReal 1790 1800 = true := by rfl_kernel
private theorem s12 : certRangeOkReal 1800 1810 = true := by rfl_kernel
private theorem s13 : certRangeOkReal 1810 1820 = true := by rfl_kernel
private theorem s14 : certRangeOkReal 1820 1830 = true := by rfl_kernel
private theorem s15 : certRangeOkReal 1830 1840 = true := by rfl_kernel
private theorem s16 : certRangeOkReal 1840 1850 = true := by rfl_kernel
private theorem s17 : certRangeOkReal 1850 1860 = true := by rfl_kernel
private theorem s18 : certRangeOkReal 1860 1870 = true := by rfl_kernel
private theorem s19 : certRangeOkReal 1870 1880 = true := by rfl_kernel
private theorem s20 : certRangeOkReal 1880 1890 = true := by rfl_kernel
private theorem s21 : certRangeOkReal 1890 1900 = true := by rfl_kernel
private theorem s22 : certRangeOkReal 1900 1910 = true := by rfl_kernel
private theorem s23 : certRangeOkReal 1910 1920 = true := by rfl_kernel
private theorem s24 : certRangeOkReal 1920 1930 = true := by rfl_kernel
private theorem s25 : certRangeOkReal 1930 1940 = true := by rfl_kernel
private theorem s26 : certRangeOkReal 1940 1950 = true := by rfl_kernel
private theorem s27 : certRangeOkReal 1950 1960 = true := by rfl_kernel
private theorem s28 : certRangeOkReal 1960 1970 = true := by rfl_kernel
private theorem s29 : certRangeOkReal 1970 1980 = true := by rfl_kernel
private theorem s30 : certRangeOkReal 1980 1990 = true := by rfl_kernel
private theorem s31 : certRangeOkReal 1990 2000 = true := by rfl_kernel
private theorem s32 : certRangeOkReal 2000 2010 = true := by rfl_kernel
private theorem s33 : certRangeOkReal 2010 2020 = true := by rfl_kernel
private theorem s34 : certRangeOkReal 2020 2030 = true := by rfl_kernel
private theorem s35 : certRangeOkReal 2030 2040 = true := by rfl_kernel
private theorem s36 : certRangeOkReal 2040 2050 = true := by rfl_kernel
private theorem s37 : certRangeOkReal 2050 2060 = true := by rfl_kernel
private theorem s38 : certRangeOkReal 2060 2070 = true := by rfl_kernel
private theorem s39 : certRangeOkReal 2070 2080 = true := by rfl_kernel
private theorem s40 : certRangeOkReal 2080 2090 = true := by rfl_kernel
private theorem s41 : certRangeOkReal 2090 2100 = true := by rfl_kernel

private theorem shard_4 : certRangeOkReal 1680 2100 = true :=
  (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s0 s1) (certRangeOkReal_trans s2 (certRangeOkReal_trans s3 s4))) (certRangeOkReal_trans (certRangeOkReal_trans s5 s6) (certRangeOkReal_trans s7 (certRangeOkReal_trans s8 s9)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s10 s11) (certRangeOkReal_trans s12 (certRangeOkReal_trans s13 s14))) (certRangeOkReal_trans (certRangeOkReal_trans s15 (certRangeOkReal_trans s16 s17)) (certRangeOkReal_trans s18 (certRangeOkReal_trans s19 s20))))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s21 s22) (certRangeOkReal_trans s23 (certRangeOkReal_trans s24 s25))) (certRangeOkReal_trans (certRangeOkReal_trans s26 s27) (certRangeOkReal_trans s28 (certRangeOkReal_trans s29 s30)))) (certRangeOkReal_trans (certRangeOkReal_trans (certRangeOkReal_trans s31 s32) (certRangeOkReal_trans s33 (certRangeOkReal_trans s34 s35))) (certRangeOkReal_trans (certRangeOkReal_trans s36 (certRangeOkReal_trans s37 s38)) (certRangeOkReal_trans s39 (certRangeOkReal_trans s40 s41))))))

theorem certRangeOkReal_4 {i : Nat} (hlo : 1680 ≤ i) (hhi : i < 2100) :
    dagNodeOkReal dagOpReal dagBytesReal i = true :=
  dagNodeOkReal_of_certRangeOkReal shard_4 hlo hhi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert4
