/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Ct.Defs
public import VerifiedLibraries.Musl.Proofs.Ct.MemsetDelta
public import VerifiedLibraries.Musl.Proofs.Ct.MemsetSmall
public import VerifiedLibraries.Musl.Proofs.Ct.Memset
public import VerifiedLibraries.Musl.Proofs.Ct.MemcpyDelta
public import VerifiedLibraries.Musl.Proofs.Ct.MemcpySmall
public import VerifiedLibraries.Musl.Proofs.Ct.Memcpy
public import VerifiedLibraries.Musl.Proofs.Ct.MemmoveDelta
public import VerifiedLibraries.Musl.Proofs.Ct.MemmoveSmall
public import VerifiedLibraries.Musl.Proofs.Ct.Memmove

/-!
# Constant-Time Musl/Zig Memory Operations Umbrella (`VerifiedLibraries.Musl.Proofs.Ct.Top`)

Re-exports position-independent strict-`FEAT_DIT` (`ReachesEffAt` / `ctTraceOwn` / `ctCodeCtx`)
constant-time contracts, deterministic trace deltas, PC-bound/alignment lemmas, and zero-relocation
`CodeAtomLoaded` transport bridges for:
- `memset` (`memsetWords`, 65 words = 260 B; small prefix `memsetSmallWords`, 32 words = 128 B):
  `memset_reachesEff_ct`, `memsetZero_reachesEff_ct`, `memset_any_reachesEff_ct`,
  `memsetZero_ge160_to_ret_reachesEff_ct`, `memsetSmall_reachesEff_ct`, `memset{,Zero}_ct_ok`,
  `memset{,Zero}CtDelta`, `memsetZeroGe160PreRetDelta`;
- `memcpy` (`memcpyWords`, 99 words = 396 B; prefixes `memcpySmallWords` 64 words, `memcpyLe32Words`
  35 words): `memcpy_ptsTo_reachesEff_ct`, `memcpy_ro_reachesEff_ct`, `memcpy_reachesEff_ct`,
  `memcpySmall_{ptsTo,ro,}_reachesEff_ct`, `memcpyLe32_{ptsTo,}_reachesEff_ct`, `memcpy_ct_ok`,
  `memcpyCtDelta`;
- `memmove` (`memmoveWords`, 95 words = 380 B; prefix `memmoveSmallWords`, 49 words = 196 B):
  `memmove_ptsTo_reachesEff_ct`, `memmove_ro_reachesEff_ct`, `memmove_reachesEff_ct`,
  `memmove_small_{ptsTo,ro,}_reachesEff_ct`, `memmove_lt16_{ptsTo,}_reachesEff_ct`,
  `memmove_ct_ok`, `memmoveCtDelta`.
-/
