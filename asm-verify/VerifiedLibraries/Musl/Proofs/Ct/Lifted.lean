/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Ct.Defs
public import ProofLib.Arm64.CT
import ProofLib.Arm64.V5.CtLift
import VerifiedLibraries.Musl.Generated.MemsetV4
import VerifiedLibraries.Musl.Generated.MemcpyV4

/-!
# Certified Constant-Time Lifting Checks for Musl/Zig `memset` & `memcpy` (`VerifiedLibraries.Musl.Proofs.Ct.Lifted`)

- **Layer / Role**: Untrusted library CT proof certificates (`VerifiedLibraries.Musl`, `Role::Proof`).
- **Purpose**: Kernel-checked (`by decide +kernel`) constant-time lifting certificates for:
  1. Pure-ISA `ProofLib.Arm64.CT.checkCtAuto` on musl 1.2.5 AArch64 assembly `memsetWords`
     (65 words, including `MRS DCZID_EL0` + `DC ZVA` — plus a negative soundness witness catching
     musl's real `c == 0` `CCMP`/`DC ZVA` branch when `x1` is secret) and `memcpyWords` (99 words,
     plus a negative witness rejecting secret `n`).
  2. V5 Tier-1 `ProofLib.Arm64.V5.checkV4FnCt` on `compiler_rt.fastMemset` (`memset_l2`, 66 words,
     proving CT even with secret fill byte `c` and rejecting secret `dst` / `n`) and
     `compiler_rt.memcpyFast` (`memcpy_l2`, 62 words, proving CT with secret memory contents and
     rejecting secret `n`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Ct

open ProofLib.Arm64.CT
open ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Generated.MemsetV4
open VerifiedLibraries.Musl.Generated.MemcpyV4

/-! ## 1. Pure-ISA `checkCtAuto` Certificates for Musl 1.2.5 `memset` & `memcpy` -/

public section

/-- Musl 1.2.5 AArch64 `memset` (`65` words, including `DC ZVA` / `MRS DCZID_EL0`) passes pure-ISA
    constant-time verification under `FEAT_DIT` when `(dst, c, n)` = `(x0, x1, x2)` are public. -/
theorem musl_memsetWords_ct_check :
    checkCtAuto (.armFeatDit .callerEnabled) memsetWords 0
      (AbsState.mkEntry [0, 1, 2]) = true := by
  decide +kernel

/-- Negative soundness witness: musl 1.2.5 `memset` is rejected when the fill byte `c` (`x1`) is
    secret, catching musl's `c == 0` `CCMP`/`DC ZVA` branch. -/
theorem musl_memsetWords_secret_byte_rejected :
    checkCtAuto (.armFeatDit .callerEnabled) memsetWords 0
      (AbsState.mkEntry [0, 2]) = false := by
  decide +kernel

/-- Musl 1.2.5 AArch64 `memcpy` (`99` words) passes pure-ISA constant-time verification under
    `FEAT_DIT` when `(dst, src, n)` = `(x0, x1, x2)` are public (source and destination contents
    remain secret). -/
theorem musl_memcpyWords_ct_check :
    checkCtAuto (.armFeatDit .callerEnabled) memcpyWords 0
      (AbsState.mkEntry [0, 1, 2]) = true := by
  decide +kernel

/-- Negative soundness witness: musl 1.2.5 `memcpy` is rejected when length `n` (`x2`) is secret. -/
theorem musl_memcpyWords_secret_len_rejected :
    checkCtAuto (.armFeatDit .callerEnabled) memcpyWords 0
      (AbsState.mkEntry [0, 1]) = false := by
  decide +kernel

end

/-! ## 2. V5 `checkV4FnCt` Positive & Negative Witnesses (`compiler_rt` `memset_l2` & `memcpy_l2`) -/

/-- `compiler_rt.fastMemset` (`memset_l2`, 66 words) is constant-time even when fill byte `c` is
    secret (`[true, false, true]`), because it has no `c == 0` branch. -/
private theorem compiler_rt_memset_l2_ct_check :
    checkV4FnCt memset_l2 [true, false, true] true = true := by
  decide +kernel

/-- Negative witness: `compiler_rt.fastMemset` is rejected when `dst` is secret. -/
private theorem compiler_rt_memset_l2_secret_dst_rejected :
    checkV4FnCt memset_l2 [false, false, true] true = false := by
  decide +kernel

/-- Negative witness: `compiler_rt.fastMemset` is rejected when `n` is secret. -/
private theorem compiler_rt_memset_l2_secret_len_rejected :
    checkV4FnCt memset_l2 [true, false, false] true = false := by
  decide +kernel

/-- `compiler_rt.memcpyFast` (`memcpy_l2`, 62 words) is constant-time when `(dst, src, n)` are
    public (`[true, true, true]`) and buffer contents are secret. -/
private theorem compiler_rt_memcpy_l2_ct_check :
    checkV4FnCt memcpy_l2 [true, true, true] true = true := by
  decide +kernel

/-- Negative witness: `compiler_rt.memcpyFast` is rejected when `n` is secret. -/
private theorem compiler_rt_memcpy_l2_secret_len_rejected :
    checkV4FnCt memcpy_l2 [true, true, false] true = false := by
  decide +kernel

end VerifiedLibraries.Musl.Ct
