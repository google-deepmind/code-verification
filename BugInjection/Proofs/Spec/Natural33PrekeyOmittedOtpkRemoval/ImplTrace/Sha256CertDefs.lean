/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.DefsI0

/-!
# Shared SHA-256 Row Checker for `keepOpkSha256Bucket` Certification

Defines `koShaRowCertOk` (checking a recorded `(stNat, blkNat, outNat)` triple against
`CompHooks0Guard.sha256CompressTabled`, which is publicly proven equal to `sha256Compress`)
and `koShaRangeOk` for certifying contiguous ranges of `keepOpkSha256Bucket` across six
low-memory `rfl_kernel` slices (`Sha256Cert0..5`, each `≤ 34` rows).
-/

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.Sha256CertDefs

open DY.Libsignal.Refinement (shaStateBytes shaStateOfBytes)
open DY.Libsignal.Composed.Refinement (leBytes)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (sha256CompressTabled)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.DefsI0 (keepOpkSha256Bucket)

public section
set_option autoImplicit false

/-- Check one recorded `(stNat, blkNat, outNat)` row against `sha256CompressTabled`. -/
@[expose] def koShaRowCertOk (r : Nat × Nat × Nat) : Bool :=
  shaStateBytes
    (sha256CompressTabled (shaStateOfBytes (leBytes 32 r.1)) (leBytes 64 r.2.1)) ==
    leBytes 32 r.2.2

/-- Check every row in buckets `[lo, lo + len)` of `keepOpkSha256Bucket`. -/
@[expose] def koShaRangeOk (lo len : Nat) : Bool :=
  (List.range len).all fun i => (keepOpkSha256Bucket (lo + i)).all koShaRowCertOk

theorem koShaBucket_ok_of_range {lo len b : Nat}
    (h : koShaRangeOk lo len = true) (hlo : lo ≤ b) (hhi : b < lo + len) :
    (keepOpkSha256Bucket b).all koShaRowCertOk = true := by
  unfold koShaRangeOk at h
  have hi : b - lo < len := by omega
  have hall := List.all_eq_true.mp h (b - lo) (List.mem_range.mpr hi)
  rwa [show lo + (b - lo) = b by omega] at hall

end

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.Sha256CertDefs
