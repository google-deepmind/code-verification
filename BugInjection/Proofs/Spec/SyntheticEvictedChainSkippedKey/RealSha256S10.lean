/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Kdf
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsShaRows -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Certified FIPS 180-4 SHA-256 Shard 10 for `EvictedChainSkippedKeyCli`

Certifies all 30 rows (30 uncached against `CompHooks0Guard.sha256CompressTabled`)
in `evictedSha256Bucket` buckets `12, 17, 30, 57`, keeping each `rfl_kernel`
chunk to at most 15 uncached compressions.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S10

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoVerification.LibsignalSpqrV1 (sha256Compress)
open DY.Libsignal.Composed.Refinement (leBytes)
open DY.Libsignal.Refinement (shaStateBytes shaStateOfBytes)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (
  sha256CompressTabled sha256CompressTabled_eq_spqr
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsShaRows (evictedSha256Bucket)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

private def rowCertOk (r : Nat × Nat × Nat) : Bool :=
  shaStateBytes (sha256CompressTabled (shaStateOfBytes (leBytes 32 r.1)) (leBytes 64 r.2.1)) ==
    leBytes 32 r.2.2

private theorem bucket_12_cert : (evictedSha256Bucket 12).all rowCertOk = true := by
  rfl_kernel

theorem bucket_12_ok {r : Nat × Nat × Nat} (hmem : r ∈ evictedSha256Bucket 12) :
    shaStateBytes (sha256Compress (shaStateOfBytes (leBytes 32 r.1)) (leBytes 64 r.2.1)) =
      leBytes 32 r.2.2 := by
  have h := List.all_eq_true.mp bucket_12_cert r hmem
  unfold rowCertOk at h
  rw [← sha256CompressTabled_eq_spqr]
  exact beq_iff_eq.mp h

private theorem bucket_17_cert : (evictedSha256Bucket 17).all rowCertOk = true := by
  rfl_kernel

theorem bucket_17_ok {r : Nat × Nat × Nat} (hmem : r ∈ evictedSha256Bucket 17) :
    shaStateBytes (sha256Compress (shaStateOfBytes (leBytes 32 r.1)) (leBytes 64 r.2.1)) =
      leBytes 32 r.2.2 := by
  have h := List.all_eq_true.mp bucket_17_cert r hmem
  unfold rowCertOk at h
  rw [← sha256CompressTabled_eq_spqr]
  exact beq_iff_eq.mp h

private theorem bucket_30_cert : (evictedSha256Bucket 30).all rowCertOk = true := by
  rfl_kernel

theorem bucket_30_ok {r : Nat × Nat × Nat} (hmem : r ∈ evictedSha256Bucket 30) :
    shaStateBytes (sha256Compress (shaStateOfBytes (leBytes 32 r.1)) (leBytes 64 r.2.1)) =
      leBytes 32 r.2.2 := by
  have h := List.all_eq_true.mp bucket_30_cert r hmem
  unfold rowCertOk at h
  rw [← sha256CompressTabled_eq_spqr]
  exact beq_iff_eq.mp h

private theorem bucket_57_cert : (evictedSha256Bucket 57).all rowCertOk = true := by
  rfl_kernel

theorem bucket_57_ok {r : Nat × Nat × Nat} (hmem : r ∈ evictedSha256Bucket 57) :
    shaStateBytes (sha256Compress (shaStateOfBytes (leBytes 32 r.1)) (leBytes 64 r.2.1)) =
      leBytes 32 r.2.2 := by
  have h := List.all_eq_true.mp bucket_57_cert r hmem
  unfold rowCertOk at h
  rw [← sha256CompressTabled_eq_spqr]
  exact beq_iff_eq.mp h

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S10
