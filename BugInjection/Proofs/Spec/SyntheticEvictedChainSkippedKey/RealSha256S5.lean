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
# Certified FIPS 180-4 SHA-256 Shard 5 for `EvictedChainSkippedKeyCli`

Certifies all 29 rows (29 uncached against `CompHooks0Guard.sha256CompressTabled`)
in `evictedSha256Bucket` buckets `5, 21, 46`, keeping each `rfl_kernel`
chunk to at most 15 uncached compressions.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S5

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

private theorem all_of_take_drop {α : Type} {p : α → Bool} {xs : List α} (n : Nat)
    (h1 : (xs.take n).all p = true) (h2 : (xs.drop n).all p = true) :
    xs.all p = true := by
  rw [← List.take_append_drop n xs, List.all_append, h1, h2]
  rfl

private theorem bucket_5_lo_cert :
    ((evictedSha256Bucket 5).take 9).all rowCertOk = true := by
  rfl_kernel

private theorem bucket_5_hi_cert :
    ((evictedSha256Bucket 5).drop 9).all rowCertOk = true := by
  rfl_kernel

private theorem bucket_5_cert : (evictedSha256Bucket 5).all rowCertOk = true :=
  all_of_take_drop 9 bucket_5_lo_cert bucket_5_hi_cert

theorem bucket_5_ok {r : Nat × Nat × Nat} (hmem : r ∈ evictedSha256Bucket 5) :
    shaStateBytes (sha256Compress (shaStateOfBytes (leBytes 32 r.1)) (leBytes 64 r.2.1)) =
      leBytes 32 r.2.2 := by
  have h := List.all_eq_true.mp bucket_5_cert r hmem
  unfold rowCertOk at h
  rw [← sha256CompressTabled_eq_spqr]
  exact beq_iff_eq.mp h

private theorem bucket_21_cert : (evictedSha256Bucket 21).all rowCertOk = true := by
  rfl_kernel

theorem bucket_21_ok {r : Nat × Nat × Nat} (hmem : r ∈ evictedSha256Bucket 21) :
    shaStateBytes (sha256Compress (shaStateOfBytes (leBytes 32 r.1)) (leBytes 64 r.2.1)) =
      leBytes 32 r.2.2 := by
  have h := List.all_eq_true.mp bucket_21_cert r hmem
  unfold rowCertOk at h
  rw [← sha256CompressTabled_eq_spqr]
  exact beq_iff_eq.mp h

private theorem bucket_46_cert : (evictedSha256Bucket 46).all rowCertOk = true := by
  rfl_kernel

theorem bucket_46_ok {r : Nat × Nat × Nat} (hmem : r ∈ evictedSha256Bucket 46) :
    shaStateBytes (sha256Compress (shaStateOfBytes (leBytes 32 r.1)) (leBytes 64 r.2.1)) =
      leBytes 32 r.2.2 := by
  have h := List.all_eq_true.mp bucket_46_cert r hmem
  unfold rowCertOk at h
  rw [← sha256CompressTabled_eq_spqr]
  exact beq_iff_eq.mp h

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealSha256S5
