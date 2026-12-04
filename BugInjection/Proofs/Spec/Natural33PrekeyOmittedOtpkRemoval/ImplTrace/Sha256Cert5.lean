/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.Sha256CertDefs -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Certified `keepOpkSha256Bucket` Slice 5 (Buckets `53..63`, 32 Rows)
-/

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.Sha256Cert5

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.Sha256CertDefs (koShaRangeOk)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

theorem ko_sha256_range5_ok : koShaRangeOk 53 11 = true := by
  rfl_kernel

end

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.Sha256Cert5
