/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealCertDefs -- proof-setup: allow-public-import
meta import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagCertMacro

/-! # SPQR V1 `ownKeys` Kernel Certificates Shard 8 (`k ∈ {17}`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert8

open scoped Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagCertMacro
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCertDefs
  (ownKeyOrExtra ownKeyRange ownKeyRange_trans ownKey_of_range)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

cert_range_shard ok_17 : ownKeyRange 17 , ownKeyRange_trans , 0 , 17 , 1

theorem ownKey_fast_17 {i : Nat} (hi : i < 17) : ownKeyOrExtra 17 i = true := ownKey_of_range ok_17 hi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert8
