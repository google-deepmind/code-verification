/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
meta import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagCertMacro

/-! # Real-Primitive Per-Node DAG Certificate Shard 35 (`6540 ≤ id < 6720`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert35

open scoped Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagCertMacro
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagOpReal dagBytesReal certRangeOkReal certRangeOkReal_trans dagNodeOkReal_of_certRangeOkReal)

public section

set_option autoImplicit false

cert_range_shard shard_35 : certRangeOkReal , certRangeOkReal_trans , 6540 , 6720 , 10

theorem certRangeOkReal_35 {i : Nat} (hlo : 6540 ≤ i) (hhi : i < 6720) :
    dagNodeOkReal dagOpReal dagBytesReal i = true :=
  dagNodeOkReal_of_certRangeOkReal shard_35 hlo hhi

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealCert35
