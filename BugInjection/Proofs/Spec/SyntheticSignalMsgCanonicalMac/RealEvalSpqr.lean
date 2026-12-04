/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalSpqr1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalSpqr3 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalSpqr4 -- proof-setup: allow-public-import

/-!
# Kernel-Checked Real SPQR V1 & Non-Canonical MAC Mismatch Evaluations (`SignalMsgCanonicalMacCli`)

Aggregates `RealEvalSpqr1` (Calls 0–2 & MAC mismatches), `RealEvalSpqr3` (Call 3), and
`RealEvalSpqr4` (Call 4 & `ownKeys`) so each ML-KEM-768 reduction builds in its own module well
under the 16 GiB per-module memory budget.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalSpqr

public section

export Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalSpqr1 (
  call2_mac_mismatches call4_mac_mismatches ownKeyA0Bytes ownKeyA1Bytes ownKeyB1Bytes ownKeyB2Bytes
  spqrStA0Bytes spqrStA1Bytes spqrStA2Bytes spqrStB0Bytes spqrStB1Bytes spqrStB2Bytes
  spqr_call1_facts spqr_call2_facts spqr_init_facts
)
export Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalSpqr3 (spqr_call3_facts)
export Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalSpqr4 (
  call4_ownKeys_facts spqr_call4_facts
)

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalSpqr
