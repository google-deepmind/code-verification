/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Spec.Natural39SignalMessageVersionLowNibbleMask.Blobs
public import BugInjection.Proofs.Spec.NaturalRealCommon.SpqrCert23209Real

/-!
Isolated kernel-reduction certificates equating the pre-elaborated N39 leak blobs
(`leakCk1Fast`, `leakSpqr1Fast`) to the symbolic 23209 SPQR values (`cksA1_23209`, `spqrA1_23209`).
Isolating these two `rfl_kernel` equalities keeps `N39SignalMessageVersionLowNibbleMask.Nodes`
well below the 16 GiB per-module RSS budget.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.NodesLeakCert

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.Blobs
  (leakCk1Fast leakSpqr1Fast)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
  (cksA1_23209 spqrA1_23209)

theorem leakCk1Fast_eq_cksA1 : leakCk1Fast = cksA1_23209 :=
  eq_of_beq (by rfl_kernel)

theorem leakSpqr1Fast_eq_spqrA1 : leakSpqr1Fast = spqrA1_23209 :=
  eq_of_beq (by rfl_kernel)

end Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.NodesLeakCert
