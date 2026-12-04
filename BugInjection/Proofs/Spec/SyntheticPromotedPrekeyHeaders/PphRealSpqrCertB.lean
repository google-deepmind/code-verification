/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealSpqrDefs
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Certified Row-1 SPQR Second Send Step (`PromotedPrekeyHeadersCli`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders

@[expose] public section

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay (dagBytes)

private theorem pph_spqr_send2_beq :
    (spqrSendRow1Fast pphSpqrSt1 [] == some (pphSpqrSt2, pphSpqrK2, dagBytes 24)) = true := by
  rfl_kernel

theorem pph_spqr_send2_eq :
    spqrSendRow1Fast pphSpqrSt1 [] = some (pphSpqrSt2, pphSpqrK2, dagBytes 24) :=
  beq_iff_eq.mp pph_spqr_send2_beq

end

end Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders
