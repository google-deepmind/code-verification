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
# Certified Row-1 SPQR Init and First Send Step (`PromotedPrekeyHeadersCli`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders

@[expose] public section

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits (mlkemSeed1)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (spqrInitFast)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay (dagBytes)

private theorem pph_spqr_st0_beq :
    (spqrInitFast (dagBytes 86) [0x00#8] == pphSpqrSt0) = true := by
  rfl_kernel

theorem pph_spqr_st0_eq :
    spqrInitFast (dagBytes 86) [0x00#8] = pphSpqrSt0 :=
  beq_iff_eq.mp pph_spqr_st0_beq

private theorem pph_spqr_send1_beq :
    (spqrSendRow1Fast pphSpqrSt0 mlkemSeed1 == some (pphSpqrSt1, pphSpqrK1, dagBytes 22)) = true := by
  rfl_kernel

theorem pph_spqr_send1_eq :
    spqrSendRow1Fast pphSpqrSt0 mlkemSeed1 = some (pphSpqrSt1, pphSpqrK1, dagBytes 22) :=
  beq_iff_eq.mp pph_spqr_send1_beq

end

end Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders
