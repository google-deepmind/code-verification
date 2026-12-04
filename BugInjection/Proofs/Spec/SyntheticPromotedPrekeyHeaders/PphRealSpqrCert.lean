/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagDefs
import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealSpqrCertA
import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealSpqrCertB
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Certified Concrete Real SPQR Row-1 (`cl1 = 64, cl2 = 0`) Outputs (`PromotedPrekeyHeadersCli`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders

@[expose] public section

open scoped LibsignalBinary.Proofs.Common.RflKernel
open DY.Libsignal.Composed.Refinement (spqrKeyBytes)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits (mlkemSeed1)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (spqrInitFast spqrChainKeyFast)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay (dagBytes ev1)

theorem pph_spqr_row1_cert :
    (forceListBV8 (spqrInitFast (dagBytes 86) [0x00#8]) fun st0 =>
     match spqrSendRow1Fast st0 mlkemSeed1 with
     | none => false
     | some (st1, _k1, m1) =>
       forceListBV8 st1 fun st1 =>
       match spqrSendRow1Fast st1 [] with
       | none => false
       | some (_st2, k2, m2) =>
         (ev1.coins.take 64 == mlkemSeed1) &&
         spqrKeyBytes (spqrChainKeyFast (dagBytes 86) [0x00#8] [0x01#8, 0x00#8, 0x00#8, 0x00#8]) == dagBytes 21 &&
         m1 == dagBytes 22 &&
         spqrKeyBytes k2 == dagBytes 23 &&
         m2 == dagBytes 24 &&
         spqrKeyBytes (spqrChainKeyFast (dagBytes 86) [0x00#8] [0x02#8, 0x00#8, 0x00#8, 0x00#8]) == dagBytes 23) = true := by
  simp only [forceListBV8_eq]
  rw [pph_spqr_st0_eq, pph_spqr_send1_eq]
  dsimp only
  rw [pph_spqr_send2_eq]
  dsimp only
  rfl_kernel

end

end Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders
