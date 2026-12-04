/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.NatRangeUnfold  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs  -- proof-setup: allow-public-import

/-!
# `NatRange` walks of the kind-split KeyInd programs (pilot)

Untrusted. Closes the `NatRange` obligation `(aComp w (pqOpHooks cap) (genIfHooks … cap B_A)
env prog).2` for the kind-split KeyInd atomic programs under plain word-width hypotheses, by
`natr_unfold` followed by leaf arithmetic.
-/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.AtomicLift (aiSigDdh embedVar mapSamp mapSampCast tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (sig1KeyKindInitC)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Shp aComp aExpr)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB genIfHooks genIfHooks_ansShp genIfHooks_smpShp ofB)
open Computational.Proofs.WordRAM.Compile.NatRangePq (isLenOp lenShp pqOpHooks pqOpHooks_opIo pqOpHooks_opShp)
open ReductionDsl (pqSigAndDdhIface)
open SignalPqxdh (QueryBudget Setup)
open SignalPqxdh.Costed (PB)

namespace Computational.Proofs.WordRAM.Compile.NatRangeKeyInd

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAtomicOps pqKeyIndCodec pqSigAndDdhIface PB)

theorem mapSampCast_sigDdh {Γ : List (_root_.ReductionDsl.Ty _root_.ReductionDsl.pqAtomicSig)}
    (s : _root_.SignalPqxdh.LegacyCosted.PSamp) :
    mapSampCast (Γ := Γ) tlSigDdhKeyInd s = mapSamp aiSigDdh s := rfl

end Computational.Proofs.WordRAM.Compile.NatRangeKeyInd
