/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`SpqrQryOK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Spqr

/-!
# Sharp `.spqrNegotiateInit` `SpqrQryOK` Witness at `compKindQueryCode17`

Untrusted, proof-side only (`std3` axioms, zero raises). Thin re-export of
`HaltedKindV2Spqr.spqrQryOK_negInit_xq17_sharp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCode17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK)

/-- Sharp `.spqrNegotiateInit` `SpqrQryOK` at `compKindQueryCode17` with `BqNeg = 600,000,000`. -/
theorem spqrQryOK_negInit_xq17_sharp (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    SpqrQryOK S ℓ w Pt MP hWin (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) .spqrNegotiateInit 6100000 600000000 :=
  HaltedKindV2Spqr.spqrQryOK_negInit_xq17_sharp S ℓ w Pt MP hWin

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness
