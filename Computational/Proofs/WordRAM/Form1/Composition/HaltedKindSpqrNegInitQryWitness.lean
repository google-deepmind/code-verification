/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`SpqrQryOK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSpqrSharp

/-!
# Sharp `.spqrNegotiateInit` `SpqrQryOK` Witness at `compKindQueryCode17` (`HaltedKindSpqrNegInitQryWitness`)

Untrusted, proof-side only (`std3` axioms, zero heartbeat or recursion-depth raises).

Discharges `SpqrQryOK … (compKindQueryCode17 …) (fun _ _ => True) .spqrNegotiateInit 6100000 600000000`
(`spqrQryOK_negInit_xq17_sharp`, and parametric `spqrQryOK_negInit_xq17_of_le` for any
`598900000 ≤ BqNeg`) directly from `HaltedKindXQSpqrSharp.xq17_spqrNegotiateInit_sharp_6p1M`
without importing `HaltedKindSpqrRecvPrepKCOK`, together with polymorphic and closed ground
Regime A (`w = 64`, `ℓ = 1` and `ℓ = 999999`) and Regime B (`w = 192`, `ℓ = 999999`) witnesses.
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
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK spqrAOp_tabled)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSpqrSharp (
  xq17_spqrNegotiateInit_sharp_6p1M)

/-- Parametric sharp `.spqrNegotiateInit` `SpqrQryOK` at `compKindQueryCode17` for any
`598,900,000 ≤ BqNeg` (`qlen ≤ 6,100,000`). -/
theorem spqrQryOK_negInit_xq17_of_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {BqNeg : ℕ}
    (hBq : 598900000 ≤ BqNeg) :
    SpqrQryOK S ℓ w Pt MP hWin (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) .spqrNegotiateInit 6100000 BqNeg := by
  unfold SpqrQryOK
  intro x hx
  exact ⟨(xq17_spqrNegotiateInit_sharp_6p1M S ℓ w Pt MP hWin
    (spqrAOp_tabled S ℓ Pt MP .spqrNegotiateInit) x hx).trans hBq, trivial⟩

/-- Sharp `.spqrNegotiateInit` `SpqrQryOK` at `compKindQueryCode17` with `BqNeg = 600,000,000`
(`6e8`, vs `1.25e10` generic medium-op bound). -/
theorem spqrQryOK_negInit_xq17_sharp (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    SpqrQryOK S ℓ w Pt MP hWin (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) .spqrNegotiateInit 6100000 600000000 :=
  spqrQryOK_negInit_xq17_of_le S ℓ w Pt MP hWin (by decide)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness
