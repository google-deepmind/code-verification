/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`SpqrRecvKCOKStmt` in exported signature)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindSpqr

/-!
# Main `SpqrRecvKCOKStmt` Export (`HaltedKindSpqrRecvGlueMain`, `#66` H3)

Untrusted, proofs only. Thin re-export of `AutoCompHaltedKindSpqr.spqrRecvKCOK`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvGlueMain

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrRecvKCOKStmt)

/-- `SpqrRecvKCOKStmt` certificate for `spqrRecvComp`. -/
theorem spqrRecvKCOK (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop) :
    SpqrRecvKCOKStmt S ℓ w cap Pt MP hWin qc Q_dom :=
  AutoCompHaltedKindSpqr.spqrRecvKCOK S ℓ w cap Pt MP hWin qc Q_dom

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvGlueMain
