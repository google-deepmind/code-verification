/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`DrReceiveSemNF` and the stage defs in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
-- proof-setup: allow-public-import (`DrRecvTailReachNF` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindDrRecvSem
import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group

/-!
# Closing the DR receive semantics (P3b-3, `#66` Track B)

`drReceiveSemNF_closed` discharges the `DrReceiveSemNF` hypothesis (`hRecv`) of the receive-tail
Reach facts. It feeds `drReceiveSemNF_of` the landed consume stage `drRecvConsumeSemNF` (H-B), so
only the two outstanding helper stages remain as named arguments:

* `hCS : DrRecvChainSetupSemNF …` (H-A ChainSetup);
* `hSp : DrSpqrRecvSemNF …` (H-C SpqrRecv).

`drRecvTailReachNF_closed` is the receive tail at the P6 instance (`cap := 2 ^ 17`, the answer
predicate of `KindStepSem`), with the same two arguments.

**Fully closed.** `drReceiveSemNF_full` (generic `w`, `hw`, `A`) and `drRecvTailReachNF_full`
(P6 instance) take no stage arguments: they plug in `drRecvChainSetupSemNF` (H-A) and
`drSpqrRecvSemNF` (H-C), which are both unconditional and generic in the answer predicate.

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (DrReceiveSemNF
  DrRecvChainSetupSemNF DrSpqrRecvSemNF)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindDrRecvSem (drReceiveSemNF_of
  drRecvChainSetupSemNF drRecvConsumeSemNF drSpqrRecvSemNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (DrRecvTailReachNF
  drRecvTailReachNF)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

/-- **`DrReceiveSemNF`** with the consume stage discharged (`drRecvConsumeSemNF`); the
ChainSetup and SpqrRecv stages are the remaining named arguments. -/
theorem drReceiveSemNF_closed {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (hCS : DrRecvChainSetupSemNF S ℓ Pt MP w hw A) (hSp : DrSpqrRecvSemNF S ℓ Pt MP w hw A) :
    DrReceiveSemNF S ℓ Pt MP w hw A :=
  drReceiveSemNF_of hCS drRecvConsumeSemNF hSp

/-- **Receive tail at the P6 instance** (`cap := 2 ^ 17`), from the two outstanding stages. -/
theorem drRecvTailReachNF_closed [Inhabited Pt] [Zero Pt] {w : ℕ} {hWin : RAMWordWindow w}
    (hCS : DrRecvChainSetupSemNF S ℓ Pt MP w (hwPos hWin)
      (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)))
    (hSp : DrSpqrRecvSemNF S ℓ Pt MP w (hwPos hWin)
      (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))) :
    DrRecvTailReachNF S ℓ Pt MP w hWin (2 ^ 17) :=
  drRecvTailReachNF (drReceiveSemNF_closed hCS hSp)

/-- **`DrReceiveSemNF`, fully closed** (`hRecv`): all three stages discharged, for every word
size and answer predicate. -/
theorem drReceiveSemNF_full {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)} :
    DrReceiveSemNF S ℓ Pt MP w hw A :=
  drReceiveSemNF_closed (drRecvChainSetupSemNF S ℓ Pt MP w hw A)
    (drSpqrRecvSemNF S ℓ Pt MP w hw A)

/-- **Receive tail at the P6 instance** (`cap := 2 ^ 17`), fully closed. -/
theorem drRecvTailReachNF_full [Inhabited Pt] [Zero Pt] {w : ℕ} {hWin : RAMWordWindow w} :
    DrRecvTailReachNF S ℓ Pt MP w hWin (2 ^ 17) :=
  drRecvTailReachNF drReceiveSemNF_full

section Witness

open CryptoGames.RFC7748 (X25519Pt)

/-- `drRecvTailReachNF_closed` instantiates at the `#66` headline point type `X25519Pt`. -/
example (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hWin : RAMWordWindow w)
    (hCS : DrRecvChainSetupSemNF S ℓ X25519Pt MP w (hwPos hWin)
      (compKindAnsPred S ℓ X25519Pt MP w (hwPos hWin) (2 ^ 17)))
    (hSp : DrSpqrRecvSemNF S ℓ X25519Pt MP w (hwPos hWin)
      (compKindAnsPred S ℓ X25519Pt MP w (hwPos hWin) (2 ^ 17))) :
    DrRecvTailReachNF S ℓ X25519Pt MP w hWin (2 ^ 17) :=
  drRecvTailReachNF_closed hCS hSp

/-- `drRecvTailReachNF_full` instantiates at `X25519Pt`, with no hypotheses. -/
example (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hWin : RAMWordWindow w) :
    DrRecvTailReachNF S ℓ X25519Pt MP w hWin (2 ^ 17) :=
  drRecvTailReachNF_full

/-- Regime A (`w = 64`) instance of the fully closed `hRecv`. -/
example (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ X25519Pt) (hw : 0 < 64)
    (A : AnsPred (compKindIface S ℓ X25519Pt MP 64 hw)) :
    DrReceiveSemNF S ℓ X25519Pt MP 64 hw A :=
  drReceiveSemNF_full

/-- Regime B (`w = 192`, `ℓ = 999999`) instance of the fully closed `hRecv`. -/
example (S : Setup) (MP : ModelPrimArgs 999999 X25519Pt) (hw : 0 < 192)
    (A : AnsPred (compKindIface S 999999 X25519Pt MP 192 hw)) :
    DrReceiveSemNF S 999999 X25519Pt MP 192 hw A :=
  drReceiveSemNF_full

end Witness

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed
