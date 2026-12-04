/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`GsTransWF` in the exported definition)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef
-- proof-setup: allow-public-import (`drvTy` / `sessHTy` in the exported definition)
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim

/-!
# `KindGsInv`: the reach-side `gs.trans` invariant (definition only, #66 GENERIC-KOK B′)

Untrusted, definition only; kept light so that `HaltedKindReachInst` can import it (it imports
neither `HaltedKindReachInst` nor anything downstream of it). Every live instance's atomic game
state (`insts` slot `d.2.2.2.2.2 : Option gs`, as in `KindReachSem` clause 2) satisfies
`GsTransWF ℓ`. Preservation over init / handle is proved in `HaltedKindGsInv` (DR step arm, P3)
and `HaltedKindGsInvHandle` (init, ki / fs arms, P4a).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef

open _root_.SignalPqxdh (Setup)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef (GsTransWF)

/-- **Reach-side `gs.trans` invariant**: every instance's game state satisfies `GsTransWF ℓ`. -/
@[expose] def KindGsInv (S : Setup) (ℓ : ℕ) {Pt : Type}
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) : Prop :=
  ∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2, GsTransWF ℓ gs

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef
