/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted -- proof-setup: allow-public-import simHaltedT appears in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase -- proof-setup: allow-public-import dfHaltedT appears in exported signatures

/-!
# `HonestSerLe`: honest-list serialization invariant for the #51/#52 outer sims

Every honest entry `(w, c)` in `ssHonest` stores a wire `w` at least as long as the
serialized ciphertext bytes of `c` (`send` conses `(toWireAtomicE c, c)`, and `toWire` appends
8 bytes to `c.ser`).  This is the extra reach conjunct needed to bound honest-matched challenger
queries by `sessQueryMaxF8 ℓ n`.
-/

public section

set_option autoImplicit false

open ReductionDsl (B Ty fig8CtT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simBaseT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe

variable {ℓ : ℕ} {Pt : Type}

/-- Each honest entry `(w, c)` satisfies `|c.ser| ≤ |w|`. -/
@[expose] def HonestSerLe
    (hon : (Ty.list (.prod (B (ℓ := ℓ) (Pt := Pt) 32) (fig8CtT (ℓ := ℓ) (Pt := Pt)))).denote) :
    Prop :=
  ∀ wc ∈ hon, wc.2.2.2.1.1.length ≤ wc.1.length

/-- `HonestSerLe` on the `ssHonest` field of a `simBaseT` state. -/
@[expose] def HonestSerLeBase (b : (simBaseT ℓ Pt).denote) : Prop := HonestSerLe (ℓ := ℓ) (Pt := Pt) b.2.2.2.2.1

/-- `HonestSerLe` on a #51 (`simFig8`) halted state. -/
@[expose] def HonestSerLeF8 (s : (simHaltedT ℓ Pt).denote) : Prop := HonestSerLeBase (ℓ := ℓ) (Pt := Pt) s.1.1

/-- `HonestSerLe` on a #52 (`simDeliverForge`) halted state. -/
@[expose] def HonestSerLeDF (s : (dfHaltedT ℓ Pt).denote) : Prop := HonestSerLeBase (ℓ := ℓ) (Pt := Pt) s.1.1.1

theorem honestSerLe_nil : HonestSerLe (ℓ := ℓ) (Pt := Pt) [] := by
  intro _ h; nomatch h

theorem honestSerLe_cons {hon : (Ty.list (.prod (B (ℓ := ℓ) (Pt := Pt) 32) (fig8CtT (ℓ := ℓ) (Pt := Pt)))).denote}
    {wc : (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))).denote}
    (h : wc.2.2.2.1.1.length ≤ wc.1.length) (hh : HonestSerLe hon) : HonestSerLe (wc :: hon) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hh x hx

/-- Same, for a membership witness. -/
theorem honestSerLe_mem {hon : (Ty.list (.prod (B (ℓ := ℓ) (Pt := Pt) 32) (fig8CtT (ℓ := ℓ) (Pt := Pt)))).denote}
    (hh : HonestSerLe hon) {wc : (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))).denote}
    (hmem : wc ∈ hon) {w : List (BitVec 8)} (hw : wc.1 = w) : wc.2.2.2.1.1.length ≤ w.length := hw ▸ hh wc hmem

end Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe
