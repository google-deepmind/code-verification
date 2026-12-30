/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.ALaCarte.Ordering
import DyLeanLemmas.DY.Actions.Random

/-!
# Ordering Lemmas for Concrete `tRnd` Diffie-Hellman Canonicalization

Isolates the 4 concrete `DY.Bytes` ordering facts used to match `DY.DiffieHellman.dh` terms in
`Table.Cli` against the canonical `tDh` nodes in `CliDefs`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.Table.Chunk07

open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd tDhPk tDh)

private theorem le_tRnd {a b sz : Nat} (h : a ≤ b) : tRnd a sz ≤ tRnd b sz := by
  unfold tRnd DY.Random.Random.pack
  have h1 := DY.Random.Random.toRepr_eq ({ timestamp := a, size := sz } : DY.Random.Random DY.Bytes)
  have h2 := DY.Random.Random.toRepr_eq ({ timestamp := b, size := sz } : DY.Random.Random DY.Bytes)
  refine (@DY.Bytes.le_pack_combine_empty 12 DY.Libsignal.Composed.SubF.internal _ (0 : Fin 12)
    (inferInstance : DY.BytesFunctor.Has DY.Random.Random) rfl
    ({ timestamp := a, size := sz } : DY.Random.Random DY.Bytes)
    ({ timestamp := b, size := sz } : DY.Random.Random DY.Bytes)
    (by show (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := a, size := sz } : DY.Random.Random DY.Bytes)).id =
          (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := b, size := sz } : DY.Random.Random DY.Bytes)).id
        rw [h1, h2])
    (by show (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := a, size := sz } : DY.Random.Random DY.Bytes)).as.toArray = #[]
        rw [h1])
    (by show (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := b, size := sz } : DY.Random.Random DY.Bytes)).as.toArray = #[]
        rw [h2])).mpr ?_
  have hcast : ∀ (t1 t2 : Nat)
      (hi : (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := t1, size := sz } : DY.Random.Random DY.Bytes)).id =
            (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := t2, size := sz } : DY.Random.Random DY.Bytes)).id),
      ((DY.ALaCarte.RepresentableOrd.ctorDataOrd (f := DY.Random.Random)
        (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := t2, size := sz } : DY.Random.Random DY.Bytes)).id).compare
        (hi ▸ (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := t1, size := sz } : DY.Random.Random DY.Bytes)).data)
        (DY.ALaCarte.Representable.toRepr (f := DY.Random.Random) ({ timestamp := t2, size := sz } : DY.Random.Random DY.Bytes)).data).isLE =
      ((Ord.lex (inferInstance : Ord Nat) (inferInstance : Ord Nat)).compare (t1, sz) (t2, sz)).isLE := by
    intro t1 t2 hi
    simp only [DY.Random.Random.toRepr_eq] at hi ⊢
    exact congrArg Ordering.isLE (DY.Random.Random.ctorDataOrd_compare (t1, sz) (t2, sz))
  refine (hcast a b (by rw [h1, h2])).trans ?_
  simp only [compareLex, compareOn, compare, compareOfLessAndEq]
  split
  · rfl
  · split
    · simp only [Nat.lt_irrefl, ↓reduceIte]; rfl
    · omega

private theorem le_0_10 : tRnd 0 32 ≤ tRnd 10 32 := le_tRnd (by decide)
private theorem le_5_22 : tRnd 5 32 ≤ tRnd 22 32 := le_tRnd (by decide)
private theorem le_10_22 : tRnd 10 32 ≤ tRnd 22 32 := le_tRnd (by decide)
private theorem le_10_24 : tRnd 10 32 ≤ tRnd 24 32 := le_tRnd (by decide)

private theorem dh_of_le {a b : DY.Bytes} (h : b ≤ a) :
    DY.DiffieHellman.dh (DY.DiffieHellman.dhPk a) b = tDh (tDhPk a) b := by
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.dhPk, tDh, tDhPk,
    DY.BytesView.view_pack, h, ↓reduceIte]

theorem dh_10_0 :
    DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 10 32)) (tRnd 0 32) =
      tDh (tDhPk (tRnd 10 32)) (tRnd 0 32) :=
  dh_of_le le_0_10

theorem dh_5_22 :
    DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 5 32)) (tRnd 22 32) =
      tDh (tDhPk (tRnd 22 32)) (tRnd 5 32) := by
  rw [DY.DiffieHellman.dh_commutes]; exact dh_of_le le_5_22

theorem dh_10_22 :
    DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 10 32)) (tRnd 22 32) =
      tDh (tDhPk (tRnd 22 32)) (tRnd 10 32) := by
  rw [DY.DiffieHellman.dh_commutes]; exact dh_of_le le_10_22

theorem dh_10_24 :
    DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 10 32)) (tRnd 24 32) =
      tDh (tDhPk (tRnd 24 32)) (tRnd 10 32) := by
  rw [DY.DiffieHellman.dh_commutes]; exact dh_of_le le_10_24

end Symbolic.Proofs.Tests.CliNonvacuity.Table.Chunk07
