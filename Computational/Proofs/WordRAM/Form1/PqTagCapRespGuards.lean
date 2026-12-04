/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqCodecFits  -- proof-setup: allow-public-import

/-!
# List-length predicate and `wordsFor` helpers (`PqTagCapRespGuards`)

Untrusted, proofs only. Provides `ListsLe` and `wordsFor_mul_le` / `wordsFor_le_one`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqTagCapRespGuards

open _root_.MainSecurity (wordsFor)
open _root_.ReductionDsl (Ty pqAtomicSig)

theorem wordsFor_mul_le {w : Nat} (hw : 0 < w) (L : Nat) : wordsFor w L * w ≤ L + w := by
  simp only [wordsFor, show w ≠ 0 by omega, ite_false]
  have := Nat.div_mul_le_self (L + w - 1) w
  omega

theorem wordsFor_le_one {w L : Nat} (hw : 0 < w) (hL : L ≤ w) : wordsFor w L ≤ 1 := by
  simp only [wordsFor, show w ≠ 0 by omega, ite_false]
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hw).mpr (by omega))

/-- Every `.list` node inside the value has length `≤ L`. -/
@[expose] def ListsLe (L : Nat) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ | .tbl _, _ => True
  | .opt _, Option.none => True
  | .opt t, Option.some a => ListsLe L t a
  | .prod t u, v => ListsLe L t v.1 ∧ ListsLe L u v.2
  | .sum t _, Sum.inl a => ListsLe L t a
  | .sum _ u, Sum.inr b => ListsLe L u b
  | .list t, l => l.length ≤ L ∧ ∀ x ∈ l, ListsLe L t x

end Computational.Proofs.WordRAM.Form1.PqTagCapRespGuards
