/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM

/-!
# Macro Tables from Typed Operation Tables (`RAMMacroTable`)

**Not trusted (moved out of `Specifications/`, D-14b).** No headline theorem depends on
this module; it was moved verbatim during the `ReductionDsl` retirement and is kept for the
existing proofs that use it.

**Checked by Lean.** Legacy macro-table helper (`RAMMacros.ofTable`); see
`Computational/docs/TRUSTED_BASE.md`.

Derives a word-RAM macro table (`RAMMacros`, `OracleWordRAM`) from a typed operation table: a
type of operations `Op`, an id encoding `enc : Op → Nat` with partial inverse `dec`, per-operation
domain and codomain types `D o` / `C o` with trusted `BitCodec`s, a probabilistic semantics
`f o : D o → ProbComp (C o)` and a cost `cost o`.

Macro `id` decodes its operation with `dec`, prefix-decodes its argument from the input bits with
`BitCodec (D o)` (any trailing bits are ignored), runs `f o`, and returns the `BitCodec (C o)`
encoding of the result. An unknown id or an undecodable argument yields `none` (the RAM faults).
Unknown ids cost 0. `enc` is not used by the semantics; it is part of the table so that statements
can name the id of each operation (`RAMMacros.ofTable` is intended for `dec ∘ enc = some`).
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity
open OracleComp OracleSpec

/-- The macro table induced by a typed operation table (see the module docstring). -/
def RAMMacros.ofTable {Op : Type} (_enc : Op → Nat) (dec : Nat → Option Op) (D C : Op → Type)
    [∀ o, BitCodec (D o)] [∀ o, BitCodec (C o)] (f : (o : Op) → D o → ProbComp (C o))
    (cost : Op → Nat) : RAMMacros where
  run id bits :=
    match dec id with
    | Option.none => pure Option.none
    | Option.some o =>
        match BitCodec.decode (α := D o) bits with
        | Option.none => pure Option.none
        | Option.some (x, _) => (Option.some ∘ BitCodec.encode) <$> f o x
  cost id :=
    match dec id with
    | Option.none => 0
    | Option.some o => cost o

end MainSecurity
