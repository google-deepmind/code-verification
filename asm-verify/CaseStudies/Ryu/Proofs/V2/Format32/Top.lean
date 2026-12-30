/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format32.Join
import CaseStudies.Ryu.Proofs.V2.Format32.Pretty
import CaseStudies.Ryu.Proofs.V2.Format32.Step4Common
import CaseStudies.Ryu.Proofs.V2.Format32.Step4General
import CaseStudies.Ryu.Proofs.V2.Format32.Step3Entry

/-!
# Top-Level `ryu::pretty::format32` Proof & Interface (`CaseStudies.Ryu.Proofs.Format32.Top`)

- **Role:** `Role::Proof` (untrusted).
- **Exports:**
  - `format32_atom_ok`: `AbiCallOk` for `format32Atom` (`ryu::pretty::format32`) over abstract
    `pl : LinkPlacement`, `RyuMemmoveIface`, and `Format32Placement pl`.
  - `format32_sym_ok`: `@[fn_spec "_RNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format32"]`.
  - `ryuFormat32Iface`: existential `RyuFormat32Iface` consumed by `ryu_format_f32`.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- End-to-end `AbiCallOk` theorem for `ryu::pretty::format32` (`format32Atom`). -/
theorem format32_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (hpl : Format32Placement pl := by exact {})
    (x : BitVec 32) (buf0 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr format32AtomId)
      (Format32Ctx onExit pl mm) (format32Spec x buf0) := by
  have hpretty := format32_pretty_ok onExit pl mm hpl
  have hcom := format32_step4_common_ok onExit pl mm hpretty
  have hgen := format32_step4_general_ok onExit pl mm hpretty
  exact format32_atom_ok_of_step4 onExit pl mm hcom hgen x buf0

#derive_fn_specs sym "_RNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format32"
  from format32_atom_ok as format32_sym_ok

/-- Existential `RyuFormat32Iface` for `ryu::pretty::format32` at `pl.symAddr`. -/
@[expose] def ryuFormat32Iface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (hpl : Format32Placement pl := by exact {}) :
    RyuFormat32Iface onExit (pl.symAddr "_RNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format32") where
  Ctx := Format32Ctx onExit pl mm
  fmt32_ok := fun x buf0 => by
    rw [hpl.sym_format32]
    exact format32_atom_ok onExit pl mm hpl x buf0

end CaseStudies.Ryu.Proofs.V2

end
