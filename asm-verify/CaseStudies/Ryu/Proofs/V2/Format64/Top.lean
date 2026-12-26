/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.V2.Format64.Join
import CaseStudies.Ryu.Proofs.V2.Format64.Pretty
import CaseStudies.Ryu.Proofs.V2.Format64.Step4Common
import CaseStudies.Ryu.Proofs.V2.Format64.Step4General
import CaseStudies.Ryu.Proofs.V2.Format64.Step3Entry

/-!
# Top-Level `ryu::pretty::format64` Proof & Interface (`CaseStudies.Ryu.Proofs.Format64.Top`)

- **Role:** `Role::Proof` (untrusted).
- **Exports:**
  - `format64_atom_ok`: `AbiCallOk` for `format64Atom` (`ryu::pretty::format64`) over abstract
    `pl : LinkPlacement`, `RyuMemmoveIface`, `RyuWriteMantissaIface`, and `Format64Placement pl`.
  - `format64_sym_ok`: `@[fn_spec "_RNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format64"]`.
  - `ryuFormat64Iface`: existential `RyuFormat64Iface` consumed by `ryu_format_f64`.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- End-to-end `AbiCallOk` theorem for `ryu::pretty::format64` (`format64Atom`). -/
theorem format64_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (hpl : Format64Placement pl := by exact {})
    (x : BitVec 64) (buf0 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr format64AtomId)
      (Format64Ctx onExit pl mm wm) (format64Spec x buf0) := by
  have hpretty := format64_pretty_ok onExit pl mm wm hpl
  have hcom := format64_step4_common_ok onExit pl mm wm hpretty
  have hgen := format64_step4_general_ok onExit pl mm wm hpretty
  exact format64_atom_ok_of_step4 onExit pl mm wm hcom hgen x buf0

#derive_fn_specs sym "_RNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format64"
  from format64_atom_ok as format64_sym_ok

/-- Existential `RyuFormat64Iface` for `ryu::pretty::format64` at `pl.symAddr`. -/
@[expose] def ryuFormat64Iface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mm : RyuMemmoveIface onExit (pl.symAddr "memmove"))
    (wm : RyuWriteMantissaIface onExit (pl.atomAddr writeMantissaLongAtomId))
    (hpl : Format64Placement pl := by exact {}) :
    RyuFormat64Iface onExit (pl.symAddr "_RNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format64") where
  Ctx := Format64Ctx onExit pl mm wm
  fmt64_ok := fun x buf0 => by
    rw [hpl.sym_format64]
    exact format64_atom_ok onExit pl mm wm hpl x buf0

end CaseStudies.Ryu.Proofs.V2

end
