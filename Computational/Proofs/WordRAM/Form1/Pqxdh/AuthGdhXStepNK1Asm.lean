/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhClosedD  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthGdhDX

/-!
# `AuTGdhXStepN` Discharged (`AuthGdhXStepNK1Asm`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Discharges `AuthGdhClosedD.AuTGdhXStepN` directly via the reflective `#dxhybC` + `#capswalk`
evaluator in `AutoPqAuthGdhDX`.
-/

public section

set_option autoImplicit false

open _root_.SignalPqxdh (QueryBudget Setup)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhClosedD (AuTGdhXStepN)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach (hw0_of_side)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore (unboundedAuthSide_toNoWireMax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhXStepNK1Asm

/-- **`AuTGdhXStepN` holds** (PQXDH `#5` / `#16`): discharged via `AutoPqAuthGdhDX`. -/
theorem auTGdhXStepN_holds (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : AuTGdhXStepN S b hs :=
  fun hw64 {_ _ _ t} _ _ hsum hk0 _ ht _ hP =>
    AutoPqAuthGdhDX.auTGdh_handle_exactX_le S b hw64 hs.1.2
      (hw0_of_side (unboundedAuthSide_toNoWireMax hs)) hs.2.2.1 (by omega) hP t ht
      (fun h0 => by have := hk0 h0; omega)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhXStepNK1Asm
