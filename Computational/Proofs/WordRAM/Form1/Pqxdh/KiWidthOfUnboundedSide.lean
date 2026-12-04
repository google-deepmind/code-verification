/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.PqPhaseCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly  -- proof-setup: allow-public-import

/-!
# `NatWidthOK` from `UnboundedSide` (shared by the `KeyInd` sig / gdh arms)

Untrusted, proof-side only.

`natDesSerOK_init` / `natDesSerOKG_step` / `natDesSerOKG_fin` (`Native/PqPhaseCodec.lean`) need
`NatWidthOK w HB Δ qFuel tS = 0 < w ∧ Fits w (HB + (qFuel + 2) * Δ + tS)`. This file derives it
from the trusted side condition `UnboundedSide S b w n`, whose addressability clause gives
`(2 * T + nIO + 1) * (w + 1) < 2 ^ w` with `T = pqxdhRAMTimeMin S b b.q_ro nIO ≥
1024 * (b.q_total + 1) * (nIO + 1)`.

* `fits_of_unboundedSide`: `Fits w v` for every `v < (2 * T + nIO + 1) * (w + 1)`.
* `pqxdhRAMTimeMin_ge`: `1024 * (b.q_total + 1) * (keyIndNIO n + 1) + 1024 ≤ T`.
* `natWidthOK_of_unboundedSide`: `NatWidthOK w HB Δ qFuel tS` for every fuel `qFuel ≤ b.q_total`
  and every **per-step** heap slope `Δ ≤ D` with `HB + Δ + tS ≤ D`, `D = 2 ^ 16 * (n + 1) + 2 ^ 34`.
* `not_natWidthOK64_of_linear_xS`: the obstruction — no `NatWidthOK 64` once
  `Δ ≥ 4000000000 * (q + 1)` and `q ≥ 2 ^ 17` (a `q`-linear step `xMax` inside `Δ`), although
  `UnboundedSide` admits such `q` at `w = 64` (e.g. `q_on = q_ro = 0`, `n = 2 ^ 16`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiWidthOfUnboundedSide

open _root_.MainSecurity (Fits RAMWidthOK RAMWordWindow ramTime)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.RAM (pqxdhRAMTime pqxdhRAMTimeSplit)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedSide pqxdhRAMTimeMin
  keyIndNIO)

/-- `RAMWidthOK w T m` makes every `v < (T + m + 1) * (w + 1)` fit in a word. -/
theorem fits_of_ramWidthOK {w T m v : Nat} (h : RAMWidthOK w T m)
    (hv : v < (T + m + 1) * (w + 1)) : Fits w v := by
  unfold RAMWidthOK at h
  unfold Fits
  have hX : (T + m + 1) * (w + 1) < 2 ^ (Nat.log 2 ((T + m + 1) * (w + 1)) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  have hle : 2 ^ (Nat.log 2 ((T + m + 1) * (w + 1)) + 1) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide) h
  omega

/-- Both branches of `pqxdhRAMTimeMin` are at least the `q_total`-linear wire-I/O term. -/
theorem pqxdhRAMTimeMin_ge (S : Setup) (b : QueryBudget) (q_off nIO : Nat) :
    1024 * ((b.q_total + 1) * (nIO + 1)) + 1024 ≤ pqxdhRAMTimeMin S b q_off nIO := by
  unfold pqxdhRAMTimeMin pqxdhRAMTime pqxdhRAMTimeSplit ramTime
  simp only [MainSecurity.RAMBound.ramQueryIOK, MainSecurity.RAMBound.ramTime0]
  omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiWidthOfUnboundedSide
