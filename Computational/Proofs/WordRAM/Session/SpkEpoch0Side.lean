/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM  -- proof-setup: allow-public-import sessionRAMTimeMax, RAMWidthOK, and Fits appear in the exported side-condition statements
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Session/SpkEpoch0Side`

**Not trusted.** Side conditions for ledger leaf #25 (`epoch0Red`):

* `e0_hnW_of_widthOK`: the word-fit premise `Fits w (16 * w * (n + 2 ^ 20))` consumed by
  `SpkEpoch0InjArm.e0IjArm_cert` follows from the leaf premise
  `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n` (no new cap: `sessionRAMTimeMax` already
  contains `ramTimeK * 2 ^ 24 * (q + 3)` and `ramQueryIOK * (n + 1)`).
* Regime A (`w = 64, n = 2 ^ 20`) and Regime B (`w = 192, ℓ = 999999, n = 2 ^ 130`, no
  `n ≤ ramWireMax`) witnesses showing that the leaf premises `(hℓ, hq32, hW)` of
  `SpkEpoch0SimReach.epoch0Red_tightRuntime_of_certs` are jointly satisfiable.
-/

public section

set_option autoImplicit false

open CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open MainSecurity (Fits RAMWidthOK)

namespace Computational.Proofs.WordRAM.Session.SpkEpoch0Side

/-- `RAMWidthOK w T n` gives `(T + n + 1) * (w + 1) < 2 ^ w`. -/
theorem mul_lt_pow_of_ramWidthOK {w T n : ℕ} (hW : RAMWidthOK w T n) :
    (T + n + 1) * (w + 1) < 2 ^ w := by
  unfold RAMWidthOK at hW
  exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _)
    (Nat.pow_le_pow_right (by norm_num) hW)

/-- Converse direction, used for the regime witnesses. -/
theorem ramWidthOK_of_mul_lt_pow {w T n : ℕ} (h : (T + n + 1) * (w + 1) < 2 ^ w) :
    RAMWidthOK w T n := by
  unfold RAMWidthOK
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) h)

/-- `ratchetFsAdapterBudgetN` contains `2 ^ 24 * (qR + 1) ≥ 2 ^ 24`. -/
theorem fsAd_ge (qR qep : ℕ) : 16777216 ≤ CryptoVerification.E2E.ratchetFsAdapterBudgetN qR qep := by
  unfold CryptoVerification.E2E.ratchetFsAdapterBudgetN
  have h : 2 ^ 24 * 1 ≤ 2 ^ 24 * (qR + 1) := Nat.mul_le_mul_left _ (by omega)
  have h' : (2:ℕ) ^ 24 * 1 = 16777216 := by norm_num
  rw [h'] at h
  exact h.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

/-- `sessionRAMTimeMax` dominates `2 ^ 40 + 1024 * n` (via its `ratchetFsAdapterBudgetN` summand
and the per-wire-bit I/O term). -/
theorem sessionRAMTimeMax_ge (ℓ qep q n : ℕ) :
    1099511627776 + 1024 * n ≤ sessionRAMTimeMax ℓ qep q n := by
  unfold sessionRAMTimeMax MainSecurity.RAMBound.ramTime
  have hK : MainSecurity.RAMBound.ramTimeK = 65536 := by
    unfold MainSecurity.RAMBound.ramTimeK; norm_num
  have hQ : MainSecurity.RAMBound.ramQueryIOK = 1024 := rfl
  rw [hK, hQ]
  have hF := fsAd_ge (q + 2) (qep + 1)
  have h1 : n + 1 ≤ (q + 2 + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hS : CryptoVerification.E2E.ratchetFsAdapterBudgetN (q + 2) (qep + 1) ≤
      CryptoVerification.E2E.ratchetCostBudgetN (q + 2) (qep + 1) +
        CryptoVerification.E2E.ratchetFsAdapterBudgetN (q + 2) (qep + 1) +
        CryptoVerification.E2E.fsRatchetCostBudgetN (q + 2) (qep + 1) +
        CryptoVerification.E2E.spkHopBudgetN q qep ℓ + CryptoVerification.E2E.spkLeakRedUBudgetN q :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      (Nat.le_add_right _ _)))
  omega

private theorem aux_wire (T n : ℕ) (hT : 1099511627776 + 1024 * n ≤ T) :
    16 * (n + 2 ^ 20) ≤ 2 * T + n + 1 := by
  have : (16:ℕ) * (n + 2 ^ 20) = 16 * n + 16777216 := by ring
  rw [this]; omega

/-- **Leaf side condition (i)**: the leaf premise `RAMWidthOK` implies the word fit `hnW` of
`e0IjArm_cert`. `hℓ` and `hq32` are not needed (kept to match the leaf premise list). -/
theorem e0_hnW_of_widthOK {w ℓ qep q n : ℕ} (_hℓ : ℓ < 10 ^ 6)
    (_hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (16 * w * (n + 2 ^ 20)) := by
  have hm := mul_lt_pow_of_ramWidthOK hW
  have hT := sessionRAMTimeMax_ge ℓ qep q n
  have hle : 16 * (n + 2 ^ 20) ≤ 2 * sessionRAMTimeMax ℓ qep q n + n + 1 :=
    aux_wire _ n hT
  have : 16 * w * (n + 2 ^ 20) ≤ (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) := by
    calc 16 * w * (n + 2 ^ 20) = w * (16 * (n + 2 ^ 20)) := by ring
      _ ≤ (w + 1) * (2 * sessionRAMTimeMax ℓ qep q n + n + 1) :=
          Nat.mul_le_mul (Nat.le_succ w) hle
      _ = _ := Nat.mul_comm _ _
  exact lt_of_le_of_lt this hm

/-! ## Regime A / Regime B non-vacuity witnesses for the leaf premises `(hℓ, hq32, hW)` -/

/-- **Regime A** (`w = 64, ℓ = 999999, n = 2 ^ 20, q = 100, qep = 105`): the leaf premises hold. -/
theorem e0_leafPremises_regimeA :
    (999999 : ℕ) < 10 ^ 6 ∧ 2 * (100 + 1) + 25002 < 2 ^ 32 ∧
      RAMWidthOK 64 (2 * sessionRAMTimeMax 999999 105 100 (2 ^ 20)) (2 ^ 20) :=
  ⟨by decide, by decide, ramWidthOK_of_mul_lt_pow (by decide)⟩

/-- **Regime B** (`w = 192, ℓ = 999999, n = 2 ^ 130, q = 2 ^ 30, qep = 2 ^ 30 + 5`; `n` far
above `ramWireMax`): the leaf premises hold. -/
theorem e0_leafPremises_regimeB :
    (999999 : ℕ) < 10 ^ 6 ∧ 2 * (2 ^ 30 + 1) + 25002 < 2 ^ 32 ∧
      RAMWidthOK 192 (2 * sessionRAMTimeMax 999999 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 130)) (2 ^ 130) :=
  ⟨by decide, by decide, ramWidthOK_of_mul_lt_pow (by decide)⟩

end Computational.Proofs.WordRAM.Session.SpkEpoch0Side
