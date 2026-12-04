/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.AbstractInSec  -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets  -- proof-setup: allow-public-import

/-!
# Headline Addressability Discharger for `stepCostBudget S b < 2 ^ 408` (`PqMFTightBudget`)

Untrusted, proofs only. Discharges `SignalPqxdh.Security.stepCostBudget S b < 2 ^ 408` from the
Lemma 1 headline hypotheses `RAMWordWindow w` (`64 ≤ w ≤ 192`) and
`RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO` with minimal imports (shared by `KeyInd` and
`Auth` tight `descBits` closers).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightBudget

open MainSecurity (RAMWordWindow RAMWidthOK linkOverhead ramQueryIOK ramTime ramTime0 ramTimeK)
open SignalPqxdh (Setup QueryBudget authMaxWireLen)
open SignalPqxdh.Security (stepCostBudget stepCostBudgetRAM stepCostBudgetSplitRAM)
open SignalPqxdh.Security.Abstract (pqxdhAddrBudget pqxdhTimeH)

/-- Light local copy of `PqT1TightHalts.stepCostBudget_eq_RAM`, kept private here to avoid
importing heavy `Form1` modules. -/
private theorem stepCostBudget_eq_RAM (S : Setup) (b : QueryBudget) :
    stepCostBudget S b = stepCostBudgetRAM S b := by
  unfold stepCostBudget stepCostBudgetRAM
    SignalPqxdh.Security.stepCostLead SignalPqxdh.Security.stepCostLeadExtra
  rfl

/-- Light local copy of `TargetRAMBudget.lt_two_pow_of_main_ramWidthOK`, kept private here to avoid
importing heavy `Form1` modules. -/
private theorem lt_two_pow_of_ramWidthOK {w T n : Nat} (hw : RAMWidthOK w T n) :
    T + n + 1 < 2 ^ w := by
  unfold RAMWidthOK at hw
  have h1 : (T + n + 1) * (w + 1) < 2 ^ (Nat.log 2 ((T + n + 1) * (w + 1)) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 ^ (Nat.log 2 ((T + n + 1) * (w + 1)) + 1) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by norm_num) hw
  have h3 : T + n + 1 ≤ (T + n + 1) * (w + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- Discharges `stepCostBudget S b < 2 ^ 408` (hence `bits (stepCostBudget S b) ≤ 408`) from the
Lemma 1 headline window and split-aware addressability hypotheses `RAMWordWindow w` and
`RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO`. -/
theorem stepCostBudget_lt_two_pow_408_of_headline
    {S : Setup} {b : QueryBudget} {w T_A nIO : Nat}
    (hW : RAMWordWindow w)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) :
    stepCostBudget S b < 2 ^ 408 := by
  rw [stepCostBudget_eq_RAM S b]
  have hlt := lt_two_pow_of_ramWidthOK hOK
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by norm_num) hW.2
  have hAddr : pqxdhAddrBudget S b T_A nIO < 2 ^ 188 := by omega
  let c := min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot))
  have hAddr_ge : 4 * (ramTimeK * c + ramQueryIOK * ((b.q_total + 1) * (nIO + 1)) + ramTime0) ≤
      pqxdhAddrBudget S b T_A nIO := by
    unfold pqxdhAddrBudget pqxdhTimeH ramTime
    dsimp only [c]
    omega
  have hQ_le : 4096 * (b.q_total + 1) ≤ pqxdhAddrBudget S b T_A nIO := by
    have h1 : (b.q_total + 1) * 1 ≤ (b.q_total + 1) * (nIO + 1) :=
      Nat.mul_le_mul_left _ (Nat.succ_pos nIO)
    unfold ramQueryIOK at hAddr_ge
    omega
  have hQ_lt : b.q_total + 1 < 2 ^ 176 := by omega
  have hC_lt : c < 2 ^ 170 := by
    unfold ramTimeK at hAddr_ge
    omega
  let L := Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot
  have hL_unif : 2 ^ 10 * L ≤ stepCostBudgetRAM S b := by
    unfold stepCostBudgetRAM
    have h1 : 2 ^ 10 * L ≤ 2 ^ 10 * (b.q_total + 1) * L := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    dsimp only [L] at h1 ⊢
    omega
  have hL_split : 2 ^ 10 * L ≤ stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    unfold stepCostBudgetSplitRAM
    have h1 : 2 ^ 10 * L ≤
        2 ^ 10 * (min b.q_on b.q_total + min (b.q_ro + b.q_roRoot) b.q_total + 1) * L := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    dsimp only [L] at h1 ⊢
    omega
  have hL_lt : L < 2 ^ 160 := by
    have hLc : 2 ^ 10 * L ≤ c := Nat.le_min.mpr ⟨hL_unif, hL_split⟩
    omega
  unfold stepCostBudgetRAM
  dsimp only
  have hMdh : min b.q_total S.N_dh ≤ b.q_total + 1 :=
    le_trans (Nat.min_le_left _ _) (Nat.le_succ _)
  have hMsess : min b.q_total S.N_sess_tot ≤ b.q_total + 1 :=
    le_trans (Nat.min_le_left _ _) (Nat.le_succ _)
  let P := 2 ^ 176 * 2 ^ 176
  have hQQ : (b.q_total + 1) * (b.q_total + 1) ≤ P :=
    Nat.mul_le_mul (le_of_lt hQ_lt) (le_of_lt hQ_lt)
  have hQL : (b.q_total + 1) * L ≤ P :=
    Nat.mul_le_mul (le_of_lt hQ_lt)
      (le_trans (le_of_lt hL_lt) (Nat.pow_le_pow_right (by decide) (by decide)))
  have hLead : 2 ^ 16 + 64 * ((authMaxWireLen : Nat) - 32) ≤ 2 ^ 20 := by
    unfold authMaxWireLen; decide
  have hT1 : (2 ^ 16 + 64 * ((authMaxWireLen : Nat) - 32)) * (b.q_total + 1) * (b.q_total + 1) ≤
      2 ^ 20 * P := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul hLead hQQ
  have hT2 : 2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) ≤
      2 ^ 16 * P := by
    have hsum : min b.q_total S.N_dh + min b.q_total S.N_sess_tot ≤ 2 * (b.q_total + 1) := by omega
    calc 2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot)
        ≤ 2 ^ 15 * (b.q_total + 1) * (2 * (b.q_total + 1)) := Nat.mul_le_mul_left _ hsum
      _ = 2 ^ 16 * ((b.q_total + 1) * (b.q_total + 1)) := by ring
      _ ≤ 2 ^ 16 * P := Nat.mul_le_mul_left _ hQQ
  have hT3 : 2 ^ 10 * (b.q_total + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) ≤
      2 ^ 10 * P := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hQL
  have hT4 : 2 ^ 11 * (min b.q_total S.N_dh) ^ 2 ≤ 2 ^ 11 * P := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul hMdh hMdh) hQQ)
  have hT5 : 2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot ≤ 2 ^ 8 * P := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul hMdh hMsess) hQQ)
  have hSum :
      (2 ^ 16 + 64 * ((authMaxWireLen : Nat) - 32)) * (b.q_total + 1) * (b.q_total + 1) +
        2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) +
        2 ^ 10 * (b.q_total + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
        2 ^ 11 * (min b.q_total S.N_dh) ^ 2 +
        2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot ≤
      2 ^ 20 * P + 2 ^ 16 * P + 2 ^ 10 * P + 2 ^ 11 * P + 2 ^ 8 * P :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hT1 hT2) hT3) hT4) hT5
  refine lt_of_le_of_lt hSum ?_
  have hPowLt : ∀ {a k m d : Nat}, a + k + m < d → 2 ^ a * (2 ^ k * 2 ^ m) < 2 ^ d := by
    intro a k m d h
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  calc 2 ^ 20 * P + 2 ^ 16 * P + 2 ^ 10 * P + 2 ^ 11 * P + 2 ^ 8 * P
      = (2 ^ 20 + 2 ^ 16 + 2 ^ 10 + 2 ^ 11 + 2 ^ 8) * P := by ring
    _ ≤ 2 ^ 21 * P := Nat.mul_le_mul_right _ (by decide)
    _ < 2 ^ 408 := hPowLt (by decide)

end Computational.Proofs.WordRAM.Compile.PqMFTightBudget
