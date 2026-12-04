/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXStep
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhN0Bound
meta import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhN0Bound

/-!
# `canonAuTGdhR` fits premises from the side condition (`AuthGdhFitsSide`)

Untrusted, proof-side only.

Derives the width premises of `auTGdh_fitsStep_of` / `auTGdh_fitsFin_of` (`hL`, `hbFits`, `hioFits`
and `Fits w (N + auTGdhD S b + 1)` at `N = auTGdhN0 S b q_cap + k * auTGdhD S b`) from
`AuthGdhSideNoWireMax S b w n`, `q_cap ≤ authNIO n` and the per-kind step count
`k ≤ authKindCounts b 0 + authKindCounts b 1`. No wire cap `n ≤ ramWireMax` is used.

* `auTGdhD_eq`: the exact per-step level growth `auTGdhD S b = 223 + 162 * log₂ K_cap`.
* `auTGdh_timeMin_lb`: two lower bounds on the side-condition RAM time.
* `auTGdh_fits_core`: the arithmetic core, abstract in linear bounds on `N0` and `D`.
* `auTGdhSide_regimeA` / `auTGdhSide_regimeB`: satisfiability witnesses at `w = 64, n = 2 ^ 20` and
  `w = 192, n = 2 ^ 130`.
-/

public section

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhFitsSide

open _root_.ReductionDsl (Expr Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Security (authKindCounts stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.MainSecurity (Fits RAMWidthOK ramTime ramTimeK ramQueryIOK ramTime0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (compDelta exprDelta isNatLit?)
open Computational.Proofs.WordRAM.Compile.Interface (opFitsK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (AuthGdhSideNoWireMax auTGdhSetupSum
  auTGdhD auTGdhN0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1gArm_corrupt
  a1gArm_genOPK a1gArm_initPrin a1gArm_recv a1gArm_registerKey a1gArm_revealDh a1gArm_roQuery)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindHandleH
  a1gArm_genSPKH a1gArm_roRootQueryH a1gArm_sendH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhN0Bound (auTGdhN0_le compDelta_compRename)

/-! ## Exact per-step level growth `auTGdhD` -/

section DeltaD

private theorem cd_arm0 (F : AuthKindFuels) :
    compDelta (a1gArm_initPrin F) = 1 := by
  pq_gdh_unfold [compDelta, exprDelta, isNatLit?, Nat.mul_zero]

private theorem cd_arm1 (F : AuthKindFuels) :
    compDelta (a1gArm_corrupt F) = 0 := by
  pq_gdh_unfold [compDelta, exprDelta, isNatLit?, Nat.mul_zero]

private theorem cd_arm2 (F : AuthKindFuels) :
    compDelta (a1gArm_genSPKH F) = 2 := by
  pq_gdh_unfold [compDelta, exprDelta, isNatLit?, Nat.mul_zero]

private theorem cd_arm3 (F : AuthKindFuels) :
    compDelta (a1gArm_genOPK F) = 1 := by
  pq_gdh_unfold [compDelta, exprDelta, isNatLit?, Nat.mul_zero]

private theorem cd_arm4 (S : Setup) (F : AuthKindFuels) :
    compDelta (a1gArm_sendH S F true) = 8 := by
  pq_gdh_unfold [compDelta, exprDelta, isNatLit?, Nat.mul_zero]

private theorem cd_arm5 (S : Setup) (F : AuthKindFuels) :
    compDelta (a1gArm_sendH S F false) = 8 := by
  pq_gdh_unfold [compDelta, exprDelta, isNatLit?, Nat.mul_zero]

private theorem cd_arm6 (S : Setup) (F : AuthKindFuels) :
    compDelta (a1gArm_recv S F true) = 9 := by
  pq_gdh_unfold [compDelta, exprDelta, isNatLit?, Nat.mul_zero]

private theorem cd_arm7 (S : Setup) (F : AuthKindFuels) :
    compDelta (a1gArm_recv S F false) = 9 := by
  pq_gdh_unfold [compDelta, exprDelta, isNatLit?, Nat.mul_zero]

private theorem cd_arm8 (F : AuthKindFuels) :
    compDelta (a1gArm_roQuery F) = 54 * avlHeightCap F.K_cap + 15 := by
  pq_gdh_unfold [compDelta, exprDelta, isNatLit?, Nat.mul_zero]
  ring

private theorem cd_arm9 (F : AuthKindFuels) :
    compDelta (a1gArm_roRootQueryH F) = 27 * avlHeightCap F.K_cap + 6 := by
  pq_gdh_unfold [compDelta, exprDelta, isNatLit?, Nat.mul_zero]
  ring

private theorem cd_arm10 (F : AuthKindFuels) :
    compDelta (a1gArm_revealDh F) = 0 := by
  pq_gdh_unfold [compDelta, exprDelta, isNatLit?, Nat.mul_zero]

private theorem cd_arm11 (F : AuthKindFuels) :
    compDelta (a1gArm_registerKey F) = 2 := by
  pq_gdh_unfold [compDelta, exprDelta, isNatLit?, Nat.mul_zero]

private theorem cd_dispatch {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy)
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 :
    compDelta (dispatchAuthQ (out := out) qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) =
      exprDelta qE + (compDelta a1 + compDelta a2 + compDelta a3 + compDelta a4 + compDelta a5 +
        compDelta a6 + compDelta a7 + compDelta a8 + compDelta a9 + compDelta a10 + compDelta a11 +
        compDelta a12) := by
  simp only [dispatchAuthQ, compDelta, compDelta_compRename, _root_.ReductionDsl.Expr.v0, exprDelta]
  ring

private theorem cd_D (S : Setup) (b : QueryBudget) :
    auTGdhD S b =
      81 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap + 61 := by
  show compDelta (a1g2KindHandleH S b) = _
  simp only [a1g2KindHandleH]
  rw [cd_dispatch]
  simp only [cd_arm0, cd_arm1, cd_arm2, cd_arm3, cd_arm4 S, cd_arm5 S, cd_arm6 S, cd_arm7 S, cd_arm8, cd_arm9, cd_arm10, cd_arm11, exprDelta, _root_.ReductionDsl.Expr.v1]
  ring

/-- **Exact per-step growth:** `auTGdhD S b = 223 + 162 * log₂ (M_off + 2 * M_on + 1)`. -/
theorem auTGdhD_eq (S : Setup) (b : QueryBudget) :
    auTGdhD S b =
      223 + 162 * Nat.log 2 (authKindCounts b 1 +
        2 * authKindCounts b 0 + 1) := by
  rw [cd_D]
  simp only [avlHeightCap, _root_.ReductionDsl.bits, AuthKindFuels.ofBudget,
    authKindCounts]
  ring

end DeltaD

/-! ## Arithmetic core -/

private theorem ramTime_lb (c q n : ℕ) (hc : 2 ^ 16 ≤ c) :
    2 ^ 32 + 1024 * ((q + 1) * (n + 1)) ≤ ramTime c q n ∧ 2 ^ 16 * c ≤ ramTime c q n := by
  unfold ramTime ramTimeK ramQueryIOK ramTime0
  generalize (q + 1) * (n + 1) = R
  norm_num only at hc ⊢
  constructor <;> omega

private theorem lead_mul_ge (x : ℕ) :
    2 ^ 16 * ((x + 1) * (x + 1)) ≤
      (2 ^ 16 + 64 * (((_root_.SignalPqxdh.authMaxWireLen : ℕ+) : ℕ) - 32)) * (x + 1) * (x + 1) := by
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- Lower bounds on the RAM time `T` used by the side condition. -/
theorem auTGdh_timeMin_lb (S : Setup) (b : QueryBudget) (nIO : ℕ) :
    2 ^ 32 + 1024 * ((b.q_total + 1) * (nIO + 1)) ≤
        pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) nIO ∧
    2 ^ 29 * ((authKindCounts b 0 + authKindCounts b 1) *
      (Nat.log 2 (authKindCounts b 1 + 2 * authKindCounts b 0 + 1) + 5)) ≤
      pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) nIO := by
  have hF := lead_mul_ge b.q_total
  have hS := lead_mul_ge (min b.q_on b.q_total)
  set cF := stepCostBudgetRAM S b with hcF
  set cS := stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) with hcS
  have hcF1 : (2 ^ 16 + 64 * (((_root_.SignalPqxdh.authMaxWireLen : ℕ+) : ℕ) - 32)) *
      (b.q_total + 1) * (b.q_total + 1) ≤ cF := by
    rw [hcF]; unfold stepCostBudgetRAM; dsimp only; omega
  have hcS1 : (2 ^ 16 + 64 * (((_root_.SignalPqxdh.authMaxWireLen : ℕ+) : ℕ) - 32)) *
      (min b.q_on b.q_total + 1) * (min b.q_on b.q_total + 1) +
      2 ^ 13 * (min (b.q_ro + b.q_roRoot) b.q_total + min b.q_on b.q_total) *
        ((Nat.log 2 (min (b.q_ro + b.q_roRoot) b.q_total + 2 * min b.q_on b.q_total + 1) + 1) + 4)
      ≤ cS := by
    rw [hcS]; unfold stepCostBudgetSplitRAM; dsimp only; omega
  have hx1 : ∀ x : ℕ, 1 ≤ (x + 1) * (x + 1) := fun x => Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcF16 : 2 ^ 16 ≤ cF :=
    (Nat.le_mul_of_pos_right _ (hx1 b.q_total)).trans (hF.trans hcF1)
  have hcS16 : 2 ^ 16 ≤ cS :=
    (Nat.le_mul_of_pos_right _ (hx1 _)).trans (hS.trans (le_trans (Nat.le_add_right _ _) hcS1))
  have hTF := ramTime_lb cF b.q_total nIO hcF16
  have hTS := ramTime_lb cS b.q_total nIO hcS16
  have hmin : pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) nIO =
      min (ramTime cF b.q_total nIO) (ramTime cS b.q_total nIO) := rfl
  rw [hmin]
  refine ⟨le_min hTF.1 hTS.1, le_min ?_ ?_⟩
  · -- full budget: `M·(L+5) ≤ 8·(q+1)²`
    have hM0 : authKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
    have hM1 : authKindCounts b 1 ≤ b.q_total := Nat.min_le_right _ _
    have hL := Nat.log_le_self 2 (authKindCounts b 1 + 2 * authKindCounts b 0 + 1)
    have hP : (authKindCounts b 0 + authKindCounts b 1) *
        (Nat.log 2 (authKindCounts b 1 + 2 * authKindCounts b 0 + 1) + 5) ≤
        (2 * b.q_total) * (3 * b.q_total + 6) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hQ : (2 * b.q_total) * (3 * b.q_total + 6) ≤ 8 * ((b.q_total + 1) * (b.q_total + 1)) := by
      nlinarith
    calc _ ≤ 2 ^ 29 * (8 * ((b.q_total + 1) * (b.q_total + 1))) :=
          Nat.mul_le_mul_left _ (hP.trans hQ)
      _ = 2 ^ 16 * (2 ^ 16 * ((b.q_total + 1) * (b.q_total + 1))) := by ring
      _ ≤ 2 ^ 16 * cF := Nat.mul_le_mul_left _ (hF.trans hcF1)
      _ ≤ _ := hTF.2
  · -- split budget: the `2^13·(M_off+M_on)·(log+5)` term
    have hE : 2 ^ 29 * ((authKindCounts b 0 + authKindCounts b 1) *
        (Nat.log 2 (authKindCounts b 1 + 2 * authKindCounts b 0 + 1) + 5)) =
        2 ^ 16 * (2 ^ 13 * (min (b.q_ro + b.q_roRoot) b.q_total + min b.q_on b.q_total) *
          ((Nat.log 2 (min (b.q_ro + b.q_roRoot) b.q_total + 2 * min b.q_on b.q_total + 1) + 1)
            + 4)) := by
      simp only [authKindCounts]; ring
    rw [hE]
    exact (Nat.mul_le_mul_left _ (le_trans (Nat.le_add_left _ _) hcS1)).trans hTS.2

private theorem arith_hY {w qc nIO T R : ℕ} (hw : w ≤ 192) (hq : qc ≤ nIO)
    (hT : 4294967296 + 1024 * R ≤ T) (hR : nIO + 1 ≤ R) :
    16 * (16 * (w + 4000000 + 10 * (qc / 9) + 16) + 1) ≤ 2 * T + nIO + 1 := by
  have h9 : 9 * (qc / 9) ≤ qc := Nat.mul_div_le qc 9
  linarith

private theorem arith_b {qc nIO T R : ℕ} (hq : qc ≤ nIO)
    (hT : 4294967296 + 1024 * R ≤ T) (hR : nIO + 1 ≤ R) :
    9 * (4000000 + 10 * (qc / 9)) + 512 ≤ 72 * T := by
  have h9 : 9 * (qc / 9) ≤ qc := Nat.mul_div_le qc 9
  linarith

private theorem arith_N {N0 kD qc nIO T R qt AS Bq C M L P : ℕ}
    (hN0 : N0 ≤ 9000000000 + qc + 10 * (qc / 9) + AS + Bq + C)
    (hAS : AS ≤ 206158430208) (hBq : Bq ≤ 1048576 * (qt + 1)) (hC : C ≤ 10000000000)
    (hkD : kD ≤ 223 * M + 223 + 162 * P + 162 * L) (hLM : L ≤ 2 * M)
    (hT : 4294967296 + 1024 * R ≤ T) (hR1 : nIO + 1 ≤ R) (hR2 : 1048576 * (qt + 1) ≤ R)
    (hq : qc ≤ nIO) (hT2 : 536870912 * (P + 5 * M) ≤ T) :
    N0 + kD + 1 ≤ 72 * T := by
  have h9 : 9 * (qc / 9) ≤ qc := Nat.mul_div_le qc 9
  linarith

/-- Abstract fits core: from the side condition and linear/log bounds on `N0`, `D`. -/
theorem auTGdh_fits_core {S : Setup} {b : QueryBudget} {w n q_cap k N0 D A B C : ℕ}
    (hs : AuthGdhSideNoWireMax S b w n) (hq : q_cap ≤ authNIO n)
    (hk : k ≤ authKindCounts b 0 + authKindCounts b 1)
    (hD : D ≤ 223 + 162 * Nat.log 2 (authKindCounts b 1 + 2 * authKindCounts b 0 + 1))
    (hN0 : N0 ≤ 9000000000 + q_cap + 10 * (q_cap / 9) + A * auTGdhSetupSum S +
      B * (b.q_total + 1) + C)
    (hA : A ≤ 8) (hB : B ≤ 2 ^ 20) (hC : C ≤ 10 ^ 10) :
    q_cap / 9 ≤ 2 ^ 192 ∧
    Fits w (9 * (4000000 + 10 * (q_cap / 9)) + 512) ∧
    Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)) ∧
    Fits w (N0 + k * D + D + 1) := by
  obtain ⟨⟨hw1, hw2⟩, -, hS32, hok⟩ := hs
  obtain ⟨hT1, hT2⟩ := auTGdh_timeMin_lb S b (authNIO n)
  have hnIO : 2 ^ 20 ≤ authNIO n := le_max_right _ _
  have hSS : auTGdhSetupSum S ≤ 6 * 2 ^ 32 := by
    unfold auTGdhSetupSum; unfold SetupFits32 at hS32; omega
  have hAS : A * auTGdhSetupSum S ≤ 206158430208 :=
    (Nat.mul_le_mul hA hSS).trans (by norm_num)
  have hBq : B * (b.q_total + 1) ≤ 1048576 * (b.q_total + 1) :=
    Nat.mul_le_mul_right _ (hB.trans (by norm_num))
  have hC' : C ≤ 10000000000 := hC.trans (by norm_num)
  have hR1 : authNIO n + 1 ≤ (b.q_total + 1) * (authNIO n + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hR2 : 1048576 * (b.q_total + 1) ≤ (b.q_total + 1) * (authNIO n + 1) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ ((show (1048576:ℕ) ≤ 2 ^ 20 by norm_num).trans
      (hnIO.trans (Nat.le_succ _)))
  set M := authKindCounts b 0 + authKindCounts b 1 with hM
  set L := Nat.log 2 (authKindCounts b 1 + 2 * authKindCounts b 0 + 1) with hL
  have hLM : L ≤ 2 * M := by
    have h1 : L ≤ authKindCounts b 1 + 2 * authKindCounts b 0 :=
      Nat.le_of_lt_succ (Nat.log_lt_self 2 (Nat.succ_ne_zero _))
    rw [hM]; linarith
  have hkD : k * D + D ≤ 223 * M + 223 + 162 * (M * L) + 162 * L := by
    have h : k * D + D ≤ (M + 1) * (223 + 162 * L) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul (Nat.succ_le_succ hk) hD
    have hE1 : (M + 1) * (223 + 162 * L) = 223 * M + 223 + 162 * (M * L) + 162 * L := by ring
    rw [hE1] at h; exact h
  have hT2' : 536870912 * (M * L + 5 * M) ≤ pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n) := by
    have hE2 : 536870912 * (M * L + 5 * M) = 2 ^ 29 * (M * (L + 5)) := by ring
    rw [hE2]; exact hT2
  have hT1' : 4294967296 + 1024 * ((b.q_total + 1) * (authNIO n + 1)) ≤
      pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n) := by
    have h : (4294967296 : ℕ) = 2 ^ 32 := by norm_num
    rw [h]; exact hT1
  clear_value M L
  generalize pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n) = T at hT1' hT2' hok
  generalize (b.q_total + 1) * (authNIO n + 1) = R at hT1' hR1 hR2
  generalize authNIO n = nIO at hq hR1 hT1' hok
  generalize M * L = P at hkD hT2'
  have hX : (2 * T + nIO + 1) * (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hok
    have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ((2 * T + nIO + 1) * (w + 1))
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hok)
  have hW : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by norm_num) hw2
  have hY := arith_hY hw2 hq hT1' hR1
  have hio : opFitsK * w * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1) ≤
      (2 * T + nIO + 1) * (w + 1) := by
    calc opFitsK * w * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)
        = (16 * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)) * w := by
          unfold opFitsK; ring
      _ ≤ (2 * T + nIO + 1) * (w + 1) := Nat.mul_le_mul hY (Nat.le_succ w)
  have hX72 : 72 * T ≤ (2 * T + nIO + 1) * (w + 1) := by
    calc 72 * T = (2 * T) * 36 := by ring
      _ ≤ (2 * T + nIO + 1) * (w + 1) :=
        Nat.mul_le_mul (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _)
          (by have : 64 ≤ w := hw1; linarith)
  have hX1 : nIO ≤ (2 * T + nIO + 1) * (w + 1) := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
    linarith
  generalize (2 * T + nIO + 1) * (w + 1) = X at hX hX72 hX1 hio
  have H : ∀ v, v ≤ 72 * T → Fits w v := by
    intro v hv; unfold Fits; exact lt_of_le_of_lt (hv.trans hX72) hX
  refine ⟨?_, H _ (arith_b hq hT1' hR1), ?_, ?_⟩
  · exact (Nat.div_le_self _ _).trans (hq.trans (hX1.trans (hX.le.trans hW)))
  · unfold Fits; exact lt_of_le_of_lt hio hX
  · have h := arith_N (kD := k * D + D) hN0 hAS hBq hC' hkD hLM hT1' hR1 hR2 hq hT2'
    rw [← Nat.add_assoc] at h
    exact H _ h

/-! ## The side lemma -/

/-- **`auTGdh_fits_of_side`:** from the `Auth.gdh` side condition (without any wire cap), the query
length cap `q_cap ≤ authNIO n` and a step count `k ≤ M_on + M_off`, all four width premises of
`auTGdh_fitsStep_of` / `auTGdh_fitsFin_of` at `N = auTGdhN0 S b q_cap + k * auTGdhD S b`. -/
theorem auTGdh_fits_of_side {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    (hs : AuthGdhSideNoWireMax S b w n) (hq : q_cap ≤ authNIO n)
    {k : ℕ} (hk : k ≤ authKindCounts b 0 + authKindCounts b 1) :
    q_cap / 9 ≤ 2 ^ 192 ∧
    Fits w (9 * (4000000 + 10 * (q_cap / 9)) + 512) ∧
    Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)) ∧
    Fits w (auTGdhN0 S b q_cap + k * auTGdhD S b + auTGdhD S b + 1) :=
  auTGdh_fits_core hs hq hk (le_of_eq (auTGdhD_eq S b)) (auTGdhN0_le S b q_cap)
    (by norm_num) (by norm_num) (by norm_num)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhFitsSide
