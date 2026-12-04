/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import

/-!
# Truncating `KeyInd` Static Fuel Closure & `KeyIndCanonExecHypsT` (`CanonKiFuelsT`)

Untrusted, proofs only. Parallel T-arm counterpart of the `KeyInd` fuel theorems and
`KeyIndCanonExecHyps` bundle in `PqCanonFuels`, discharging all **10 static `KeyInd` fuel
inequalities** (`tStep_le`, `tPre_le`, `tPost_le`, `total_le`, `kind_le`) on `keyIndPqMFRedsTOf` at
the shared `PqCanonFuels.canonKeyIndNatFuels` (`mult = 8120`,
`gdhXF = 1000000000 + 500000000 * (mOn * (mOn + 1)) + 50000000 * mOff`) with zero edits to
`PqCanonFuels.lean`:

* Per-query dynamic cost multiplier (`CanonKiTrunc.canonKiTruncC_cost_le`,
  `CanonKiCompInst.K_ki_le_L5`): **`K_ki = 58 ≤ 232 = L5 budget (mult 8120), 4×`**
  (`35 * 58 = 2030 ≤ 8120 = 35 * 232`, `4×` slack; `35 * 58 = 2030 ≤ 12000`).
* `KeyInd.sig` (`ki_sig_fuels_okT`) and `KeyInd.gdh` (`ki_gdh_fuels_okT`) invoke L5's public
  `PqCanonFuels.natRC_all_fuels_ok`; `KeyInd.shcr` (`ki_shcr_fuels_okT`) and all 7 `Auth` arms
  (`AuthCanonExecHyps`) are reused verbatim from `PqCanonFuels`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiFuelsT

open OracleSpec
open _root_.MainSecurity (AllGameQueriesFit RAMKindBudget RAMKindBudget2 RAMMacros
  RAMTwoStageTotalTime)
open _root_.ReductionDsl (CostedReduction GameCodec Iface Sig Ops Ty)
open _root_.SignalPqxdh (BoundedAdv KeyIndAdversary QueryBudget Setup gdhPrimQueryBudget
  gdhQueryBudget primQueryBudget)
open _root_.SignalPqxdh.Security (keyIndKindCounts stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame ramWireMin shcrWire sigWire)
open _root_.SignalPqxdh.Security.Abstract (PqxdhCorrectAndSecureAbstractδ
  PqxdhCorrectAndSecureAbstractδAt authAdviceBudget keyIndAdviceBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampR)
open Computational.Proofs.WordRAM.Form1.PqTagCapSig (gdhH_totalCost_le_RAM sigH_totalCost_le_RAM)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (AuthTransducerLinks
  KeyIndTransducerLinks)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange mapQueryRed
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (gdhKH_toAuth_inRange
  sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (CanonKeyIndKernelSimHT
  canonKiTGdhR canonKiTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (KeyIndCanonPhaseHypsT canonKiTGdhNatRCG
  canonKiTSigNatRCG keyIndPqMFRedsT keyIndPqMFRedsTOf keyIndPqMFRedsT_of_ge64
  pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonPhaseHypsT
  pqxdhCorrectAndSecureAbstractδ_of_canonPhaseHypsT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC canonKiTruncC_cost_le
  canonKiTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampExprCost clampIn1 clampTypeCost
  cost_clampPhase1_le pqSigDdhToAuthR_clampIn1 redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplit1OK ArmSplit2OK
  AuthCanonExecHyps CanonArm1ExecOK CanonArm2ExecOK KeyIndSplitNums KeyIndSplitOK
  canonKeyIndNatFuels gdhKH_handleCost_le_RAM keyIndNIO_ge_n ki_shcr_fuels_ok natRC_all_fuels_ok
  sigKH_handleCost_le_RAM stepCostBudgetRAM_floor)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped clampBudget
  pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest ShcrIn₁Honest
  ShcrIn₂Honest SigDdhAnsHonest SigInHonest UnboundedSide gdhChalPreds keyIndNIO pqChalAnsBudget
  sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthR)

/-! ## 1. Static Fuel Obligations for `canonKiTSigR`, `canonKiTGdhR`, and `shcr` -/

private theorem keyIndKindCounts_le_q_total (b : QueryBudget) :
    keyIndKindCounts b 0 ≤ b.q_total ∧ keyIndKindCounts b 1 ≤ b.q_total :=
  ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩

private theorem totalCost1_sum_le {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec Sg G}
    {rIn aIn aOut out : Ty Sg}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (q : ℕ) :
    R.init.cost + q * R.handle.cost + R.finish.cost ≤ R.totalCost q := by
  unfold CostedReduction.totalCost
  have h : q * R.handle.cost ≤ q * max I.uCost (R.handle.cost + Cd.codecCost) :=
    Nat.mul_le_mul_left q (le_trans (Nat.le_add_right _ _) (Nat.le_max_right _ _))
  omega

/-- Static fuel obligations (`tStep_le`, `total_le`, `kind_le`) for `keyIndPqMFRedsTOf.sig`
(`canonKiTSigR`, `K_ki = 58 ≤ 232 = L5 budget (mult 8120), 4×`). -/
theorem ki_sig_fuels_okT (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedSide S b w n)
    (N : KeyIndSplitNums) (hSp : ArmSplit1OK (sigKeyInd1KeyKindAtomicProgH S b)
      (keyIndKindCounts b) (stepCostBudgetSplitRAM S b b.q_ro) N.sig) :
    let R := (keyIndPqMFRedsTOf S b hs.1.1 n (canonKeyIndNatFuels b n N)).sig
    R.tStep ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    RAMKindBudget R w n 2 (keyIndKindCounts b) (pqCanonTSplit S b b.q_ro (keyIndNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold ramWireMin; decide) hs.2.1
  have hn := keyIndNIO_ge_n n
  obtain ⟨hc0, hc1⟩ := keyIndKindCounts_le_q_total b
  have hT := sigKH_toAuth_inRange S b
  have hHdl0 := sigKH_handleCost_le_RAM S b
  have hTot0 := sigH_totalCost_le_RAM S b
  have hFl := stepCostBudgetRAM_floor S b
  have hTc : RedQueriesIn (AuthSigDdhTagInRange tightWidths)
      (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))) := by
    rw [pqSigDdhToAuthR_clampIn1]
    exact redQueriesIn_clampIn1 _ _ hT
  have hi0 := cost_clampPhase1_le (sigKeyInd1KeyKindAtomicProgH S b).init
  dsimp only [clampTypeCost, clampExprCost,
    _root_.SignalPqxdh.Costed.PB, _root_.ReductionDsl.PB] at hi0
  have c32 : ((32 : PNat) : ℕ) = 32 := rfl; rw [c32] at hi0
  have hHdl : 35 * (canonKiTSigR S b w (by have := hs.1.1; omega)).handle.cost ≤
      12000 * stepCostBudgetRAM S b := by
    dsimp only [canonKiTSigR, reSampR]; rw [cost_reSampC]
    have hc := canonKiTruncC_cost_le _ hT.handle
    dsimp only [canonKiTruncR, mapQueryRed, canonKiTruncC, pqSigDdhToAuthR, clampIn1] at hc ⊢
    exact le_trans (Nat.mul_le_mul_left 35 (le_trans hc (Nat.mul_le_mul_left 58 hHdl0))) (by omega)
  have hTot : 35 * ((canonKiTSigR S b w (by have := hs.1.1; omega)).init.cost +
      b.q_total * (canonKiTSigR S b w (by have := hs.1.1; omega)).handle.cost +
      (canonKiTSigR S b w (by have := hs.1.1; omega)).finish.cost) ≤
      12000 * stepCostBudgetRAM S b := by
    dsimp only [canonKiTSigR, reSampR]; rw [cost_reSampC, cost_reSampC, cost_reSampC]
    have hi := canonKiTruncC_cost_le _ hTc.init
    have hh := canonKiTruncC_cost_le _ hT.handle
    have hf := canonKiTruncC_cost_le _ hT.finish
    have hm := Nat.mul_le_mul_left b.q_total hh
    rw [Nat.mul_left_comm] at hm
    have hs0 := totalCost1_sum_le (sigKeyInd1KeyKindAtomicProgH S b) b.q_total
    dsimp only [canonKiTruncR, mapQueryRed, canonKiTruncC, pqSigDdhToAuthR, clampIn1]
      at hi hh hf hm ⊢
    omega
  have hFix : 35 * ((canonKiTSigR S b w (by have := hs.1.1; omega)).init.cost +
      (canonKiTSigR S b w (by have := hs.1.1; omega)).finish.cost) ≤
      8120 * N.sig.cFix + 200000000 := by
    dsimp only [canonKiTSigR, reSampR]; rw [cost_reSampC, cost_reSampC]
    have hi := canonKiTruncC_cost_le _ hTc.init
    have hf := canonKiTruncC_cost_le _ hT.finish
    have hf0 := hSp.fix_le
    dsimp only [canonKiTruncR, mapQueryRed, canonKiTruncC, pqSigDdhToAuthR, clampIn1] at hi hf ⊢
    omega
  dsimp only [keyIndPqMFRedsTOf, canonKiTSigNatRCG, canonKeyIndNatFuels]
  exact natRC_all_fuels_ok S b hs.1.1 hn512 hn (keyIndKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide) (Nat.le_add_right _ _)
    N.sig hHdl hTot hFix hSp.split_le

/-- Static fuel obligations (`tStep_le`, `total_le`, `kind_le`) for `keyIndPqMFRedsTOf.gdh`
(`canonKiTGdhR`, `K_ki = 58 ≤ 232 = L5 budget (mult 8120), 4×`). -/
theorem ki_gdh_fuels_okT (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedSide S b w n)
    (N : KeyIndSplitNums) (hSp : ArmSplit1OK (fgKeyInd1KeyGapDhKindAtomicProgH S b)
      (keyIndKindCounts b) (stepCostBudgetSplitRAM S b b.q_ro) N.gdh) :
    let R := (keyIndPqMFRedsTOf S b hs.1.1 n (canonKeyIndNatFuels b n N)).gdh
    R.tStep ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    RAMKindBudget R w n 2 (keyIndKindCounts b) (pqCanonTSplit S b b.q_ro (keyIndNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold ramWireMin; decide) hs.2.1
  have hn := keyIndNIO_ge_n n
  obtain ⟨hc0, hc1⟩ := keyIndKindCounts_le_q_total b
  have hT := gdhKH_toAuth_inRange S b
  have hHdl0 := gdhKH_handleCost_le_RAM S b
  have hTot0 := gdhH_totalCost_le_RAM S b
  have hFl := stepCostBudgetRAM_floor S b
  have hTc : RedQueriesIn (AuthSigDdhTagInRange tightWidths)
      (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))) := by
    rw [pqSigDdhToAuthR_clampIn1]
    exact redQueriesIn_clampIn1 _ _ hT
  have hi0 := cost_clampPhase1_le (fgKeyInd1KeyGapDhKindAtomicProgH S b).init
  dsimp only [clampTypeCost, clampExprCost,
    _root_.SignalPqxdh.Costed.PB, _root_.ReductionDsl.PB] at hi0
  have c32 : ((32 : PNat) : ℕ) = 32 := rfl; rw [c32] at hi0
  have hHdl : 35 * (canonKiTGdhR S b w (by have := hs.1.1; omega)).handle.cost ≤
      12000 * stepCostBudgetRAM S b := by
    dsimp only [canonKiTGdhR, reSampR]; rw [cost_reSampC]
    have hc := canonKiTruncC_cost_le _ hT.handle
    dsimp only [canonKiTruncR, mapQueryRed, canonKiTruncC, pqSigDdhToAuthR, clampIn1] at hc ⊢
    exact le_trans (Nat.mul_le_mul_left 35 (le_trans hc (Nat.mul_le_mul_left 58 hHdl0))) (by omega)
  have hTot : 35 * ((canonKiTGdhR S b w (by have := hs.1.1; omega)).init.cost +
      b.q_total * (canonKiTGdhR S b w (by have := hs.1.1; omega)).handle.cost +
      (canonKiTGdhR S b w (by have := hs.1.1; omega)).finish.cost) ≤
      12000 * stepCostBudgetRAM S b := by
    dsimp only [canonKiTGdhR, reSampR]; rw [cost_reSampC, cost_reSampC, cost_reSampC]
    have hi := canonKiTruncC_cost_le _ hTc.init
    have hh := canonKiTruncC_cost_le _ hT.handle
    have hf := canonKiTruncC_cost_le _ hT.finish
    have hm := Nat.mul_le_mul_left b.q_total hh
    rw [Nat.mul_left_comm] at hm
    have hs0 := totalCost1_sum_le (fgKeyInd1KeyGapDhKindAtomicProgH S b) b.q_total
    dsimp only [canonKiTruncR, mapQueryRed, canonKiTruncC, pqSigDdhToAuthR, clampIn1]
      at hi hh hf hm ⊢
    omega
  have hFix : 35 * ((canonKiTGdhR S b w (by have := hs.1.1; omega)).init.cost +
      (canonKiTGdhR S b w (by have := hs.1.1; omega)).finish.cost) ≤
      8120 * N.gdh.cFix + 200000000 := by
    dsimp only [canonKiTGdhR, reSampR]; rw [cost_reSampC, cost_reSampC]
    have hi := canonKiTruncC_cost_le _ hTc.init
    have hf := canonKiTruncC_cost_le _ hT.finish
    have hf0 := hSp.fix_le
    dsimp only [canonKiTruncR, mapQueryRed, canonKiTruncC, pqSigDdhToAuthR, clampIn1] at hi hf ⊢
    omega
  dsimp only [keyIndPqMFRedsTOf, canonKiTGdhNatRCG, canonKeyIndNatFuels]
  exact natRC_all_fuels_ok S b hs.1.1 hn512 hn (keyIndKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)
    N.gdh hHdl hTot hFix hSp.split_le

/-- Static fuel obligations for `keyIndPqMFRedsTOf.shcr` (reused verbatim from
`PqCanonFuels.ki_shcr_fuels_ok`). -/
theorem ki_shcr_fuels_okT (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedSide S b w n)
    (N : KeyIndSplitNums)
    (hSp : ArmSplit2OK
      (Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH.shcrKeyInd1KeyKindAtomicProgH S b)
      (keyIndKindCounts b) (stepCostBudgetSplitRAM S b b.q_ro) N.shcr) :
    let R := (keyIndPqMFRedsTOf S b hs.1.1 n (canonKeyIndNatFuels b n N)).shcr
    R.tPre ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    R.tPost ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    RAMTwoStageTotalTime R b.q_total (pqCanonTUnif S b (keyIndNIO n)) ∧
    RAMKindBudget2 R w n 2 (keyIndKindCounts b) (pqCanonTSplit S b b.q_ro (keyIndNIO n)) :=
  ki_shcr_fuels_ok S b hs N hSp

/-! ## 2. `KeyIndCanonExecHypsT` → `KeyIndCanonPhaseHypsT` → `Abstractδ` -/

/-- Parallel T-arm `KeyInd` execution & simulation hypothesis bundle at `canonKeyIndNatFuels`
(identical shape to `PqCanonFuels.KeyIndCanonExecHyps`, targeting `keyIndPqMFRedsT` and
`CanonKeyIndKernelSimHT`). -/
structure KeyIndCanonExecHypsT (S : Setup) where
  splits : QueryBudget → KeyIndSplitNums
  splits_ok : ∀ b, KeyIndSplitOK S b (splits b)
  sig_exec : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    CanonArm1ExecOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget SigInHonest
      SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (keyIndGame S))
      (keyIndPqMFRedsT S (fun b' _ n' => canonKeyIndNatFuels b' n' (splits b')) b w n).sig
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  gdh_exec : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    CanonArm1ExecOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget GdhInHonest
      SigDdhAnsHonest gdhChalPreds
      ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (keyIndGame S))
      (keyIndPqMFRedsT S (fun b' _ n' => canonKeyIndNatFuels b' n' (splits b')) b w n).gdh
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  shcr_exec : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    CanonArm2ExecOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (primQueryBudget S b) (shcrWire (keyIndGame S))
      (keyIndPqMFRedsT S (fun b' _ n' => canonKeyIndNatFuels b' n' (splits b')) b w n).shcr
      (fun _ => True) (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  kernel_sim : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
    AllGameQueriesFit n A.1.run →
    CanonKeyIndKernelSimHT S b w keyIndAnsCap (by have := hs.1.1; omega)
      (keyIndPqMFRedsT S (fun b' _ n' => canonKeyIndNatFuels b' n' (splits b')) b w n) A

/-- Assembles `KeyIndCanonPhaseHypsT S` from `KeyIndCanonExecHypsT S` by discharging all 10 static
`KeyInd` fuel obligations. -/
def KeyIndCanonExecHypsT.toPhaseHyps {S : Setup} (H : KeyIndCanonExecHypsT S) :
    KeyIndCanonPhaseHypsT S where
  fuels b _ n := canonKeyIndNatFuels b n (H.splits b)
  sig_phase b w n hs hb := by
    obtain ⟨h1, h2, h3⟩ := ki_sig_fuels_okT S b hs (H.splits b) (H.splits_ok b).sig
    have hE := H.sig_exec b w n hs hb
    rw [keyIndPqMFRedsT_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  gdh_phase b w n hs hb := by
    obtain ⟨h1, h2, h3⟩ := ki_gdh_fuels_okT S b hs (H.splits b) (H.splits_ok b).gdh
    have hE := H.gdh_exec b w n hs hb
    rw [keyIndPqMFRedsT_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  shcr_phase b w n hs hb := by
    obtain ⟨h1, h2, h3, h4⟩ := ki_shcr_fuels_okT S b hs (H.splits b) (H.splits_ok b).shcr
    have hE := H.shcr_exec b w n hs hb
    rw [keyIndPqMFRedsT_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, h4, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  kernel_sim b w n hs hb A hFit := by
    have hK := H.kernel_sim b w n hs hb A hFit
    rwa [keyIndPqMFRedsT_of_ge64 _ _ _ hs.1.1] at hK

/-- Legacy top-level PQXDH correctness + Abstract Word-RAM Security (Lemma 1) at `(2 ^ 35, 2 ^ 38)`
from `KeyIndCanonExecHypsT` and `AuthCanonExecHyps`. -/
theorem pqxdhCorrectAndSecureAbstractδ_of_canonExecHypsT
    (HK : ∀ S : Setup, KeyIndCanonExecHypsT S)
    (HTLKi : ∀ S : Setup, KeyIndTransducerLinks S (2 ^ 35))
    (HA : ∀ S : Setup, AuthCanonExecHyps S)
    (HTLAu : ∀ S : Setup, AuthTransducerLinks S (2 ^ 38)) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδ_of_canonPhaseHypsT
    (fun S => (HK S).toPhaseHyps) HTLKi
    (fun S => (HA S).toPhaseHyps) HTLAu

/-- Top-level PQXDH correctness + Abstract Word-RAM Security (Lemma 1) at tight `(2 ^ 35, 2 ^ 38)`
from `KeyIndCanonExecHypsT` and `AuthCanonExecHyps`. -/
theorem pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonExecHypsT
    (HK : ∀ S : Setup, KeyIndCanonExecHypsT S)
    (HTLKi : ∀ S : Setup, KeyIndTransducerLinks S (2 ^ 35))
    (HA : ∀ S : Setup, AuthCanonExecHyps S)
    (HTLAu : ∀ S : Setup, AuthTransducerLinks S (2 ^ 38)) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonPhaseHypsT
    (fun S => (HK S).toPhaseHyps) HTLKi
    (fun S => (HA S).toPhaseHyps) HTLAu

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiFuelsT
