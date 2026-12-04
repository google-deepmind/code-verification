/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.BoundsNative
public import Computational.Proofs.WordRAM.Form1.GenOKCAt -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.KindDispatchKeyInd
import Computational.Proofs.WordRAM.Form1.SigHKindHalts
import Computational.Proofs.WordRAM.Form1.GdhHgKindTagCap
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost
import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets

/-!
# Per-Kind `costAtS` Split-Cost Certificates for the 10 Hoisted PQXDH Reductions (`PqCanonSplitCosts`)

Untrusted proof module (`std3` axioms only). Exports `SplitCost1Cert` and `SplitCost2Cert` together
with concrete `(cFix, cOn, cOff)` split-cost certificates at `stepCostBudgetSplitRAM S b b.q_ro`
(`KeyInd`) and `stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)` (`Auth`) for all 10 hoisted ("H")
PQXDH `ReductionDsl` programs:

* `KeyInd` (3 arms): `sigKeyInd1KeyKindAtomicProgH`, `fgKeyInd1KeyGapDhKindAtomicProgH`,
  `shcrKeyInd1KeyKindAtomicProgH`.
* `Auth` (7 arms): `a1s2KindProgH`, `a1g2KindProgH`, `shcrAuth1KeyKindProgH`, `prfCk1KeyKindProgH`,
  `prfMsgKeys1KeyKindProgH`, `prfHmac1KeyKindProgH`, `aeadCpa1KeyKindProgH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts

open OracleSpec
open _root_.ReductionDsl (Ty Expr Comp Var Iface GameCodec CostedReduction
  TwoStageCostedReduction pqAtomicSig pqAtomicOps pqPrimIface pqKeyIndCodec PB bits
  bits_mono bits_mul)
open _root_.SignalPqxdh (Setup QueryBudget KeyIndQuery AuthQuery
  activeIdCount activeSpkCount activeOpkCount activeSendCount activeSendOpkCount)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security (keyIndQueryKind keyIndKindCounts authQueryKind authKindCounts
  stepCostBudgetSplit stepCostBudgetSplitRAM le_stepCostBudgetSplit_of_lead_le
  two_pow_16_le_stepCostLead stepCostLead_floor_le)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost DispatchesToS
  costAtS_le_arm_cost_of_dispatchesToS)
open Computational.Proofs.WordRAM.Form1.KindDispatchKeyInd (dispatchKeyIndQ_ro_costAtS_le)
open Computational.Proofs.WordRAM.Form1.SigHKindHalts (sigHArmBound sigHArmBound_zero
  sigHArmBound_one_le sig1KeyKindHandleCH_costAtS_le)
open Computational.Proofs.WordRAM.Form1.GdhHgKindTagCap (gdhHArmBound gdhHArmBound_zero
  gdhHArmBound_one_le gdh1KeyKindHandleCH_costAtS_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (sigKeyInd1KeyKindAtomicProgH fgKeyInd1KeyGapDhKindAtomicProgH shcrKeyInd1KeyKindAtomicProgH
   shcr1KeyKindHandlePreCH shcr1KeyKindHandlePostCH shcr1KeyKindResumeCH gdh1KeyKindFinishCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1s2KindProgH a1g2KindProgH a1s2KindHandleH a1g2KindHandleH
   a1sArm_genSPKH a1gArm_genSPKH a1sArm_sendH a1gArm_sendH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrAuth1KeyKindProgH prfCk1KeyKindProgH prfMsgKeys1KeyKindProgH prfHmac1KeyKindProgH
   aeadCpa1KeyKindProgH)

/-! ## 1. Split-cost certificate structures -/

/-- One-stage per-query-kind (`Fin 2`: `0` = online, `1` = offline RO) `costAtS` certificate
bounded by `cSplit`. -/
structure SplitCost1Cert {κ : Type} {G : OracleSpec κ} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (kind : G.Domain → Fin 2) (counts : Fin 2 → ℕ) (cSplit : ℕ) where
  cFix : ℕ
  cOn : ℕ
  cOff : ℕ
  fix_le : R.init.cost + R.finish.cost ≤ cFix
  on_le : ∀ (st : R.σ.denote) (t : G.Domain), kind t = 0 →
    costAtS R.handle (.cons st (.cons (Cd.qenc t) .nil)) ≤ cOn
  off_le : ∀ (st : R.σ.denote) (t : G.Domain), kind t = 1 →
    costAtS R.handle (.cons st (.cons (Cd.qenc t) .nil)) ≤ cOff
  split_le : cFix + counts 0 * cOn + counts 1 * cOff ≤ cSplit

/-- Two-stage per-query-kind (`Fin 2`: `0` = online, `1` = offline RO) `costAtS` certificate
bounded by `cSplit`. -/
structure SplitCost2Cert {κ : Type} {G : OracleSpec κ} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (kind : G.Domain → Fin 2) (counts : Fin 2 → ℕ) (cSplit : ℕ) where
  cFix : ℕ
  cOn : ℕ
  cOff : ℕ
  fix_le : R.init.cost + R.chDone.cost + R.resume.cost + R.finish.cost ≤ cFix
  pre_on_le : ∀ (st : R.σ.denote) (t : G.Domain), kind t = 0 →
    costAtS R.handlePre (.cons st (.cons (Cd.qenc t) .nil)) ≤ cOn
  post_on_le : ∀ (st : R.σ.denote) (t : G.Domain), kind t = 0 →
    costAtS R.handlePost (.cons st (.cons (Cd.qenc t) .nil)) ≤ cOn
  pre_off_le : ∀ (st : R.σ.denote) (t : G.Domain), kind t = 1 →
    costAtS R.handlePre (.cons st (.cons (Cd.qenc t) .nil)) ≤ cOff
  post_off_le : ∀ (st : R.σ.denote) (t : G.Domain), kind t = 1 →
    costAtS R.handlePost (.cons st (.cons (Cd.qenc t) .nil)) ≤ cOff
  split_le : cFix + counts 0 * cOn + counts 1 * cOff ≤ cSplit

private theorem stepCostBudgetSplit_eq_RAM (S : Setup) (b : QueryBudget) (q_off : ℕ) :
    stepCostBudgetSplit S b q_off = stepCostBudgetSplitRAM S b q_off := rfl

private theorem bits_le_succ_self (n : ℕ) : bits n ≤ n + 1 := by
  unfold bits; have := Nat.log_le_self 2 n; omega

/-! ## 2. `KeyInd` `sig` and `gdh` (`sigKeyInd1KeyKindAtomicProgH`, `fgKeyInd1KeyGapDhKindAtomicProgH`) -/

section KeyIndSigGdh

open _root_.SignalPqxdh.LegacyCosted (pqxdhOps B)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT v letV bindV s1Mk s1Prim emptySimE
  smMk emptyStE stMk paMk paramsTy bernoulliRatioGdhC chooseArm2C sBool sIndex
  bits_0 bits_1 bits_2 bits_3 bits_eq_log2_succ s1Prim_costUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (bindV_costUB gPrim_costUB
  sIndex_costUB sBool_costUB v_costUB)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp_cost)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiSigDdh tlSigDdhKeyInd embedTy
  mapComp_cost_eleven_mul_le compRename_cost exprRename_cost)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget
  fgActiveTotalIndexCount sig1KeyActiveStTy gdh1KeyActiveStateTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (sig1KeyKindBaseInit
  sig1KeyKindInitC sig1KeyKindFinishC initParams1KeyKindC gdh1KeyKindBaseInit gdh1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (keyIndSentinel
  runAt2)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (keyIndKFuelsOfBudget gdhLift1Key emptyFgShadowE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
  (keyInd_gpair_sum_eq)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHCost
  (gdhFinishKH_atomic_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost
  (sigOnlineArmBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms
  (gdhOnlineArmBudget)

private theorem bits_le_log_dh_succ {n : ℕ} {S : Setup} (h : n ≤ S.N_dh) :
    bits n ≤ Nat.log 2 S.N_dh + 1 := by
  rw [bits_eq_log2_succ]
  exact Nat.add_le_add_right (Nat.log_mono_right h) 1

private theorem bits_le_two_log_dh_succ {n : ℕ} {S : Setup} (h : n ≤ S.N_dh * S.N_dh) :
    bits n ≤ 2 * Nat.log 2 S.N_dh + 2 := by
  have h1 : bits n ≤ bits (S.N_dh * S.N_dh) := bits_mono h
  have h2 := bits_mul S.N_dh S.N_dh
  have h3 : bits S.N_dh = Nat.log 2 S.N_dh + 1 := bits_eq_log2_succ S.N_dh
  omega

private theorem bits_keyIndSentinel_le_split (S : Setup) (b : QueryBudget) :
    bits (keyIndSentinel S b) ≤ Nat.log 2 S.N_dh + bits (min b.q_on b.q_total + 1) + 3 := by
  have hle : keyIndSentinel S b ≤ S.N_dh + (min b.q_on b.q_total + 1) := by
    unfold keyIndSentinel
    exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
  by_cases hdh : S.N_dh = 0
  · have hb := bits_mono (by omega : keyIndSentinel S b ≤ min b.q_on b.q_total + 1)
    omega
  · have hpos : 1 ≤ S.N_dh := Nat.pos_of_ne_zero hdh
    have hprod1 : S.N_dh ≤ S.N_dh * (min b.q_on b.q_total + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hprod2 : min b.q_on b.q_total + 1 ≤ S.N_dh * (min b.q_on b.q_total + 1) :=
      Nat.le_mul_of_pos_left _ hpos
    have hprod : S.N_dh + (min b.q_on b.q_total + 1) ≤
        2 * S.N_dh * (min b.q_on b.q_total + 1) := by linarith
    have hb1 := bits_mono (Nat.le_trans hle hprod)
    have hb2 := bits_mul (2 * S.N_dh) (min b.q_on b.q_total + 1)
    have hb3 := bits_mul 2 S.N_dh
    have hb2_val : bits 2 = 2 := by decide
    have hb_dh : bits S.N_dh = Nat.log 2 S.N_dh + 1 := bits_eq_log2_succ S.N_dh
    omega

private theorem sig1KeyKindBaseInit_cost_le_split (S : Setup) (b : QueryBudget) :
    (sig1KeyKindBaseInit S b).cost ≤
      2 * Nat.log 2 S.N_dh + bits (min b.q_on b.q_total + 1) + 80 := by
  refine Nat.le_trans (sig1KeyKindBaseInit S b).cost_le_costUB ?_
  have hd : S.N_dh = S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot := rfl
  have hn : activeIdCount S b.q_on ≤ S.N_dh :=
    Nat.le_trans (Nat.min_le_right _ _) (by omega)
  have b1 := bits_le_log_dh_succ hn
  have hsb : activeSigBudget S b ≤ S.N_dh :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_left _ _) (by omega))
  have b2 := bits_le_log_dh_succ hsb
  have b3 := bits_keyIndSentinel_le_split S b
  unfold sig1KeyKindBaseInit
  by_cases h0 : activeIdCount S b.q_on = 0 <;>
    (simp only [h0, ↓reduceIte, s1Mk, emptySimE, smMk, emptyStE, stMk,
      bindV_costUB, s1Prim_costUB, sIndex_costUB, sBool_costUB, v_costUB,
      Comp.costUB, Expr.costUB, bits_0]
     omega)

private theorem sig1KeyKindInitC_cost_le_split (S : Setup) (b : QueryBudget) :
    (sig1KeyKindInitC S b).cost ≤
      22 * Nat.log 2 S.N_dh + 11 * bits (min b.q_on b.q_total + 1) + 2900 := by
  have hBase := sig1KeyKindBaseInit_cost_le_split S b
  have hMap := mapComp_cost_eleven_mul_le tlSigDdhKeyInd (sig1KeyKindBaseInit S b)
  have hTail : (Expr.pair (Expr.fst (Expr.var (Γ := [embedTy (.prod .unit sig1KeyActiveStTy), PB 32]) .zero))
      (Expr.pair (Expr.snd (Expr.var .zero)) emptyFgShadowE)).cost ≤ 2000 := by decide
  unfold sig1KeyKindInitC
  simp only [Comp.cost]
  omega

private theorem sig1KeyKindFinishC_cost_le : sig1KeyKindFinishC.cost ≤ 10000 := by decide

private theorem sig_split_budget_arith (M_on M_off M_dh M_sess logDh logSess bAvl : ℕ) :
    ((22 * logDh + 11 * M_on + 2922) + 10000) +
      M_on * (1336 * M_off + 22536 * M_on + 25100 * M_dh + 23100 * M_sess + 102226) +
      M_off * (4420 * bAvl + 1345 * M_on + 8820) ≤
      2 ^ 16 * (M_on + 1) * (M_on + 1) +
        2 ^ 15 * (M_on + 1) * (M_dh + M_sess) +
        2 ^ 10 * (M_on + M_off + 1) * (logDh + logSess) +
        2 ^ 13 * (M_off + M_on) * (bAvl + 4) +
        2 ^ 13 * M_off * M_on +
        2 ^ 11 * M_dh ^ 2 + 2 ^ 8 * M_dh * M_sess := by
  have _hGpair := keyInd_gpair_sum_eq (A := aiSigDdh)
  exact Nat.le.intro (k := 43000 * M_on ^ 2 + 61603 * M_on + 52614 +
    7668 * M_on * M_dh + 32768 * M_dh + 9668 * M_on * M_sess + 32768 * M_sess +
    1024 * M_on * logDh + 1024 * M_off * logDh + 1002 * logDh +
    1024 * M_on * logSess + 1024 * M_off * logSess + 1024 * logSess +
    3772 * M_off * bAvl + 8192 * M_on * bAvl + 23948 * M_off +
    5511 * M_off * M_on + 2048 * M_dh ^ 2 + 256 * M_dh * M_sess) (by ring)

/-- Concrete split-cost certificate for `sigKeyInd1KeyKindAtomicProgH` (`KeyInd.sig`). -/
@[expose] def sigKeyInd1KeyKindAtomicProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (sigKeyInd1KeyKindAtomicProgH S b) keyIndQueryKind (keyIndKindCounts b)
      (stepCostBudgetSplitRAM S b b.q_ro) :=
  let M_on := min b.q_on b.q_total
  let M_off := min b.q_ro b.q_total
  let M_dh := min M_on S.N_dh
  let M_sess := min M_on S.N_sess_tot
  let bAvl := bits (M_off + 2 * M_on + 1)
  { cFix := (22 * Nat.log 2 S.N_dh + 11 * M_on + 2922) + 10000
    cOn := 1336 * M_off + 22536 * M_on + 25100 * M_dh + 23100 * M_sess + 102226
    cOff := 4420 * bAvl + 1345 * M_on + 8820
    fix_le := by
      have hI := sig1KeyKindInitC_cost_le_split S b
      have hbOn : bits (M_on + 1) ≤ M_on + 2 := (bits_le_succ_self (M_on + 1)).trans (by omega)
      have hFin := sig1KeyKindFinishC_cost_le
      dsimp only [sigKeyInd1KeyKindAtomicProgH, M_on] at hbOn ⊢
      omega
    on_le := fun st t ht => by
      have h := sig1KeyKindHandleCH_costAtS_le S b st t
      rw [ht, sigHArmBound_zero] at h
      have hkFg : (keyIndKFuelsOfBudget S b).kFg ≤ M_on + M_off := Nat.min_le_right _ _
      dsimp only [sigKeyInd1KeyKindAtomicProgH]
      refine h.trans ?_
      dsimp only [sigOnlineArmBudget, keyIndKFuelsOfBudget, M_on, M_off, M_dh, M_sess] at hkFg ⊢
      omega
    off_le := fun st t ht => by
      have h := sig1KeyKindHandleCH_costAtS_le S b st t
      rw [ht] at h
      dsimp only [sigKeyInd1KeyKindAtomicProgH]
      refine h.trans ((sigHArmBound_one_le S b).trans ?_)
      dsimp only [keyIndKFuelsOfBudget, bAvl, M_off, M_on]
      omega
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      have hK0 : keyIndKindCounts b 0 = M_on := rfl
      have hK1 : keyIndKindCounts b 1 = M_off := rfl
      rw [hK0, hK1]
      exact (sig_split_budget_arith M_on M_off M_dh M_sess
        (Nat.log 2 S.N_dh) (Nat.log 2 S.N_sess_tot) bAvl).trans
        (le_stepCostBudgetSplit_of_lead_le two_pow_16_le_stepCostLead S b b.q_ro) }

private theorem act_bernoulliRatioGdhC_cost_le {Δ : List PT} (A B_w : ℕ) :
    (bernoulliRatioGdhC (Δ := Δ) A B_w).cost ≤ 3 * bits (A + B_w) + 25 := by
  refine (bernoulliRatioGdhC (Δ := Δ) A B_w).cost_le_costUB.trans ?_
  unfold bernoulliRatioGdhC
  split_ifs with hA hB hAB
  · simp [Comp.costUB, Expr.costUB]
  · simp [Comp.costUB, Expr.costUB]
  · have hb : bits A ≤ bits (A + B_w) := bits_mono (Nat.le_add_right A B_w)
    simp only [bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB, Comp.costUB, Expr.costUB, bits_1]
    omega
  · have hb : bits B_w ≤ bits (A + B_w) := bits_mono (Nat.le_add_left B_w A)
    simp only [bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB, Comp.costUB, Expr.costUB, bits_1]
    omega

private theorem act_chooseArm2C_cost_le {Γ₁ Δ : List PT} [Ext Γ₁ Δ] {τ : PT}
    (w1 w2 : ℕ)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Δ' τ)
    (B_c : ℕ)
    (hc1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (c1 (Δ' := Δ')).cost ≤ B_c)
    (hc2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (c2 (Δ' := Δ')).cost ≤ B_c) :
    (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2).cost ≤ 3 * bits (w1 + w2) + B_c + 30 := by
  unfold chooseArm2C
  split_ifs with hw1 hw2
  · exact (hc2 (Δ' := Δ)).trans (by omega)
  · exact (hc1 (Δ' := Δ)).trans (by omega)
  · have hb := act_bernoulliRatioGdhC_cost_le (Δ := Δ) w1 w2
    have h1 := hc1 (Δ' := .bool :: Δ)
    have h2 := hc2 (Δ' := .bool :: Δ)
    simp only [bindV, v, Comp.cost, Expr.cost]
    omega

private theorem initParams1KeyKindC_cost_le_split (S : Setup) (b : QueryBudget)
    {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (uv : Var Γ₁ (.prod (B 32) (B 32))) :
    (initParams1KeyKindC S b (Δ := Δ) uv).cost ≤
      20 * Nat.log 2 S.N_dh + 4 * bits (min b.q_on b.q_total + 1) + 200 := by
  have hd : S.N_dh = S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot := rfl
  have hd2 : S.N_send_tot = S.N_send_opk_tot + S.N_send_no_opk_tot := rfl
  have hId : activeIdCount S b.q_on ≤ S.N_id := Nat.min_le_right _ _
  have hSpk : activeSpkCount S b.q_on ≤ S.N_spk_tot := Nat.min_le_right _ _
  have hOpk : activeOpkCount S b.q_on ≤ S.N_opk_tot := Nat.min_le_right _ _
  have hSend : activeSendCount S b.q_on ≤ S.N_send_tot := Nat.min_le_right _ _
  have hSendO : activeSendOpkCount S b.q_on ≤ S.N_send_opk_tot := Nat.min_le_right _ _
  have bId := bits_le_log_dh_succ (S := S) (by omega : activeIdCount S b.q_on ≤ S.N_dh)
  have bSpk := bits_le_log_dh_succ (S := S) (by omega : activeSpkCount S b.q_on ≤ S.N_dh)
  have bOpk := bits_le_log_dh_succ (S := S) (by omega : activeOpkCount S b.q_on ≤ S.N_dh)
  have bSend := bits_le_log_dh_succ (S := S) (by omega : activeSendCount S b.q_on ≤ S.N_dh)
  have bSendO := bits_le_log_dh_succ (S := S) (by omega : activeSendOpkCount S b.q_on ≤ S.N_dh)
  have bUnr := bits_keyIndSentinel_le_split S b
  have hmA := Nat.mul_le_mul hId hSpk; have hmC := Nat.mul_le_mul hSend hSpk
  have hmB := Nat.mul_le_mul hSend hId; have hmD := Nat.mul_le_mul hSendO hOpk
  have hSumSq : S.N_id * S.N_spk_tot + S.N_send_tot * S.N_spk_tot +
      S.N_send_tot * S.N_id + S.N_send_opk_tot * S.N_opk_tot ≤ S.N_dh * S.N_dh := by nlinarith
  have bAC := bits_le_two_log_dh_succ (S := S) (by omega :
    activeIdCount S b.q_on * activeSpkCount S b.q_on + activeSendCount S b.q_on * activeSpkCount S b.q_on ≤ S.N_dh * S.N_dh)
  have bBD := bits_le_two_log_dh_succ (S := S) (by omega :
    activeSendCount S b.q_on * activeIdCount S b.q_on + activeSendOpkCount S b.q_on * activeOpkCount S b.q_on ≤ S.N_dh * S.N_dh)
  have bAll := bits_le_two_log_dh_succ (S := S) (by omega :
    (activeIdCount S b.q_on * activeSpkCount S b.q_on + activeSendCount S b.q_on * activeSpkCount S b.q_on) +
    (activeSendCount S b.q_on * activeIdCount S b.q_on + activeSendOpkCount S b.q_on * activeOpkCount S b.q_on) ≤ S.N_dh * S.N_dh)
  let Bleaf := 4 * Nat.log 2 S.N_dh + 2 * bits (min b.q_on b.q_total + 1) + 80
  unfold initParams1KeyKindC; dsimp only
  by_cases h0 : fgActiveTotalIndexCount S b.q_on = 0
  · simp only [h0, ↓reduceIte]
    refine (Comp.cost_le_costUB _).trans ?_
    simp only [paMk, v_costUB, Comp.costUB, Expr.costUB, bits_0]; omega
  · simp only [h0, ↓reduceIte]
    let Bmid := 10 * Nat.log 2 S.N_dh + 2 * bits (min b.q_on b.q_total + 1) + 116
    refine (act_chooseArm2C_cost_le (Γ₁ := Γ₁) (Δ := Δ) _ _ _ _ Bmid ?_ ?_).trans
      (by dsimp [Bmid]; omega)
    · intro Δ' _
      refine (act_chooseArm2C_cost_le (Γ₁ := Γ₁) (Δ := Δ') _ _ _ _ Bleaf ?_ ?_).trans
        (by dsimp [Bleaf, Bmid]; omega)
      · intro Δ'' _
        refine (Comp.cost_le_costUB _).trans ?_
        split_ifs <;> (simp only [paMk, bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB,
          Comp.costUB, Expr.costUB, bits_0]; dsimp [Bleaf]; omega)
      · intro Δ'' _
        refine (Comp.cost_le_costUB _).trans ?_
        split_ifs <;> (simp only [paMk, bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB,
          Comp.costUB, Expr.costUB, bits_0, bits_1]; dsimp [Bleaf]; omega)
    · intro Δ' _
      refine (act_chooseArm2C_cost_le (Γ₁ := Γ₁) (Δ := Δ') _ _ _ _ Bleaf ?_ ?_).trans
        (by dsimp [Bleaf, Bmid]; omega)
      · intro Δ'' _
        refine (Comp.cost_le_costUB _).trans ?_
        split_ifs <;> (simp only [paMk, bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB,
          Comp.costUB, Expr.costUB, bits_0, bits_2]; dsimp [Bleaf]; omega)
      · intro Δ'' _
        refine (Comp.cost_le_costUB _).trans ?_
        split_ifs <;> (simp only [paMk, bindV_costUB, gPrim_costUB, sIndex_costUB, v_costUB,
          Comp.costUB, Expr.costUB, bits_0, bits_3]; dsimp [Bleaf]; omega)

private theorem gdh1KeyKindBaseInit_cost_le_split (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindBaseInit S b).cost ≤
      21 * Nat.log 2 S.N_dh + 4 * bits (min b.q_on b.q_total + 1) + 260 := by
  have hP := initParams1KeyKindC_cost_le_split S b
    (Γ₁ := .prod (B 32) (B 32) :: [.prod (B 32) (B 32)])
    (Δ := .prod (B 32) (B 32) :: [.prod (B 32) (B 32)]) .zero
  have hd : S.N_dh = S.N_id + S.N_spk_tot + S.N_opk_tot + S.N_send_tot := rfl
  have hsb : activeSigBudget S b ≤ S.N_dh :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_left _ _) (by omega))
  have bSb := bits_le_log_dh_succ hsb
  have hsB : (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim
      (sBool (Γ := paramsTy :: .prod (B 32) (B 32) :: [.prod (B 32) (B 32)]))).cost ≤ 4 :=
    (Comp.cost_le_costUB _).trans (by simp [sBool_costUB])
  unfold gdh1KeyKindBaseInit
  simp only [letV, bindV, liftGdhComp_cost, emptySimE, smMk, emptyStE, stMk,
    v, Comp.cost, Expr.cost, bits_0]
  omega

private theorem gdh1KeyKindInitC_cost_le_split (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindInitC S b).cost ≤
      63 * Nat.log 2 S.N_dh + 12 * bits (min b.q_on b.q_total + 1) + 2000 := by
  have hBase := gdh1KeyKindBaseInit_cost_le_split S b
  have hMap := mapComp_cost_eleven_mul_le tlSigDdhKeyInd (gdh1KeyKindBaseInit S b)
  have hTail : (Expr.pair (Expr.fst (Expr.var
      (Γ := [embedTy (.prod .unit gdh1KeyActiveStateTy), .prod (PB 32) (PB 32)]) .zero))
      (Expr.pair (Expr.snd (Expr.var .zero)) emptyFgShadowE)).cost ≤ 1200 := by decide
  unfold gdh1KeyKindInitC
  simp only [Comp.cost]
  omega

private theorem gdh1KeyKindFinishCH_cost_le (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindFinishCH S b).cost ≤
      207 * (min (keyIndKFuelsOfBudget S b).kOn S.N_dh) ^ 2 +
        207 * (keyIndKFuelsOfBudget S b).kOn * min (keyIndKFuelsOfBudget S b).kOn S.N_dh +
        198 * min (keyIndKFuelsOfBudget S b).kOn S.N_dh *
          min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot +
        1269 * min (keyIndKFuelsOfBudget S b).kOn S.N_dh +
        789 * min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot +
        6396 * (keyIndKFuelsOfBudget S b).kOff + 1255 := by
  have hF := gdhFinishKH_atomic_cost_le gdhLift1Key S (keyIndKFuelsOfBudget S b)
  unfold gdh1KeyKindFinishCH runAt2
  simp only [Comp.cost, compRename_cost, exprRename_cost, Expr.cost, Expr.v0, Expr.v1]
  omega

/-- Concrete split-cost certificate for `fgKeyInd1KeyGapDhKindAtomicProgH` (`KeyInd.gdh`). -/
@[expose] def fgKeyInd1KeyGapDhKindAtomicProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (fgKeyInd1KeyGapDhKindAtomicProgH S b) keyIndQueryKind (keyIndKindCounts b)
      (stepCostBudgetSplitRAM S b b.q_ro) :=
  let M_on := min b.q_on b.q_total
  let M_off := min b.q_ro b.q_total
  let M_dh := min M_on S.N_dh
  let M_sess := min M_on S.N_sess_tot
  let bAvl := bits (M_off + 2 * M_on + 1)
  let logDh := Nat.log 2 S.N_dh
  { cFix := (63 * logDh + 12 * M_on + 2024) +
      (207 * M_dh ^ 2 + 207 * M_on * M_dh + 198 * M_dh * M_sess +
        1269 * M_dh + 789 * M_sess + 6396 * M_off + 1255)
    cOn := 1336 * M_off + 13836 * M_on + 25500 * M_dh + 23500 * M_sess + 102026
    cOff := 4420 * bAvl + 1345 * M_on + 8726
    fix_le := by
      have hbOn1 : bits (M_on + 1) ≤ M_on + 2 := (bits_le_succ_self (M_on + 1)).trans (by omega)
      have hInit : (gdh1KeyKindInitC S b).cost ≤ 63 * logDh + 12 * M_on + 2024 :=
        (gdh1KeyKindInitC_cost_le_split S b).trans (by dsimp only [M_on, logDh] at hbOn1 ⊢; linarith)
      have hFin : (gdh1KeyKindFinishCH S b).cost ≤
          207 * M_dh ^ 2 + 207 * M_on * M_dh + 198 * M_dh * M_sess +
            1269 * M_dh + 789 * M_sess + 6396 * M_off + 1255 :=
        gdh1KeyKindFinishCH_cost_le S b
      dsimp only [fgKeyInd1KeyGapDhKindAtomicProgH]
      exact Nat.add_le_add hInit hFin
    on_le := fun st t ht => by
      have h := gdh1KeyKindHandleCH_costAtS_le S b st t
      rw [ht, gdhHArmBound_zero] at h
      have hkFg : (keyIndKFuelsOfBudget S b).kFg ≤ M_on + M_off := Nat.min_le_right _ _
      dsimp only [fgKeyInd1KeyGapDhKindAtomicProgH]
      refine h.trans ?_
      unfold gdhOnlineArmBudget
      dsimp only [keyIndKFuelsOfBudget, M_on, M_off, M_dh, M_sess] at hkFg ⊢
      linarith [Nat.zero_le M_on, Nat.zero_le M_off, Nat.zero_le M_dh, Nat.zero_le M_sess]
    off_le := fun st t ht => by
      have h := gdh1KeyKindHandleCH_costAtS_le S b st t
      rw [ht] at h
      dsimp only [fgKeyInd1KeyGapDhKindAtomicProgH]
      refine h.trans ((gdhHArmBound_one_le S b).trans ?_)
      dsimp only [keyIndKFuelsOfBudget, bAvl, M_off, M_on]
      omega
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      have hK0 : keyIndKindCounts b 0 = M_on := rfl
      have hK1 : keyIndKindCounts b 1 = M_off := rfl
      rw [hK0, hK1]
      refine le_trans ?_ (le_stepCostBudgetSplit_of_lead_le two_pow_16_le_stepCostLead S b b.q_ro)
      let logSess := Nat.log 2 S.N_sess_tot
      change ((63 * logDh + 12 * M_on + 2024) +
          (207 * M_dh ^ 2 + 207 * M_on * M_dh + 198 * M_dh * M_sess +
            1269 * M_dh + 789 * M_sess + 6396 * M_off + 1255)) +
        M_on * (1336 * M_off + 13836 * M_on + 25500 * M_dh + 23500 * M_sess + 102026) +
        M_off * (4420 * bAvl + 1345 * M_on + 8726) ≤
        2 ^ 16 * (M_on + 1) * (M_on + 1) +
          2 ^ 15 * (M_on + 1) * (M_dh + M_sess) +
          2 ^ 10 * (M_on + M_off + 1) * (logDh + logSess) +
          2 ^ 13 * (M_off + M_on) * (bAvl + 4) +
          2 ^ 13 * M_off * M_on +
          2 ^ 11 * M_dh ^ 2 + 2 ^ 8 * M_dh * M_sess
      exact Nat.le.intro (k :=
        51700 * M_on ^ 2 + 61802 * M_on + 62257 +
        7061 * M_on * M_dh + 31499 * M_dh +
        9268 * M_on * M_sess + 31979 * M_sess +
        1024 * M_on * logDh + 1024 * M_off * logDh + 961 * logDh +
        1024 * M_on * logSess + 1024 * M_off * logSess + 1024 * logSess +
        3772 * M_off * bAvl + 8192 * M_on * bAvl +
        17646 * M_off + 5511 * M_off * M_on +
        1841 * M_dh ^ 2 + 58 * M_dh * M_sess) (by ring) }

end KeyIndSigGdh

/-! ## 3. `KeyInd` `shcr` (`shcrKeyInd1KeyKindAtomicProgH`) -/

section KeyIndShcr

open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mul_le)
open Computational.Proofs.SignalPqxdh.AtomicLift (tlPrimKeyInd embedTy finSidToNatExpr
  exprRename_cost compRename_cost mapExpr mapComp mapComp_cost_eleven_mul_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (aop avlEmptyE dfltB192E dfltDrKeyE)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (PT accQTy initQTy shcrStTy pauseTy
  keyIndStateTy SCS bindV emptyStE stMk scMk stRo scBase tryPauseC onBase
  initPrin1KeyB initPrinB corruptB genOpkB testB revealB revealDhB registerB revealSpkB
  bits_0 bits_1 bits_le_add_one bits_eq_log2_succ cost_v cost_sBool cost_sIndex onBase_cost
  initPrin1KeyB_cost_le initPrinB_cost corruptB_cost genOpkB_cost testB_cost revealB_cost
  revealDhB_true_cost registerB_cost revealSpkB_cost)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (KeyIndCoreFuels keyIndCoreFuels keyIndSentinel shcrKindStTy emptyRoAvlE roShadowQueryC
   shcrGetRoE shcrInitMidTy shcrAccMidTy shcrResumePreRoC shcrInitPrin1KeyLeg shcrCorruptLeg
   shcrActiveGenSpkLeg shcrGenOpkLeg shcrTestLeg shcrRevDhLeg shcrRevSessLeg shcrRegKeyLeg
   shcrRevSpkLeg atomicRNoneE finPairToNatE finTripleToNatE initPayToNatE accPayToNatE
   dispatchKeyIndQ runAt2 runAt3 runAt4 runAt5 runAt6 shcrRoListAtomicE shcrLiftLegArmK
   shcrRoArmK shcrKindChDoneC shcrKindFinishC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
  (roShadowQueryC_cost_le shcrActiveGenSpkLeg_cost_le shcrRoArmK_cost_le shcrOnlineArmBudget
   shcrKindChDoneC_cost_le shcrResumePreRoC_cost_le shcrKindFinishC_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (shcr1KeyKindBaseInit shcr1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
  (tryPauseHC shcrInitiatePreRoCH shcrInitiatePostRoCH shcrAcceptPreRoCH shcrAcceptPostRoCH
   shcrResumePostRoCH shcrInitArmPostKH shcrInitArmPreKH shcrAccArmPostKH shcrKindHandlePreCH
   shcrKindHandlePostCH shcrKindResumeCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHCost
  (tryPauseHC_cost_le shcrInitiatePreRoCH_cost_le shcrInitiatePostRoCH_cost_le
   shcrAcceptPreRoCH_cost_le shcrAcceptPostRoCH_cost_le shcrResumePostRoCH_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBoundsH
  (shcrOnlineArmBudgetH)

private theorem shcr_bits_le_log2_add_one (n : ℕ) : bits n ≤ Nat.log 2 n + 1 := by
  rw [bits_eq_log2_succ]

private theorem shcr_bits_keyIndSentinel_le_split (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    bits (keyIndSentinel S b) ≤ Nat.log 2 S.N_dh + f.M_on + 4 := by
  intro f
  have hSent : keyIndSentinel S b ≤ S.N_dh + f.M_on + 1 := Nat.min_le_right _ _
  have hProd : S.N_dh + f.M_on + 1 ≤ max 1 S.N_dh * (f.M_on + 2) := by
    have h1 : 1 ≤ max 1 S.N_dh := Nat.le_max_left _ _
    have h2 : S.N_dh ≤ max 1 S.N_dh := Nat.le_max_right _ _
    nlinarith
  have hMono := bits_mono (Nat.le_trans hSent hProd)
  have hMul := bits_mul_le (max 1 S.N_dh) (f.M_on + 2)
  have hMaxBits : bits (max 1 S.N_dh) ≤ Nat.log 2 S.N_dh + 1 := by
    by_cases h0 : S.N_dh = 0
    · rw [h0]; decide
    · rw [Nat.max_eq_right (Nat.pos_of_ne_zero h0), bits_eq_log2_succ]
  have hMonBits : bits (f.M_on + 2) ≤ f.M_on + 3 := bits_le_add_one (f.M_on + 2)
  omega

private theorem shcr_bits_activeSpkCount_le (S : Setup) (q_on : ℕ) :
    bits (activeSpkCount S q_on) ≤ Nat.log 2 S.N_dh + 1 :=
  Nat.le_trans (bits_mono (by unfold activeSpkCount Setup.N_dh; omega))
    (shcr_bits_le_log2_add_one S.N_dh)

private theorem shcr_bits_activeSendCount_le (S : Setup) (q_on : ℕ) :
    bits (activeSendCount S q_on) ≤ Nat.log 2 S.N_dh + 1 :=
  Nat.le_trans (bits_mono (by unfold activeSendCount Setup.N_dh; omega))
    (shcr_bits_le_log2_add_one S.N_dh)

private theorem shcr_emptyRoAvlE_cost_le {Γ : List (Ty pqAtomicSig)} :
    (emptyRoAvlE (Γ := Γ)).cost ≤ 320 := by
  simp [emptyRoAvlE, avlEmptyE,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlMkE,
    dfltB192E, dfltDrKeyE, aop, Expr.cost, bits_0, pqAtomicOps,
    _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost]

private theorem shcr1KeyKindBaseInit_cost_le_split' (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindBaseInit S b).cost ≤ 60 + 2 * Nat.log 2 S.N_dh + f.M_on := by
  intro f
  have hSent : bits (keyIndSentinel S b) ≤ Nat.log 2 S.N_dh + f.M_on + 4 :=
    shcr_bits_keyIndSentinel_le_split S b
  have hSpk := shcr_bits_activeSpkCount_le S b.q_on
  have hSend := shcr_bits_activeSendCount_le S b.q_on
  dsimp only [shcr1KeyKindBaseInit]; split
  · simp only [bindV, emptyStE, stMk, scMk, cost_sBool, cost_v, Comp.cost, Expr.cost, bits_0]; omega
  · simp only [bindV, emptyStE, stMk, scMk, cost_sIndex, cost_sBool, cost_v, Comp.cost, Expr.cost,
      bits_0]; omega

private theorem shcr1KeyKindInitC_cost_le_split' (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindInitC S b).cost ≤ 1000 + 22 * Nat.log 2 S.N_dh + 11 * f.M_on := by
  intro f
  have hBase : (shcr1KeyKindBaseInit S b).cost ≤ 60 + 2 * Nat.log 2 S.N_dh + f.M_on :=
    shcr1KeyKindBaseInit_cost_le_split' S b
  have hMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcr1KeyKindBaseInit S b)
  have hAvl := shcr_emptyRoAvlE_cost_le
    (Γ := [.prod .unit (embedTy shcrStTy), .prod (PB 1568) (PB 3168)])
  simp only [shcr1KeyKindInitC, Comp.cost, Expr.cost] at hAvl ⊢; omega

private theorem shcr_caseSum_cost_step {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.sum A B))
    (c1 : Comp pqAtomicOps I (A :: Γ) R) (c2 : Comp pqAtomicOps I (B :: Γ) R)
    {ce M K : ℕ} (he : e.cost ≤ ce) (h1 : c1.cost ≤ M) (h2 : c2.cost ≤ M) (hK : M + ce + 1 ≤ K) :
    (Comp.caseSum e c1 c2).cost ≤ K := by
  simp only [Comp.cost]; have hm : max c1.cost c2.cost ≤ M := Nat.max_le.mpr ⟨h1, h2⟩; omega

private theorem shcr_dispatchKeyIndQ_cost_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : Setup) {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)) (M : ℕ)
    (a1 a2 : Comp pqAtomicOps I (.base (.fin S.N_id) :: Γ) R)
    (a3 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) R)
    (a4 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
      (.base (.fin S.N_opk))) :: Γ) R)
    (a5 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk))
      (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) :: Γ) R)
    (a6 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk))
      (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) :: Γ) R)
    (a7 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
      (.prod (.base (.fin S.N_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) :: Γ) R)
    (a8 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
      (.prod (.base (.fin S.N_no_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) :: Γ) R)
    (a9 : Comp pqAtomicOps I (_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S :: Γ) R)
    (a10 : Comp pqAtomicOps I (PB 192 :: Γ) R) (a11 : Comp pqAtomicOps I (.unit :: Γ) R)
    (a12 : Comp pqAtomicOps I (_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S :: Γ) R)
    (a13 : Comp pqAtomicOps I (PB 32 :: Γ) R)
    (a14 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) R)
    (hq : qE.cost ≤ 2) (h1 : a1.cost ≤ M) (h2 : a2.cost ≤ M) (h3 : a3.cost ≤ M) (h4 : a4.cost ≤ M)
    (h5 : a5.cost ≤ M) (h6 : a6.cost ≤ M) (h7 : a7.cost ≤ M) (h8 : a8.cost ≤ M)
    (h9 : a9.cost ≤ M) (h10 : a10.cost ≤ M) (h11 : a11.cost ≤ M) (h12 : a12.cost ≤ M)
    (h13 : a13.cost ≤ M) (h14 : a14.cost ≤ M) :
    (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).cost ≤ M + 28 := by
  dsimp only [dispatchKeyIndQ]
  refine shcr_caseSum_cost_step _ _ _ hq (M := M + 24) (by omega) ?_ (by omega)
  refine shcr_caseSum_cost_step _ _ _ (ce := 1) (M := M + 22) (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine shcr_caseSum_cost_step _ _ _ (ce := 1) (M := M + 20) (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine shcr_caseSum_cost_step _ _ _ (ce := 1) (M := M + 18) (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine shcr_caseSum_cost_step _ _ _ (ce := 1) (M := M + 16) (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine shcr_caseSum_cost_step _ _ _ (ce := 1) (M := M + 14) (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine shcr_caseSum_cost_step _ _ _ (ce := 1) (M := M + 12) (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine shcr_caseSum_cost_step _ _ _ (ce := 1) (M := M + 10) (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine shcr_caseSum_cost_step _ _ _ (ce := 1) (M := M + 8)  (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine shcr_caseSum_cost_step _ _ _ (ce := 1) (M := M + 6)  (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine shcr_caseSum_cost_step _ _ _ (ce := 1) (M := M + 4)  (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  refine shcr_caseSum_cost_step _ _ _ (ce := 1) (M := M + 2)  (by simp [Expr.v0, Expr.cost]) (by simp only [compRename_cost]; omega) ?_ (by omega)
  exact shcr_caseSum_cost_step _ _ _ (ce := 1) (M := M) (by simp [Expr.v0, Expr.cost])
    (by simp only [compRename_cost]; omega) (by simp only [compRename_cost]; omega) (by omega)

private theorem shcr_runAt2_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (c : Comp pqAtomicOps I [A, B] R) :
    (runAt2 aE bE c).cost = c.cost + aE.cost + bE.cost + 4 := by
  simp only [runAt2, Comp.cost, exprRename_cost, compRename_cost]; omega

private theorem shcr_runAt3_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (m : Comp pqAtomicOps I [A, B, C] R) :
    (runAt3 aE bE cE m).cost = m.cost + aE.cost + bE.cost + cE.cost + 6 := by
  simp only [runAt3, Comp.cost, exprRename_cost, compRename_cost]; omega

private theorem shcr_runAt4_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (m : Comp pqAtomicOps I [A, B, C, D] R) :
    (runAt4 aE bE cE dE m).cost = m.cost + aE.cost + bE.cost + cE.cost + dE.cost + 8 := by
  simp only [runAt4, Comp.cost, exprRename_cost, compRename_cost]; omega

private theorem shcr_runAt5_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D E R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (m : Comp pqAtomicOps I [A, B, C, D, E] R) :
    (runAt5 aE bE cE dE eE m).cost = m.cost + aE.cost + bE.cost + cE.cost + dE.cost + eE.cost + 10 := by
  simp only [runAt5, Comp.cost, exprRename_cost, compRename_cost]; omega

private theorem shcr_runAt6_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D E F R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (fE : Expr pqAtomicOps Γ F)
    (m : Comp pqAtomicOps I [A, B, C, D, E, F] R) :
    (runAt6 aE bE cE dE eE fE m).cost =
      m.cost + aE.cost + bE.cost + cE.cost + dE.cost + eE.cost + fE.cost + 12 := by
  simp only [runAt6, Comp.cost, exprRename_cost, compRename_cost]; omega

private theorem shcr_wrapInl_cost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ A) :
    (Comp.bind c (.ret (.inl .v0 : Expr pqAtomicOps (A :: Γ) (.sum A B)))).cost = c.cost + 4 := by
  simp only [Comp.cost, Expr.cost, Expr.v0]

private theorem shcrRoListAtomicE_cost_le' {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy shcrStTy)) :
    (shcrRoListAtomicE sE).cost ≤ sE.cost + 20 := by
  simp only [shcrRoListAtomicE, shcrGetRoE, stRo, scBase, exprRename_cost, mapExpr, Expr.cost]
  omega

private theorem shcrLiftLegArmK_cost_le_of' (S : Setup) (K_on : ℕ) {A : Ty pqAtomicSig} {P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy P))
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [shcrStTy, P] SCS)
    (hPay : payE.cost ≤ 40) (hLeg : leg.cost ≤ 8900 + 350 * K_on) :
    (shcrLiftLegArmK S payE leg).cost ≤ 19000 + 750 * K_on := by
  have hMap := mapComp_cost_eleven_mul_le tlPrimKeyInd leg
  simp only [shcrLiftLegArmK, shcr_runAt2_cost, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  omega

private theorem finSidToNatExpr_v0_cost_le' (S : Setup) {Γ : List (Ty pqAtomicSig)} :
    (finSidToNatExpr S (.v0 : Expr pqAtomicOps (_root_.ReductionDsl.sidT S :: Γ) _)).cost ≤ 40 := by
  simp only [finSidToNatExpr, Expr.cost, Expr.v0, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.cost]; norm_num [Nat.max_def]

private theorem shcrInitArmPostKH_cost_le' (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    (shcrInitArmPostKH S K_on capRo N_s opk).cost ≤
      37500 + 4000 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 7950 * K_on +
        (4420 * bits capRo + 1400) := by
  have hPre := shcrInitiatePreRoCH_cost_le S K_on opk
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrInitiatePreRoCH S K_on opk)
  have hPost := shcrInitiatePostRoCH_cost_le S K_on
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrInitiatePostRoCH S K_on)
  let G0 := embedTy shcrInitMidTy :: embedTy (.sum SCS shcrInitMidTy) ::
    .prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s))
      (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) ::
    shcrKindStTy :: (pqKeyIndCodec S).Q :: []
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd capRo (Γ := G0)
    (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0)
  have hRoList := shcrRoListAtomicE_cost_le' (Γ := G0) (.fst .v3)
  simp only [shcrInitArmPostKH, initPayToNatE, aop, shcr_runAt2_cost, shcr_runAt4_cost, Comp.cost,
    Expr.cost, Expr.v0, Expr.v1, Expr.v3, Expr.v4, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.cost] at hRo hRoList ⊢; omega

private theorem shcrInitArmPreKH_cost_le' (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    (shcrInitArmPreKH S K_on capRo N_s opk).cost ≤
      46300 + 5750 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 9200 * K_on +
        (4420 * bits capRo + 1400) := by
  let tp := tryPauseHC S K_on opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy])
    (Δ := [shcrStTy, initQTy]) .zero .zero
  have hTp : tp.cost ≤ 3902 + 556 * min K_on S.N_dh + 321 * K_on := tryPauseHC_cost_le S K_on opk
  have hTpMap := mapComp_cost_eleven_mul_le tlPrimKeyInd tp
  have hPost := shcrInitArmPostKH_cost_le' S K_on capRo N_s opk
  dsimp only [tp] at hTp hTpMap
  simp only [shcrInitArmPreKH, initPayToNatE, aop, shcr_runAt2_cost, compRename_cost, Comp.cost,
    Expr.cost, Expr.v0, Expr.v1, Expr.v3, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
    _root_.ReductionDsl.AtomicPureOp.cost]; omega

private theorem shcrAccArmPostKH_cost_le' (S : Setup) (K_on capRo N_o : ℕ) (opk : Bool) :
    (shcrAccArmPostKH S K_on capRo N_o opk).cost ≤
      56100 + 16700 * min K_on S.N_dh + 960 * K_on + (4420 * bits capRo + 1400) := by
  have hPre := shcrAcceptPreRoCH_cost_le S K_on opk
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrAcceptPreRoCH S K_on opk)
  have hPost := shcrAcceptPostRoCH_cost_le S K_on opk
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrAcceptPostRoCH S K_on opk)
  let G0 := embedTy shcrAccMidTy :: embedTy (.opt shcrAccMidTy) ::
    .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
      (.prod (.base (.fin N_o)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) ::
    shcrKindStTy :: (pqKeyIndCodec S).Q :: []
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd capRo (Γ := G0)
    (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0)
  have hRoList := shcrRoListAtomicE_cost_le' (Γ := G0) (.fst .v3)
  simp only [shcrAccArmPostKH, accPayToNatE, atomicRNoneE, aop, shcr_runAt2_cost, shcr_runAt5_cost,
    Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, pqAtomicOps,
    _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost] at hRo hRoList ⊢
  omega

private theorem shcrNonSessionArmsK_cost_le' (S : Setup) (K : ℕ) :
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrTestLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (A := .unit) (P := .unit) .unit (shcrRevDhLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrRevSessLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg K)).cost ≤ 19000 + 750 * K := by
  have h1k := initPrin1KeyB_cost_le K (Γ₁ := [keyIndStateTy, shcrStTy, .nat])
    (Γ₂ := [keyIndStateTy, shcrStTy, .nat]) (Δ := [keyIndStateTy, shcrStTy, .nat]) .zero (.succ (.succ .zero))
  have hGenAct := shcrActiveGenSpkLeg_cost_le S K
  have hL1 : (shcrInitPrin1KeyLeg K).cost ≤ 8900 + 350 * K := by
    simp only [shcrInitPrin1KeyLeg, onBase_cost, initPrinB_cost] at h1k ⊢; omega
  have hL2 : (shcrCorruptLeg K).cost ≤ 8900 + 350 * K := by
    simp only [shcrCorruptLeg, onBase_cost, corruptB_cost]; omega
  have hL3 : (shcrActiveGenSpkLeg S K).cost ≤ 8900 + 350 * K := by omega
  have hL4 : (shcrGenOpkLeg K).cost ≤ 8900 + 350 * K := by
    simp only [shcrGenOpkLeg, onBase_cost, genOpkB_cost]; omega
  have hL9 : (shcrTestLeg K).cost ≤ 8900 + 350 * K := by
    simp only [shcrTestLeg, onBase_cost, testB_cost]; omega
  have hL11 : (shcrRevDhLeg K).cost ≤ 8900 + 350 * K := by
    simp only [shcrRevDhLeg, onBase_cost, revealDhB_true_cost]; omega
  have hL12 : (shcrRevSessLeg K).cost ≤ 8900 + 350 * K := by
    simp only [shcrRevSessLeg, onBase_cost, revealB_cost]; omega
  have hL13 : shcrRegKeyLeg.cost ≤ 8900 + 350 * K := by
    simp only [shcrRegKeyLeg, onBase_cost, registerB_cost]; omega
  have hL14 : (shcrRevSpkLeg K).cost ≤ 8900 + 350 * K := by
    simp only [shcrRevSpkLeg, onBase_cost, revealSpkB_cost]; omega
  have hSid := finSidToNatExpr_v0_cost_le' S (Γ := [shcrKindStTy, (pqKeyIndCodec S).Q])
  have hPayFin1 : (aop (.finVal S.N_id) (.v0 : Expr pqAtomicOps [.base (.fin S.N_id), shcrKindStTy, (pqKeyIndCodec S).Q] _)).cost ≤ 40 := by
    simp [Expr.cost, Expr.v0, pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost]
  have hPayPair : (finPairToNatE S.N_id S.N_recv (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), shcrKindStTy, (pqKeyIndCodec S).Q] _)).cost ≤ 40 := by
    simp [finPairToNatE, aop, Expr.cost, Expr.v0, pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost]
  have hPayTriple : (finTripleToNatE S.N_id S.N_recv S.N_opk (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))), shcrKindStTy, (pqKeyIndCodec S).Q] _)).cost ≤ 40 := by
    simp [finTripleToNatE, aop, Expr.cost, Expr.v0, pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost]
  have hPayUnit : (.unit : Expr pqAtomicOps [.unit, shcrKindStTy, (pqKeyIndCodec S).Q] .unit).cost ≤ 40 := by
    simp [Expr.cost]
  have hPayV0 : (.v0 : Expr pqAtomicOps [PB 32, shcrKindStTy, (pqKeyIndCodec S).Q] (PB 32)).cost ≤ 40 := by
    simp [Expr.cost, Expr.v0]
  exact ⟨shcrLiftLegArmK_cost_le_of' S K _ _ hPayFin1 hL1,
    shcrLiftLegArmK_cost_le_of' S K _ _ hPayFin1 hL2,
    shcrLiftLegArmK_cost_le_of' S K _ _ hPayPair hL3,
    shcrLiftLegArmK_cost_le_of' S K _ _ hPayTriple hL4,
    shcrLiftLegArmK_cost_le_of' S K _ _ hSid hL9,
    shcrLiftLegArmK_cost_le_of' S K _ _ hPayUnit hL11,
    shcrLiftLegArmK_cost_le_of' S K _ _ hSid hL12,
    shcrLiftLegArmK_cost_le_of' S K _ _ hPayV0 hL13,
    shcrLiftLegArmK_cost_le_of' S K _ _ hPayPair hL14⟩

private theorem shcr1KeyKindHandlePreCH_cost_le' (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindHandlePreCH S b).cost ≤ shcrOnlineArmBudgetH f := by
  intro f
  have hMdh : min f.M_on S.N_dh = f.M_dh := rfl
  have hMsess : min f.M_on S.N_sess_tot = f.M_sess := rfl
  rcases shcrNonSessionArmsK_cost_le' S f.M_on with ⟨hA1, hA2, hA3, hA4, hA9, hA11, hA12, hA13, hA14⟩
  have hA5 := shcrInitArmPreKH_cost_le' S f.M_on f.roCap S.N_send_opk true
  have hA6 := shcrInitArmPreKH_cost_le' S f.M_on f.roCap S.N_send_no_opk false
  have hA7 := shcrAccArmPostKH_cost_le' S f.M_on f.roCap S.N_opk true
  have hA8 := shcrAccArmPostKH_cost_le' S f.M_on f.roCap S.N_no_opk false
  have hA10 := shcrRoArmK_cost_le S f.roCap
  rw [hMdh] at hA5 hA6 hA7 hA8; rw [hMsess] at hA5 hA6
  let M := shcrOnlineArmBudgetH f - 92
  have hq : (.v1 : Expr pqAtomicOps [shcrKindStTy, (pqKeyIndCodec S).Q] ((pqKeyIndCodec S).Q)).cost ≤ 2 := by
    simp [Expr.v1, Expr.cost]
  have hD := shcr_dispatchKeyIndQ_cost_le S .v1 M
    (.bind (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg f.M_on)) (.ret (.inl .v0)))
    (shcrInitArmPreKH S f.M_on f.roCap S.N_send_opk true) (shcrInitArmPreKH S f.M_on f.roCap S.N_send_no_opk false)
    (.bind (shcrAccArmPostKH S f.M_on f.roCap S.N_opk true) (.ret (.inl .v0)))
    (.bind (shcrAccArmPostKH S f.M_on f.roCap S.N_no_opk false) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrTestLeg f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrRoArmK S f.roCap) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := .unit) .unit (shcrRevDhLeg f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrRevSessLeg f.M_on)) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg) (.ret (.inl .v0)))
    (.bind (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg f.M_on)) (.ret (.inl .v0)))
    hq (by simp only [shcr_wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
    (by simp only [shcr_wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
    (by simp only [shcr_wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
    (by simp only [shcr_wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
    (by simp only [M, shcrOnlineArmBudgetH]; omega) (by simp only [M, shcrOnlineArmBudgetH]; omega)
    (by simp only [shcr_wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
    (by simp only [shcr_wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
    (by simp only [shcr_wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
    (by simp only [shcr_wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
    (by simp only [shcr_wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
    (by simp only [shcr_wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
    (by simp only [shcr_wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
    (by simp only [shcr_wrapInl_cost, M, shcrOnlineArmBudgetH]; omega)
  dsimp only [shcr1KeyKindHandlePreCH, shcrKindHandlePreCH]; dsimp only [f] at hD
  simp only [↓reduceIte, M, shcrOnlineArmBudgetH] at hD ⊢; omega

private theorem shcr1KeyKindHandlePostCH_cost_le' (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindHandlePostCH S b).cost ≤ shcrOnlineArmBudgetH f := by
  intro f
  have hMdh : min f.M_on S.N_dh = f.M_dh := rfl
  have hMsess : min f.M_on S.N_sess_tot = f.M_sess := rfl
  rcases shcrNonSessionArmsK_cost_le' S f.M_on with ⟨hA1, hA2, hA3, hA4, hA9, hA11, hA12, hA13, hA14⟩
  have hA5 := shcrInitArmPostKH_cost_le' S f.M_on f.roCap S.N_send_opk true
  have hA6 := shcrInitArmPostKH_cost_le' S f.M_on f.roCap S.N_send_no_opk false
  have hA7 := shcrAccArmPostKH_cost_le' S f.M_on f.roCap S.N_opk true
  have hA8 := shcrAccArmPostKH_cost_le' S f.M_on f.roCap S.N_no_opk false
  have hA10 := shcrRoArmK_cost_le S f.roCap
  rw [hMdh] at hA5 hA6 hA7 hA8; rw [hMsess] at hA5 hA6
  let M := shcrOnlineArmBudgetH f - 92
  have hq : (.v1 : Expr pqAtomicOps [shcrKindStTy, (pqKeyIndCodec S).Q] ((pqKeyIndCodec S).Q)).cost ≤ 2 := by
    simp [Expr.v1, Expr.cost]
  have hD := shcr_dispatchKeyIndQ_cost_le S .v1 M
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg f.M_on))
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg f.M_on))
    (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S f.M_on))
    (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg f.M_on))
    (shcrInitArmPostKH S f.M_on f.roCap S.N_send_opk true) (shcrInitArmPostKH S f.M_on f.roCap S.N_send_no_opk false)
    (shcrAccArmPostKH S f.M_on f.roCap S.N_opk true) (shcrAccArmPostKH S f.M_on f.roCap S.N_no_opk false)
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrTestLeg f.M_on))
    (shcrRoArmK S f.roCap) (shcrLiftLegArmK S (P := .unit) .unit (shcrRevDhLeg f.M_on))
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrRevSessLeg f.M_on))
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg)
    (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg f.M_on))
    hq (by simp only [M, shcrOnlineArmBudgetH]; omega) (by simp only [M, shcrOnlineArmBudgetH]; omega)
    (by simp only [M, shcrOnlineArmBudgetH]; omega) (by simp only [M, shcrOnlineArmBudgetH]; omega)
    (by simp only [M, shcrOnlineArmBudgetH]; omega) (by simp only [M, shcrOnlineArmBudgetH]; omega)
    (by simp only [M, shcrOnlineArmBudgetH]; omega) (by simp only [M, shcrOnlineArmBudgetH]; omega)
    (by simp only [M, shcrOnlineArmBudgetH]; omega) (by simp only [M, shcrOnlineArmBudgetH]; omega)
    (by simp only [M, shcrOnlineArmBudgetH]; omega) (by simp only [M, shcrOnlineArmBudgetH]; omega)
    (by simp only [M, shcrOnlineArmBudgetH]; omega) (by simp only [M, shcrOnlineArmBudgetH]; omega)
  dsimp only [shcr1KeyKindHandlePostCH, shcrKindHandlePostCH]; dsimp only [f] at hD
  simp only [↓reduceIte, M, shcrOnlineArmBudgetH] at hD ⊢; omega

private theorem shcr1KeyKindResumeCH_cost_le' (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    (shcr1KeyKindResumeCH S b).cost ≤ shcrOnlineArmBudget f := by
  intro f
  have hMdh : min f.M_on S.N_dh = f.M_dh := rfl
  have hMsess : min f.M_on S.N_sess_tot = f.M_sess := rfl
  have hPre := shcrResumePreRoC_cost_le
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd shcrResumePreRoC
  have hPost := shcrResumePostRoCH_cost_le S f.M_on
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcrResumePostRoCH S f.M_on)
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd f.roCap
    (Γ := [embedTy (.prod (_root_.SignalPqxdh.LegacyCosted.B 192)
             (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
                    (_root_.SignalPqxdh.LegacyCosted.B 32))),
           shcrKindStTy, embedTy pauseTy, .prod (PB 32) (PB 1568)])
    (shcrRoListAtomicE (.fst .v1)) (.snd .v1) (.fst .v0)
  have hRoList := shcrRoListAtomicE_cost_le'
    (Γ := [embedTy (.prod (_root_.SignalPqxdh.LegacyCosted.B 192)
             (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
                    (_root_.SignalPqxdh.LegacyCosted.B 32))),
           shcrKindStTy, embedTy pauseTy, .prod (PB 32) (PB 1568)])
    (.fst .v1)
  have hRes : (shcrKindResumeCH S f.M_on f.roCap).cost ≤
      17000 + 2200 * min f.M_on S.N_dh + 15400 * min f.M_on S.N_sess_tot + 6700 * f.M_on +
        (4420 * bits f.roCap + 1400) := by
    simp only [shcrKindResumeCH, shcr_runAt3_cost, shcr_runAt6_cost,
      Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4] at hRo hRoList ⊢
    omega
  dsimp only [shcr1KeyKindResumeCH]
  refine hRes.trans ?_
  rw [hMdh, hMsess]
  simp only [shcrOnlineArmBudget]; omega

/-- Concrete split-cost certificate for `shcrKeyInd1KeyKindAtomicProgH` (`KeyInd.shcr`). -/
def shcrKeyInd1KeyKindAtomicProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost2Cert (shcrKeyInd1KeyKindAtomicProgH S b) keyIndQueryKind (keyIndKindCounts b)
      (stepCostBudgetSplitRAM S b b.q_ro) :=
  let f := keyIndCoreFuels S b
  { cFix := (1050 + 22 * Nat.log 2 S.N_dh + 11 * f.M_on) + shcrOnlineArmBudget f +
      (100 + 23400 * f.M_on)
    cOn := shcrOnlineArmBudgetH f
    cOff := 4420 * bits f.roCap + 1850
    fix_le := by
      have hI := shcr1KeyKindInitC_cost_le_split' S b
      have hD := shcrKindChDoneC_cost_le
      have hR := shcr1KeyKindResumeCH_cost_le' S b
      have hF := shcrKindFinishC_cost_le f.M_on
      dsimp only [shcrKeyInd1KeyKindAtomicProgH, f] at hI hR hF ⊢
      omega
    pre_on_le := fun st t _ =>
      (costAtS_le_cost _ _).trans (shcr1KeyKindHandlePreCH_cost_le' S b)
    post_on_le := fun st t _ =>
      (costAtS_le_cost _ _).trans (shcr1KeyKindHandlePostCH_cost_le' S b)
    pre_off_le := fun st t ht => by
      cases t with
      | roQuery sec =>
        dsimp only [shcrKeyInd1KeyKindAtomicProgH]
        unfold shcr1KeyKindHandlePreCH shcrKindHandlePreCH
        dsimp only
        refine (dispatchKeyIndQ_ro_costAtS_le S st sec _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
        simp only [Comp.cost, Expr.cost, Expr.v0, Nat.add_assoc]
        refine (Nat.add_le_add_right (shcrRoArmK_cost_le S f.roCap) _).trans ?_
        dsimp only [f]; omega
      | _ => simp [keyIndQueryKind] at ht
    post_off_le := fun st t ht => by
      cases t with
      | roQuery sec =>
        dsimp only [shcrKeyInd1KeyKindAtomicProgH]
        unfold shcr1KeyKindHandlePostCH shcrKindHandlePostCH
        dsimp only
        refine (dispatchKeyIndQ_ro_costAtS_le S st sec _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
        refine (Nat.add_le_add_right (shcrRoArmK_cost_le S f.roCap) _).trans ?_
        dsimp only [f]; omega
      | _ => simp [keyIndQueryKind] at ht
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      have hK0 : keyIndKindCounts b 0 = f.M_on := rfl
      have hK1 : keyIndKindCounts b 1 = f.M_off := rfl
      rw [hK0, hK1]
      have hLHS : ((1050 + 22 * Nat.log 2 S.N_dh + 11 * f.M_on) + shcrOnlineArmBudget f +
          (100 + 23400 * f.M_on)) + f.M_on * shcrOnlineArmBudgetH f +
          f.M_off * (4420 * bits f.roCap + 1850) ≤
          (1150 + 22 * Nat.log 2 S.N_dh + 23411 * f.M_on) +
            (42000 + 8000 * f.M_on + f.M_on * (58000 + 10000 * f.M_on)) +
            (f.M_on + 1) * (16700 * f.M_dh + 15400 * f.M_sess) +
            (f.M_off + f.M_on + 1) * (4420 * bits f.roCap + 1850) := by
        simp only [shcrOnlineArmBudget, shcrOnlineArmBudgetH]
        nlinarith
      refine hLHS.trans ?_
      refine le_trans ?_ (le_stepCostBudgetSplit_of_lead_le two_pow_16_le_stepCostLead S b b.q_ro)
      change (1150 + 22 * Nat.log 2 S.N_dh + 23411 * f.M_on) +
          (42000 + 8000 * f.M_on + f.M_on * (58000 + 10000 * f.M_on)) +
          (f.M_on + 1) * (16700 * f.M_dh + 15400 * f.M_sess) +
          (f.M_off + f.M_on + 1) * (4420 * bits f.roCap + 1850) ≤
        2 ^ 16 * (f.M_on + 1) * (f.M_on + 1) +
          2 ^ 15 * (f.M_on + 1) * (f.M_dh + f.M_sess) +
          2 ^ 10 * (f.M_on + f.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (f.M_off + f.M_on) * (bits f.roCap + 4) +
          2 ^ 13 * f.M_off * f.M_on +
          2 ^ 11 * f.M_dh ^ 2 + 2 ^ 8 * f.M_dh * f.M_sess
      by_cases hZero : f.M_off + f.M_on = 0
      · have hOff0 : f.M_off = 0 := by omega
        have hOn0 : f.M_on = 0 := by omega
        have hDh0 : f.M_dh = 0 := by dsimp [f, keyIndCoreFuels] at hOn0 ⊢; omega
        have hSess0 : f.M_sess = 0 := by dsimp [f, keyIndCoreFuels] at hOn0 ⊢; omega
        have hCap1 : f.roCap = 1 := by dsimp [f, keyIndCoreFuels] at hOff0 hOn0 ⊢; omega
        rw [hOff0, hOn0, hDh0, hSess0, hCap1, bits_1]; omega
      · have hPos : 1 ≤ f.M_off + f.M_on := by omega
        have hCapLe : f.roCap ≤ 3 * (f.M_off + f.M_on) := by
          dsimp [f, keyIndCoreFuels] at hPos ⊢; omega
        have hBitsLe : bits f.roCap ≤ 4 * (f.M_off + f.M_on) := by
          have := bits_le_add_one f.roCap; omega
        have hAvl : (f.M_off + f.M_on + 1) * (4420 * bits f.roCap + 1850) ≤
            2 ^ 13 * (f.M_off + f.M_on) * (bits f.roCap + 4) := by nlinarith
        have hQuad : 1150 + 23411 * f.M_on + (42000 + 8000 * f.M_on + f.M_on * (58000 + 10000 * f.M_on)) ≤
            2 ^ 16 * (f.M_on + 1) * (f.M_on + 1) := by nlinarith
        have hLin : (f.M_on + 1) * (16700 * f.M_dh + 15400 * f.M_sess) ≤
            2 ^ 15 * (f.M_on + 1) * (f.M_dh + f.M_sess) := by nlinarith
        have hLog : 22 * Nat.log 2 S.N_dh ≤
            2 ^ 10 * (f.M_on + f.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) := by
          nlinarith
        nlinarith }

end KeyIndShcr

/-! ## 4. Generic `costAtS` dispatch lemmas for `dispatchAuthQ` -/

section DispatchAuthQCostAtS

open Computational.Proofs.SignalPqxdh.AtomicLift (compRename_cost)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy dispatchAuthQ)

private theorem dispatchAuthQ_v1_costAtS_kind1_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {sTy out : Ty pqAtomicSig} {S : Setup}
    (armInitPrin  : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (armCorrupt   : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (armGenSpk    : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out)
    (armGenOpk    : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out)
    (armSendOpk   : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armSendNoOpk : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRecvOpk   : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRecvNoOpk : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRo        : Comp pqAtomicOps I (PB 192 :: [sTy, authQueryAtomicTy]) out)
    (armRoRoot    : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out)
    (armRevealDh  : Comp pqAtomicOps I (.unit :: [sTy, authQueryAtomicTy]) out)
    (armRegister  : Comp pqAtomicOps I (PB 32 :: [sTy, authQueryAtomicTy]) out)
    (s : sTy.denote) (q : AuthQuery S) {B₁ : ℕ}
    (hk : authQueryKind q = 1) (hRo : armRo.cost ≤ B₁) (hRoRoot : armRoRoot.cost ≤ B₁) :
    costAtS (dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister)
        (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B₁ + 20 := by
  let prog := dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
    armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister
  cases q with
  | roQuery sec =>
    have hD : DispatchesToS prog (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil)) 18 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 18 ≤ 20)
    simp only [compRename_cost] at hL
    exact hL.trans (Nat.add_le_add_right hRo 20)
  | roRootQuery rk dh =>
    have hD : DispatchesToS prog
        (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)) 20 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (Nat.le_refl 20)
    simp only [compRename_cost] at hL
    exact hL.trans (Nat.add_le_add_right hRoRoot 20)
  | _ => simp [authQueryKind] at hk

private theorem dispatchAuthQ_v1_costAtS_kind0_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {sTy out : Ty pqAtomicSig} {S : Setup}
    (armInitPrin  : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (armCorrupt   : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (armGenSpk    : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out)
    (armGenOpk    : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out)
    (armSendOpk   : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armSendNoOpk : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRecvOpk   : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRecvNoOpk : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRo        : Comp pqAtomicOps I (PB 192 :: [sTy, authQueryAtomicTy]) out)
    (armRoRoot    : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out)
    (armRevealDh  : Comp pqAtomicOps I (.unit :: [sTy, authQueryAtomicTy]) out)
    (armRegister  : Comp pqAtomicOps I (PB 32 :: [sTy, authQueryAtomicTy]) out)
    (s : sTy.denote) (q : AuthQuery S) {B₀ : ℕ}
    (hk : authQueryKind q = 0)
    (hInit : armInitPrin.cost ≤ B₀) (hCorr : armCorrupt.cost ≤ B₀)
    (hSpk : armGenSpk.cost ≤ B₀) (hOpk : armGenOpk.cost ≤ B₀)
    (hSO : armSendOpk.cost ≤ B₀) (hSN : armSendNoOpk.cost ≤ B₀)
    (hRO : armRecvOpk.cost ≤ B₀) (hRN : armRecvNoOpk.cost ≤ B₀)
    (hRev : armRevealDh.cost ≤ B₀) (hReg : armRegister.cost ≤ B₀) :
    costAtS (dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister)
        (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B₀ + 22 := by
  let prog := dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
    armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister
  cases q with
  | initPrin u =>
    have hD : DispatchesToS prog (.cons s (.cons ((authCodec S).qenc (.initPrin u)) .nil)) 2 _ _ :=
      DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    exact (costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 2 ≤ 22)).trans
      (Nat.add_le_add_right hInit 22)
  | corruptIK u =>
    have hD : DispatchesToS prog (.cons s (.cons ((authCodec S).qenc (.corruptIK u)) .nil)) 4 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 4 ≤ 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hCorr 22)
  | genSPK u j =>
    have hD : DispatchesToS prog (.cons s (.cons ((authCodec S).qenc (.genSPK u j)) .nil)) 6 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 6 ≤ 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hSpk 22)
  | genOPK u j o =>
    have hD : DispatchesToS prog (.cons s (.cons ((authCodec S).qenc (.genOPK u j o)) .nil)) 8 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 8 ≤ 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hOpk 22)
  | sendOPK u i bu m0 m1 =>
    have hD : DispatchesToS prog
        (.cons s (.cons ((authCodec S).qenc (.sendOPK u i bu m0 m1)) .nil)) 10 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 10 ≤ 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hSO 22)
  | sendNoOPK u i bu m0 m1 =>
    have hD : DispatchesToS prog
        (.cons s (.cons ((authCodec S).qenc (.sendNoOPK u i bu m0 m1)) .nil)) 12 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 12 ≤ 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hSN 22)
  | recvOPK k j o msg =>
    have hD : DispatchesToS prog
        (.cons s (.cons ((authCodec S).qenc (.recvOPK k j o msg)) .nil)) 14 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 14 ≤ 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hRO 22)
  | recvNoOPK k j l msg =>
    have hD : DispatchesToS prog
        (.cons s (.cons ((authCodec S).qenc (.recvNoOPK k j l msg)) .nil)) 16 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 16 ≤ 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hRN 22)
  | roQuery _ | roRootQuery _ _ => simp [authQueryKind] at hk
  | revealDhSecrets =>
    have hD : DispatchesToS prog (.cons s (.cons ((authCodec S).qenc .revealDhSecrets) .nil)) 22 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (Nat.le_refl 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hRev 22)
  | registerKey sk =>
    have hD : DispatchesToS prog (.cons s (.cons ((authCodec S).qenc (.registerKey sk)) .nil)) 22 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (Nat.le_refl 22)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hReg 22)

end DispatchAuthQCostAtS

/-! ## 5. `Auth` `sig` and `gdh` (`a1s2KindProgH`, `a1g2KindProgH`) -/

section AuthSigGdh

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1gArm_initPrin a1gArm_corrupt a1gArm_genSPK a1gArm_genOPK a1gArm_recv a1gArm_roQuery
   a1gArm_roRootQuery a1gArm_revealDh a1gArm_registerKey
   a1sArm_initPrin a1sArm_corrupt a1sArm_genSPK a1sArm_genOPK a1sArm_recv a1sArm_roQuery
   a1sArm_roRootQuery a1sArm_revealDh a1sArm_registerKey)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
  (authKind1ArmCostBound a1gArm_roQuery_cost_le a1sArm_roQuery_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost
  (a1gArm_roRootQueryH_cost_le a1sArm_roRootQueryH_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
  (a1g2Kind0ArmCostBound a1s2Kind0ArmCostBound
   a1gArm_initPrin_cost_le a1gArm_corrupt_cost_le a1gArm_genOPK_cost_le
   a1gArm_recv_cost_le a1gArm_revealDh_cost_le a1gArm_registerKey_cost_le
   a1sArm_initPrin_cost_le a1sArm_corrupt_cost_le a1sArm_genOPK_cost_le
   a1sArm_recv_cost_le a1sArm_revealDh_cost_le a1sArm_registerKey_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCostOn
  (a1g2Kind0ArmCostBoundH a1s2Kind0ArmCostBoundH
   a1gArm_genSPKH_cost_le a1sArm_genSPKH_cost_le a1gArm_sendH_cost_le a1sArm_sendH_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
  (a1g2KindInit_cost_le a1s2KindInit_cost_le a1g2KindFinish_cost_le a1s2KindFinish_cost_le
   auth_kind_split_budget_le)

/-- Concrete split-cost certificate for `a1s2KindProgH` (`Auth.sig`). -/
def a1s2KindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (a1s2KindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (1800 + 25 * Nat.log 2 S.N_dh) + 4000
    cOn := 1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200026
    cOff := 4500 * bits F.K_cap + 1375 * F.K_on + 6026
    fix_le := Nat.add_le_add (a1s2KindInit_cost_le S b) a1s2KindFinish_cost_le
    on_le := fun st t ht => by
      have h0 : a1s2Kind0ArmCostBound S F ≤
          1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 := by
        dsimp only [a1s2Kind0ArmCostBound]; omega
      have h0H : a1s2Kind0ArmCostBoundH S F ≤
          1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 := by
        dsimp only [a1s2Kind0ArmCostBoundH]; omega
      dsimp only [a1s2KindProgH, a1s2KindHandleH]
      exact (dispatchAuthQ_v1_costAtS_kind0_le _ _ _ _ _ _ _ _ _ _ _ _ st t ht
        ((a1sArm_initPrin_cost_le S F).trans h0)
        ((a1sArm_corrupt_cost_le S F).trans h0)
        ((a1sArm_genSPKH_cost_le S F).trans h0H)
        ((a1sArm_genOPK_cost_le S F).trans h0)
        ((a1sArm_sendH_cost_le S F true).trans h0H)
        ((a1sArm_sendH_cost_le S F false).trans h0H)
        ((a1sArm_recv_cost_le S F true).trans h0)
        ((a1sArm_recv_cost_le S F false).trans h0)
        ((a1sArm_revealDh_cost_le S F).trans h0)
        ((a1sArm_registerKey_cost_le S F).trans h0)).trans (by omega)
    off_le := fun st t ht => by
      have h1 : authKind1ArmCostBound F ≤ 4500 * bits F.K_cap + 1375 * F.K_on + 6000 := by
        dsimp only [authKind1ArmCostBound]; omega
      dsimp only [a1s2KindProgH, a1s2KindHandleH]
      exact (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st t ht
        ((a1sArm_roQuery_cost_le F).trans h1)
        ((a1sArm_roRootQueryH_cost_le F).trans h1)).trans (by omega)
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      have hB := auth_kind_split_budget_le S b
      have hK0 : authKindCounts b 0 = F.M_on := rfl
      have hK1 : authKindCounts b 1 = F.M_off := rfl
      rw [hK0, hK1]
      dsimp only [F] at hB ⊢
      refine le_trans ?_ hB
      have hOn := Nat.mul_le_mul_left (AuthKindFuels.ofBudget S b).M_on
        (show 1800 * (AuthKindFuels.ofBudget S b).K_ro +
            40000 * (AuthKindFuels.ofBudget S b).K_on +
            30000 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh + 200026 ≤
          1800 * (AuthKindFuels.ofBudget S b).K_ro +
            40000 * (AuthKindFuels.ofBudget S b).K_on +
            30000 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh + 200000 + 58 by omega)
      have hOff := Nat.mul_le_mul_left (AuthKindFuels.ofBudget S b).M_off
        (show 4500 * bits (AuthKindFuels.ofBudget S b).K_cap +
            1375 * (AuthKindFuels.ofBudget S b).K_on + 6026 ≤
          4500 * bits (AuthKindFuels.ofBudget S b).K_cap +
            1375 * (AuthKindFuels.ofBudget S b).K_on + 6000 + 58 by omega)
      omega }

/-- Concrete split-cost certificate for `a1g2KindProgH` (`Auth.gdh`). -/
def a1g2KindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (a1g2KindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (1800 + 25 * Nat.log 2 S.N_dh) +
      (2400 + 2400 * F.M_off + 2100 * F.M_dh + 2100 * F.M_sess +
        420 * (F.M_on * F.M_dh) + 420 * (F.M_on * F.M_sess) +
        420 * F.M_dh ^ 2 + 105 * (F.M_dh * F.M_sess))
    cOn := 1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200026
    cOff := 4500 * bits F.K_cap + 1375 * F.K_on + 6026
    fix_le := Nat.add_le_add (a1g2KindInit_cost_le S b) (a1g2KindFinish_cost_le S b)
    on_le := fun st t ht => by
      have h0 : a1g2Kind0ArmCostBound S F ≤
          1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 := by
        dsimp only [a1g2Kind0ArmCostBound]; omega
      have h0H : a1g2Kind0ArmCostBoundH S F ≤
          1800 * F.K_ro + 40000 * F.K_on + 30000 * min F.K_on S.N_dh + 200000 := by
        dsimp only [a1g2Kind0ArmCostBoundH]; omega
      dsimp only [a1g2KindProgH, a1g2KindHandleH]
      exact (dispatchAuthQ_v1_costAtS_kind0_le _ _ _ _ _ _ _ _ _ _ _ _ st t ht
        ((a1gArm_initPrin_cost_le S F).trans h0)
        ((a1gArm_corrupt_cost_le S F).trans h0)
        ((a1gArm_genSPKH_cost_le S F).trans h0H)
        ((a1gArm_genOPK_cost_le S F).trans h0)
        ((a1gArm_sendH_cost_le S F true).trans h0H)
        ((a1gArm_sendH_cost_le S F false).trans h0H)
        ((a1gArm_recv_cost_le S F true).trans h0)
        ((a1gArm_recv_cost_le S F false).trans h0)
        ((a1gArm_revealDh_cost_le S F).trans h0)
        ((a1gArm_registerKey_cost_le S F).trans h0)).trans (by omega)
    off_le := fun st t ht => by
      have h1 : authKind1ArmCostBound F ≤ 4500 * bits F.K_cap + 1375 * F.K_on + 6000 := by
        dsimp only [authKind1ArmCostBound]; omega
      dsimp only [a1g2KindProgH, a1g2KindHandleH]
      exact (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st t ht
        ((a1gArm_roQuery_cost_le F).trans h1)
        ((a1gArm_roRootQueryH_cost_le F).trans h1)).trans (by omega)
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      have hB := auth_kind_split_budget_le S b
      have hK0 : authKindCounts b 0 = F.M_on := rfl
      have hK1 : authKindCounts b 1 = F.M_off := rfl
      rw [hK0, hK1]
      dsimp only [F] at hB ⊢
      refine le_trans ?_ hB
      have hOn := Nat.mul_le_mul_left (AuthKindFuels.ofBudget S b).M_on
        (show 1800 * (AuthKindFuels.ofBudget S b).K_ro +
            40000 * (AuthKindFuels.ofBudget S b).K_on +
            30000 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh + 200026 ≤
          1800 * (AuthKindFuels.ofBudget S b).K_ro +
            40000 * (AuthKindFuels.ofBudget S b).K_on +
            30000 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh + 200000 + 58 by omega)
      have hOff := Nat.mul_le_mul_left (AuthKindFuels.ofBudget S b).M_off
        (show 4500 * bits (AuthKindFuels.ofBudget S b).K_cap +
            1375 * (AuthKindFuels.ofBudget S b).K_on + 6026 ≤
          4500 * bits (AuthKindFuels.ofBudget S b).K_cap +
            1375 * (AuthKindFuels.ofBudget S b).K_on + 6000 + 58 by omega)
      omega }

/-- The concrete online constant of `a1g2KindProgH_splitCert`. -/
theorem a1g2KindProgH_splitCert_cOn (S : Setup) (b : QueryBudget) :
    (a1g2KindProgH_splitCert S b).cOn =
      1800 * (AuthKindFuels.ofBudget S b).K_ro + 40000 * (AuthKindFuels.ofBudget S b).K_on +
        30000 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh + 200026 := by
  unfold a1g2KindProgH_splitCert; rfl

/-- The concrete offline constant of `a1g2KindProgH_splitCert`. -/
theorem a1g2KindProgH_splitCert_cOff (S : Setup) (b : QueryBudget) :
    (a1g2KindProgH_splitCert S b).cOff =
      4500 * bits (AuthKindFuels.ofBudget S b).K_cap +
        1375 * (AuthKindFuels.ofBudget S b).K_on + 6026 := by
  unfold a1g2KindProgH_splitCert; rfl

end AuthSigGdh

/-! ## 6. `Auth` `ck`, `mk`, `int`, `cpa`, and `shcr` -/

section AuthCoreArms

open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim aiPrfMk aiPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBaseShadowArmC roRootBaseShadowArmC roFixedShadowArmC roRootFixedShadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (roBaseShadowArmC_cost_le roRootBaseShadowArmC_cost_le roFixedShadowArmC_cost_le
   roRootFixedShadowArmC_cost_le avl_split_budget_le avl_split_budget_twoStage_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
  (shadowArmC_cost shadowInitC_cost shadowFstC_cost)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shA ckRebuildE mkRebuildE hmRebuildE cpaRebuildE
   prfCkKindHandleC prfMkKindHandleC prfHmacKindHandleC
   cpaKindHandlePreC cpaKindHandlePostC shcrKindHandlePreC shcrKindHandlePostC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
  (ofBudget_M_dh_le_M_on
   prfCkKindInitC_cost_le prfCkKindHandleC_cost_le prfCkKindFinishC_cost_le
   prfMkKindInitC_cost_le prfMkKindHandleC_cost_le prfMkKindFinishC_cost_le
   prfHmacKindInitC_cost_le prfHmacKindHandleC_cost_le prfHmacKindFinishC_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH
  (cpaKindInitC_cost_le cpaKindHandlePreC_cost_le cpaKindChDoneC_cost_le cpaKindResumeC_cost_le
   cpaKindHandlePostC_cost_le cpaKindFinishC_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
  (shcrKindInitC_cost_le shcrKindHandlePreC_cost_le shcrKindChDoneC_cost_le
   shcrKindFinishC_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH
  (shcrKindHandlePostC_cost_le shcrKindResumeC_cost_le)

private theorem shArm_cost_le' {ι : Type} {T : _root_.OracleSpec ι}
    {I : Iface pqAtomicSig T} {a σR r : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)} {m : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)}
    {B : ℕ} (hm : m.cost ≤ B) :
    (shadowArmC (sh := shA) m).cost ≤ B + 14 := by
  rw [shadowArmC_cost]; omega

private theorem prfCk_ro_costAtS_le (S : Setup) (F : AuthKindFuels)
    (st : (prfCk1KeyKindProgH S ⟨0, 0, 0, 0⟩).σ.denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    costAtS (prfCkKindHandleC S F) (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1750 := by
  unfold prfCkKindHandleC; dsimp only
  refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st q
    (B₁ := 4420 * bits F.K_cap + 1644) hk ?_ ?_).trans (by omega)
  · refine (shArm_cost_le' (B := 4420 * bits F.K_cap + 1630) ?_).trans (by omega)
    simp only [Comp.cost, Nat.add_assoc]
    refine (Nat.add_le_add_right (roFixedShadowArmC_cost_le aiAuthPrim F.K_cap _ _) _).trans ?_
    simp only [ckRebuildE, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega
  · refine (shArm_cost_le' (B := 4420 * bits F.K_cap + 1630) ?_).trans (by omega)
    simp only [Comp.cost, Nat.add_assoc]
    refine (Nat.add_le_add_right (roRootFixedShadowArmC_cost_le aiAuthPrim F.K_cap _ _) _).trans ?_
    simp only [ckRebuildE, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega

/-- Concrete split-cost certificate for `prfCk1KeyKindProgH` (`Auth.ck`). -/
def prfCk1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (prfCk1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (1100 + 2 * Nat.log 2 S.N_sess_tot) +
      (204 + 620 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)
    cOn := 125000 + 20300 * F.K_on + 42000 * min F.K_on S.N_dh + 797 * F.K_ro +
      (8500 * bits F.K_cap + 2162)
    cOff := 4420 * bits F.K_cap + 1750
    fix_le := by
      have hI := prfCkKindInitC_cost_le S b
      have hF := prfCkKindFinishC_cost_le S F
      have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      rw [hMdh, hKon] at hF
      simp only [prfCk1KeyKindProgH, shadowInitC_cost, shadowFstC_cost, Expr.cost]
      dsimp only [F] at hF ⊢; omega
    on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (prfCkKindHandleC_cost_le S F)
    off_le := fun st t ht => prfCk_ro_costAtS_le S F st t ht
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
      have hMdhOn : F.M_dh ≤ F.M_on := ofBudget_M_dh_le_M_on S b
      have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
          F.M_on * (8500 * bits F.K_cap + 2100) ≤
        2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
        avl_split_budget_le F.M_on F.M_off
      have hK0 : authKindCounts b 0 = F.M_on := rfl
      have hK1 : authKindCounts b 1 = F.M_off := rfl
      rw [hK0, hK1, hKdh, hKon]
      have hOn : F.M_on * (125000 + 20300 * F.M_on + 42000 * F.M_dh + 797 * F.K_ro +
            (8500 * bits F.K_cap + 2162)) ≤
          F.M_on * (125062 + 30329 * F.M_on + 32768 * F.M_dh + 797 * F.M_off +
            (8500 * bits F.K_cap + 2100)) :=
        Nat.mul_le_mul_left F.M_on (by omega)
      refine le_trans ?_ (le_stepCostBudgetSplit_of_lead_le stepCostLead_floor_le S b
        (b.q_ro + b.q_roRoot))
      change ((1100 + 2 * Nat.log 2 S.N_sess_tot) +
          (204 + 620 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)) +
        F.M_on * (125000 + 20300 * F.M_on + 42000 * F.M_dh + 797 * F.K_ro +
          (8500 * bits F.K_cap + 2162)) +
        F.M_off * (4420 * bits F.K_cap + 1750) ≤
        498016 * (F.M_on + 1) * (F.M_on + 1) +
          2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
          2 ^ 13 * F.M_off * F.M_on +
          2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
      nlinarith }

private theorem prfMk_ro_costAtS_le (S : Setup) (F : AuthKindFuels)
    (st : (prfMsgKeys1KeyKindProgH S ⟨0, 0, 0, 0⟩).σ.denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    costAtS (prfMkKindHandleC S F) (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1750 := by
  unfold prfMkKindHandleC; dsimp only
  refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st q
    (B₁ := 4420 * bits F.K_cap + 1644) hk ?_ ?_).trans (by omega)
  · refine (shArm_cost_le' (B := 4420 * bits F.K_cap + 1630) ?_).trans (by omega)
    simp only [Comp.cost, Nat.add_assoc]
    refine (Nat.add_le_add_right (roFixedShadowArmC_cost_le aiPrfMk F.K_cap _ _) _).trans ?_
    simp only [mkRebuildE, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega
  · refine (shArm_cost_le' (B := 4420 * bits F.K_cap + 1630) ?_).trans (by omega)
    simp only [Comp.cost, Nat.add_assoc]
    refine (Nat.add_le_add_right (roRootFixedShadowArmC_cost_le aiPrfMk F.K_cap _ _) _).trans ?_
    simp only [mkRebuildE, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega

/-- Concrete split-cost certificate for `prfMsgKeys1KeyKindProgH` (`Auth.mk`). -/
def prfMsgKeys1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (prfMsgKeys1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (1100 + 4 * Nat.log 2 S.N_sess_tot) +
      (204 + 620 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)
    cOn := 209500 + 20300 * F.K_on + 73500 * min F.K_on S.N_dh + 797 * F.K_ro +
      (8500 * bits F.K_cap + 2375)
    cOff := 4420 * bits F.K_cap + 1750
    fix_le := by
      have hI := prfMkKindInitC_cost_le S b
      have hF := prfMkKindFinishC_cost_le S F
      have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      rw [hMdh, hKon] at hF
      simp only [prfMsgKeys1KeyKindProgH, shadowInitC_cost, shadowFstC_cost, Expr.cost]
      dsimp only [F] at hF ⊢; omega
    on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (prfMkKindHandleC_cost_le S F)
    off_le := fun st t ht => prfMk_ro_costAtS_le S F st t ht
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hMdhOn : F.M_dh ≤ F.M_on := ofBudget_M_dh_le_M_on S b
      have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
      have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
          F.M_on * (8500 * bits F.K_cap + 2100) ≤
        2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
        avl_split_budget_le F.M_on F.M_off
      have hK0 : authKindCounts b 0 = F.M_on := rfl
      have hK1 : authKindCounts b 1 = F.M_off := rfl
      rw [hK0, hK1, hKdh, hKon]
      have hOn : F.M_on * (209500 + 20300 * F.M_on + 73500 * F.M_dh + 797 * F.K_ro +
            (8500 * bits F.K_cap + 2375)) ≤
          F.M_on * (209775 + 61829 * F.M_on + 32768 * F.M_dh + 797 * F.M_off +
            (8500 * bits F.K_cap + 2100)) :=
        Nat.mul_le_mul_left F.M_on (by omega)
      refine le_trans ?_ (le_stepCostBudgetSplit_of_lead_le stepCostLead_floor_le S b
        (b.q_ro + b.q_roRoot))
      change ((1100 + 4 * Nat.log 2 S.N_sess_tot) +
          (204 + 620 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)) +
        F.M_on * (209500 + 20300 * F.M_on + 73500 * F.M_dh + 797 * F.K_ro +
          (8500 * bits F.K_cap + 2375)) +
        F.M_off * (4420 * bits F.K_cap + 1750) ≤
        498016 * (F.M_on + 1) * (F.M_on + 1) +
          2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
          2 ^ 13 * F.M_off * F.M_on +
          2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
      nlinarith }

private theorem prfHmac_ro_costAtS_le (S : Setup) (F : AuthKindFuels)
    (st : (prfHmac1KeyKindProgH S ⟨0, 0, 0, 0⟩).σ.denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    costAtS (prfHmacKindHandleC S F) (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1750 := by
  unfold prfHmacKindHandleC; dsimp only
  refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st q
    (B₁ := 4420 * bits F.K_cap + 1644) hk ?_ ?_).trans (by omega)
  · refine (shArm_cost_le' (B := 4420 * bits F.K_cap + 1630) ?_).trans (by omega)
    simp only [Comp.cost, Nat.add_assoc]
    refine (Nat.add_le_add_right (roFixedShadowArmC_cost_le aiPrfHmac F.K_cap _ _) _).trans ?_
    simp only [hmRebuildE, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega
  · refine (shArm_cost_le' (B := 4420 * bits F.K_cap + 1630) ?_).trans (by omega)
    simp only [Comp.cost, Nat.add_assoc]
    refine (Nat.add_le_add_right (roRootFixedShadowArmC_cost_le aiPrfHmac F.K_cap _ _) _).trans ?_
    simp only [hmRebuildE, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega

/-- Concrete split-cost certificate for `prfHmac1KeyKindProgH` (`Auth.int`). -/
def prfHmac1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (prfHmac1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (1100 + 4 * Nat.log 2 S.N_sess_tot) +
      (104 + 52090 * F.M_on + 208035 * F.M_on ^ 2)
    cOn := 1024000 + 162000 * F.K_on + 3300 * min F.K_on S.N_dh + 15500 * min F.K_on S.N_sess_tot +
      1111 * F.K_ro + (8500 * bits F.K_cap + 2080)
    cOff := 4420 * bits F.K_cap + 1750
    fix_le := by
      have hI := prfHmacKindInitC_cost_le S b
      have hF := prfHmacKindFinishC_cost_le F
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      rw [hKon] at hF
      simp only [prfHmac1KeyKindProgH, shadowInitC_cost, shadowFstC_cost, Expr.cost]
      dsimp only [F] at hF ⊢; omega
    on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (prfHmacKindHandleC_cost_le S F)
    off_le := fun st t ht => prfHmac_ro_costAtS_le S F st t ht
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hKsess : min F.K_on S.N_sess_tot = F.M_sess := AuthKindFuels.min_K_on_N_sess_tot S b
      have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
      have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
          F.M_on * (8500 * bits F.K_cap + 2100) ≤
        2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
        avl_split_budget_le F.M_on F.M_off
      have hK0 : authKindCounts b 0 = F.M_on := rfl
      have hK1 : authKindCounts b 1 = F.M_off := rfl
      rw [hK0, hK1, hKdh, hKsess, hKon]
      have hOn : F.M_on * (1024000 + 162000 * F.M_on + 3300 * F.M_dh + 15500 * F.M_sess +
            1111 * F.K_ro + (8500 * bits F.K_cap + 2080)) ≤
          F.M_on * (1024000 + 163111 * F.M_on + 3300 * F.M_dh + 15500 * F.M_sess +
            1111 * F.M_off + (8500 * bits F.K_cap + 2100)) :=
        Nat.mul_le_mul_left F.M_on (by omega)
      have hMM : F.M_on ≤ F.M_on ^ 2 := Nat.le_self_pow (by decide) _
      refine le_trans ?_ (le_stepCostBudgetSplit_of_lead_le stepCostLead_floor_le S b
        (b.q_ro + b.q_roRoot))
      change ((1100 + 4 * Nat.log 2 S.N_sess_tot) +
          (104 + 52090 * F.M_on + 208035 * F.M_on ^ 2)) +
        F.M_on * (1024000 + 162000 * F.M_on + 3300 * F.M_dh + 15500 * F.M_sess +
          1111 * F.K_ro + (8500 * bits F.K_cap + 2080)) +
        F.M_off * (4420 * bits F.K_cap + 1750) ≤
        498016 * (F.M_on + 1) * (F.M_on + 1) +
          2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
          2 ^ 13 * F.M_off * F.M_on +
          2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
      nlinarith }

private theorem cpaPre_ro_costAtS_le (S : Setup) (F : AuthKindFuels)
    (st : (aeadCpa1KeyKindProgH S ⟨0, 0, 0, 0⟩).σ.denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    costAtS (cpaKindHandlePreC S F) (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1750 := by
  unfold cpaKindHandlePreC; dsimp only
  refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st q
    (B₁ := 4420 * bits F.K_cap + 1648) hk ?_ ?_).trans (by omega)
  · simp only [Comp.cost, Expr.cost, Expr.v0, Nat.add_assoc]
    refine (Nat.add_le_add_right (shArm_cost_le' (B := 4420 * bits F.K_cap + 1630) ?_) _).trans (by omega)
    simp only [Comp.cost, Nat.add_assoc]
    refine (Nat.add_le_add_right (roFixedShadowArmC_cost_le aiAuthPrim F.K_cap _ _) _).trans ?_
    simp only [cpaRebuildE, Expr.cost, Expr.v1, Expr.v2]; omega
  · simp only [Comp.cost, Expr.cost, Expr.v0, Nat.add_assoc]
    refine (Nat.add_le_add_right (shArm_cost_le' (B := 4420 * bits F.K_cap + 1630) ?_) _).trans (by omega)
    simp only [Comp.cost, Nat.add_assoc]
    refine (Nat.add_le_add_right (roRootFixedShadowArmC_cost_le aiAuthPrim F.K_cap _ _) _).trans ?_
    simp only [cpaRebuildE, Expr.cost, Expr.v1, Expr.v2]; omega

private theorem cpaPost_ro_costAtS_le (S : Setup) (F : AuthKindFuels)
    (st : (aeadCpa1KeyKindProgH S ⟨0, 0, 0, 0⟩).σ.denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    costAtS (cpaKindHandlePostC S F) (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1750 := by
  unfold cpaKindHandlePostC; dsimp only
  refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st q
    (B₁ := 4420 * bits F.K_cap + 1644) hk ?_ ?_).trans (by omega)
  · refine (shArm_cost_le' (B := 4420 * bits F.K_cap + 1630) ?_).trans (by omega)
    simp only [Comp.cost, Nat.add_assoc]
    refine (Nat.add_le_add_right (roFixedShadowArmC_cost_le aiAuthPrim F.K_cap _ _) _).trans ?_
    simp only [cpaRebuildE, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega
  · refine (shArm_cost_le' (B := 4420 * bits F.K_cap + 1630) ?_).trans (by omega)
    simp only [Comp.cost, Nat.add_assoc]
    refine (Nat.add_le_add_right (roRootFixedShadowArmC_cost_le aiAuthPrim F.K_cap _ _) _).trans ?_
    simp only [cpaRebuildE, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega

/-- Concrete split-cost certificate for `aeadCpa1KeyKindProgH` (`Auth.cpa`). -/
def aeadCpa1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost2Cert (aeadCpa1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (1100 + 2 * Nat.log 2 S.N_sess_tot) + 25004 + 38800 +
      (204 + 620 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)
    cOn := 137100 + 6100 * F.K_on + 2400 * min F.K_on S.N_dh + 11300 * min F.K_on S.N_sess_tot +
      797 * F.K_ro + (8500 * bits F.K_cap + 2430)
    cOff := 4420 * bits F.K_cap + 1750
    fix_le := by
      have hI := cpaKindInitC_cost_le S b
      have hD := cpaKindChDoneC_cost_le
      have hR := cpaKindResumeC_cost_le S
      have hF := cpaKindFinishC_cost_le S F
      have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      rw [hMdh, hKon] at hF
      simp only [aeadCpa1KeyKindProgH, shadowInitC_cost, shadowFstC_cost, Expr.cost]
      dsimp only [F] at hF ⊢; omega
    pre_on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (cpaKindHandlePreC_cost_le S F)
    post_on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (cpaKindHandlePostC_cost_le S F)
    pre_off_le := fun st t ht => cpaPre_ro_costAtS_le S F st t ht
    post_off_le := fun st t ht => cpaPost_ro_costAtS_le S F st t ht
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
      have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hMsess : min F.K_on S.N_sess_tot = F.M_sess := AuthKindFuels.min_K_on_N_sess_tot S b
      have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
          F.M_on * (8500 * bits F.K_cap + 2100) ≤
        2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
        avl_split_budget_le F.M_on F.M_off
      have hK0 : authKindCounts b 0 = F.M_on := rfl
      have hK1 : authKindCounts b 1 = F.M_off := rfl
      rw [hK0, hK1, hMdh, hMsess, hKon]
      have hOn : F.M_on * (137100 + 6100 * F.M_on + 2400 * F.M_dh + 11300 * F.M_sess +
            797 * F.K_ro + (8500 * bits F.K_cap + 2430)) ≤
          F.M_on * (137430 + 6897 * F.M_on + 2400 * F.M_dh + 11300 * F.M_sess + 797 * F.M_off +
            (8500 * bits F.K_cap + 2100)) :=
        Nat.mul_le_mul_left F.M_on (by omega)
      refine le_trans ?_ (le_stepCostBudgetSplit_of_lead_le stepCostLead_floor_le S b
        (b.q_ro + b.q_roRoot))
      change ((1100 + 2 * Nat.log 2 S.N_sess_tot) + 25004 + 38800 +
          (204 + 620 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)) +
        F.M_on * (137100 + 6100 * F.M_on + 2400 * F.M_dh + 11300 * F.M_sess +
          797 * F.K_ro + (8500 * bits F.K_cap + 2430)) +
        F.M_off * (4420 * bits F.K_cap + 1750) ≤
        498016 * (F.M_on + 1) * (F.M_on + 1) +
          2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
          2 ^ 13 * F.M_off * F.M_on +
          2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
      nlinarith }

private theorem shcrAuthPre_ro_costAtS_le (S : Setup) (F : AuthKindFuels)
    (st : (shcrAuth1KeyKindProgH S ⟨0, 0, 0, 0⟩).σ.denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    costAtS (shcrKindHandlePreC S F) (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1750 := by
  dsimp only [shcrKindHandlePreC]
  refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st q
    (B₁ := 4420 * bits F.K_cap + 1630) hk ?_ ?_).trans (by omega)
  · simp only [Comp.cost, Nat.add_assoc]
    refine (Nat.add_le_add_right (roBaseShadowArmC_cost_le aiAuthPrim F.K_cap _ _) _).trans ?_
    simp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega
  · simp only [Comp.cost, Nat.add_assoc]
    refine (Nat.add_le_add_right (roRootBaseShadowArmC_cost_le aiAuthPrim F.K_cap _ _) _).trans ?_
    simp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega

private theorem shcrAuthPost_ro_costAtS_le (S : Setup) (F : AuthKindFuels)
    (st : (shcrAuth1KeyKindProgH S ⟨0, 0, 0, 0⟩).σ.denote) (q : AuthQuery S)
    (hk : authQueryKind q = 1) :
    costAtS (shcrKindHandlePostC S F) (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      4420 * bits F.K_cap + 1750 := by
  dsimp only [shcrKindHandlePostC]
  refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st q
    (B₁ := 4420 * bits F.K_cap + 1630) hk ?_ ?_).trans (by omega)
  · simp only [Comp.cost, Nat.add_assoc]
    refine (Nat.add_le_add_right (roBaseShadowArmC_cost_le aiAuthPrim F.K_cap _ _) _).trans ?_
    simp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega
  · simp only [Comp.cost, Nat.add_assoc]
    refine (Nat.add_le_add_right (roRootBaseShadowArmC_cost_le aiAuthPrim F.K_cap _ _) _).trans ?_
    simp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega

/-- Concrete split-cost certificate for `shcrAuth1KeyKindProgH` (`Auth.shcr`). -/
def shcrAuth1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost2Cert (shcrAuth1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (1200 + 8 * Nat.log 2 S.N_dh + 8 * Nat.log 2 S.N_sess_tot) + 100 +
      (121500 + 6000 * F.K_on1 + 797 * F.K_ro + (8500 * bits F.K_cap + 2100)) +
      (200 + 18000 * F.M_on)
    cOn := 164522 + 6000 * F.K_on + 3200 * min F.K_on S.N_dh + 797 * F.K_ro +
      (8500 * bits F.K_cap + 2080)
    cOff := 4420 * bits F.K_cap + 1750
    fix_le := by
      have hI := shcrKindInitC_cost_le S b
      have hD := shcrKindChDoneC_cost_le S F
      have hR := shcrKindResumeC_cost_le S F
      have hF := shcrKindFinishC_cost_le S F
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      rw [hKon] at hF
      dsimp only [shcrAuth1KeyKindProgH, F] at hI hD hR hF ⊢
      omega
    pre_on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (shcrKindHandlePreC_cost_le S F)
    post_on_le := fun _ _ _ =>
      (costAtS_le_cost _ _).trans ((shcrKindHandlePostC_cost_le S F).trans (by omega))
    pre_off_le := fun st t ht => shcrAuthPre_ro_costAtS_le S F st t ht
    post_off_le := fun st t ht => shcrAuthPost_ro_costAtS_le S F st t ht
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      have hKon1 : F.K_on1 ≤ F.M_on + 1 := Nat.min_le_right _ _
      have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
      have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
          (F.M_on + 1) * (8500 * bits F.K_cap + 2100) ≤
        2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
          19100 * (F.M_on + 1) ^ 2 := avl_split_budget_twoStage_le F.M_on F.M_off
      have hBitsLe : bits F.K_cap ≤ F.M_off + 2 * F.M_on + 1 :=
        Nat.succ_le_of_lt (Nat.log_lt_self 2 (Nat.succ_ne_zero (F.M_off + 2 * F.M_on)))
      have hK0 : authKindCounts b 0 = F.M_on := rfl
      have hK1 : authKindCounts b 1 = F.M_off := rfl
      rw [hK0, hK1, hMdh, hKon]
      have hOn : F.M_on * (164522 + 6000 * F.M_on + 3200 * F.M_dh + 797 * F.K_ro +
            (8500 * bits F.K_cap + 2080)) ≤
          F.M_on * (164522 + 6797 * F.M_on + 3200 * F.M_dh + 797 * F.M_off +
            (8500 * bits F.K_cap + 2100)) :=
        Nat.mul_le_mul_left F.M_on (by omega)
      have hRes : 121500 + 6000 * F.K_on1 + 797 * F.K_ro + (8500 * bits F.K_cap + 2100) ≤
          127500 + 6797 * F.M_on + 797 * F.M_off + (8500 * bits F.K_cap + 2100) := by omega
      refine le_trans ?_ (le_stepCostBudgetSplit_of_lead_le stepCostLead_floor_le S b
        (b.q_ro + b.q_roRoot))
      change ((1200 + 8 * Nat.log 2 S.N_dh + 8 * Nat.log 2 S.N_sess_tot) + 100 +
          (121500 + 6000 * F.K_on1 + 797 * F.K_ro + (8500 * bits F.K_cap + 2100)) +
          (200 + 18000 * F.M_on)) +
        F.M_on * (164522 + 6000 * F.M_on + 3200 * F.M_dh + 797 * F.K_ro +
          (8500 * bits F.K_cap + 2080)) +
        F.M_off * (4420 * bits F.K_cap + 1750) ≤
        498016 * (F.M_on + 1) * (F.M_on + 1) +
          2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
          2 ^ 13 * F.M_off * F.M_on +
          2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
      generalize bits F.K_cap = bCap at hAvl hBitsLe hOn hRes ⊢
      generalize F.M_on = mOn at hKon1 hKro hAvl hBitsLe hOn hRes ⊢
      generalize F.M_off = mOff at hKro hAvl hBitsLe hOn hRes ⊢
      generalize F.M_dh = mDh at hOn ⊢
      generalize F.M_sess = mSess
      generalize Nat.log 2 S.N_dh = lDh
      generalize Nat.log 2 S.N_sess_tot = lSess
      have hLog : 8 * lDh + 8 * lSess ≤ 2 ^ 10 * (mOn + mOff + 1) * (lDh + lSess) := by nlinarith
      have hSessNonneg : 0 ≤ 2 ^ 8 * mDh * mSess := Nat.zero_le _
      rcases Nat.eq_zero_or_pos mOn with rfl | hMonPos
      · simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at hAvl hOn hRes hBitsLe hLog ⊢
        have hProd : 0 ≤ mOff * bCap := Nat.zero_le _
        nlinarith
      · have hOffRes : mOff ≤ mOff * mOn := Nat.le_mul_of_pos_right mOff hMonPos
        nlinarith }

/-- The `cOn` field of `prfCk1KeyKindProgH_splitCert`, exported (the certificate itself is not
exposed, so downstream modules cannot unfold it). -/
theorem prfCk1KeyKindProgH_splitCert_cOn (S : Setup) (b : QueryBudget) :
    (prfCk1KeyKindProgH_splitCert S b).cOn =
      125000 + 20300 * (AuthKindFuels.ofBudget S b).K_on +
        42000 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
        797 * (AuthKindFuels.ofBudget S b).K_ro +
        (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2162) := by
  unfold prfCk1KeyKindProgH_splitCert; rfl

end AuthCoreArms

/-! ## 6. Regime A (`w = 64, n = 2 ^ 20, q ≤ 2 ^ 24`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

section RegimeABWitnesses

end RegimeABWitnesses

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
