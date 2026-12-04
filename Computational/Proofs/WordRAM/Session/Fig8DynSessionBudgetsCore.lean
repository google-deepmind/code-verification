/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import compileDynFig8Red, dynFig8*, and dynSessionRAMReds appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSlices  -- proof-setup: allow-public-import DynSinglePair appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftCosts  -- proof-setup: allow-public-import Fig8QOutBounds and qbClasses appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimHCost  -- proof-setup: allow-public-import PhaseLe, fig8SrcCap, and clamped_*_phaseLe appear in exported signatures
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsRouterCostB
import Computational.Proofs.WordRAM.Session.ClassesInst
import Computational.Proofs.WordRAM.Session.RedFSAuthInst
import Computational.Proofs.WordRAM.Session.SessionTouchedClose

/-!
# Dynamic `Fig8` Session Budgets Core: Satisfiability Witnesses, Phase/Fuel Caps, & Query Bounds (`Session/Fig8DynSessionBudgetsCore`, C7C)

**Not trusted.** Core half of `#22` (`TCH-2` Session `s3` `Fig8` slice), re-exported by
`Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets`:

* `§0` **Satisfiability witnesses first**: named kernel-checked `theorem` parameter witnesses at
  Regime A (`w = 64, ℓ = 64, n_red = 2 ^ 20, q = 100, qep = 105`), Regime A max-`ℓ`
  (`w = 64, ℓ = 999999, n_red = 2 ^ 20, q = 100, qep = 105`), Regime A 8-hop `sessionTimeH`
  (`w = 64, ℓ = 999999, n_red = 2 ^ 20, q = 4, qep = 9, T_A = 2 ^ 30`), and Regime B max-`ℓ`
  (`w = 192, ℓ = 999999, n_red = 2 ^ 130, q = 2 ^ 30, qep = 2 ^ 30 + 5, T_A = 2 ^ 140`, zero
  `ramWireMax`).
* `§1` **Sharp `fig8SrcCap q` (`≤ 29000000 * (q + 2)`) lifted dynamic phase-cost bounds &
  `660`-slope / `930`-slope `SessAdv1Spec` total-fuel inequalities** across all 10 dynamic `Fig8`
  reductions (`dynFig8SingleRed_lifted_phaseLe` + 9 concrete `dynFig8SingleRed` instances +
  `#47` `dynFig8RedFSAuth_lifted_phaseLe`).
* `§2` **Per-field `qPrim` (`wOpSamp`), syntactic per-phase/total `qGame` (`init ≤ 2`, `step ≤ 2`,
  `fin = 0`, `total ≤ 2 * (q + 1)`), and semantic `IsQueryBoundP` (`qPred`) bounds** across all 10
  dynamic `Fig8` reductions.

LEAVES: `#22` (`TCH-2` Session `s3`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (Header healEpoch)
open CryptoVerification.E2E (Bytes fsRatchetCostBudgetN idsOf ratchetCostBudgetN
  ratchetFsAdapterBudgetN spkHopBudgetN spkLeakRedUBudgetN v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq
  v1SessionRedsHaltedRaw_fig8)
open CryptoVerification.E2E.Abstract (sessionAnsSlack sessionCostSum
  sessionGameAnsBound sessionIOBound sessionPrimCap sessionStepTimeMax sessionTimeH)
open CryptoVerification.E2E.RAM (CkaG Fig8G FsG PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (ratchetCostBudget)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMMacros RAMWidthOK RAMWordWindow linkOverhead ramQueryIOK ramTime
  ramTime0 ramTimeK)
open ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec IdKey Iface Ops Sig Ty Var
  atomicFig8Ops atomicSessionOps atomicSig bits ckaTargetIface fig8SmCodec fig8SmIface
  fsaeadHeaderIface isGameQuery prngTargetIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth (redFSAuthMultiBucketProg_totalQueries
  redPRNGAuthBucketHybridProg_totalQueries)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (redFSAuthMultiBucketProg
  redPRNGAuthBucketHybridProg)
open Computational.Proofs.ReductionDsl.Fig8Atomic (idKeyLitExpr idKeyLitExpr_cost)
open Computational.Proofs.ReductionDsl.MacroLift (dummyRed guardRed)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftC_cost_le
  liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.sum fig8Tbl sessTbl sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle
  compilePureAuxComp compilePureAuxRed compilePureAuxRed_totalQueries_le)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaPureAuxBundle ckaSampMacro
  ckaToFig8Adapters compileCkaAtomic compileFsAtomic compilePrngAtomic compileSmAtomic fig8RedsInst
  fsPureAuxBundle fsSampMacro prngPureAuxBundle prngSampMacro smPureAuxBundle smSampMacro)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiAtomic
  fsMultiPureAuxBundle routerQueryMacro substQueryRed substQueryRed_totalQueries_le)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsRouterCostB (routerQueryMacro_cost_queries)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC queries_reSampC reSampI
  reSampR totalQueries_reSampR)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift defaultIdKey dynExtOps
  dynInTy elimDynComp elimDynComp_cost_le_two elimDynComp_queries elimDynRed instDynComp
  instDynComp_cost instDynComp_queries instDynRed pureOpLiftFig8 ren2 ren3)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (auxTailRen dynFig8ChallSim
  dynFig8ChallSim_eval dynFig8PrivRedB dynFig8PrivRedB_eval dynFig8RedCKAAuth dynFig8RedCKAAuth_eval
  dynFig8RedCKAPriv dynFig8RedCKAPriv_eval dynFig8RedCKAPrivU dynFig8RedCKAPrivU_eval
  dynFig8RedFSPriv dynFig8RedFSPriv_eval dynFig8RedFSPrivCoin dynFig8RedFSPrivCoin_eval
  dynFig8RedPRNGAuth dynFig8RedPRNGAuth_eval dynFig8RedPRNGPriv dynFig8RedPRNGPriv_eval
  dynFig8SingleRed dynPureAuxBind dynPureAuxInit)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFig8RedFSAuth dynFig8RedFSAuth_eval
  dynFig8RedFSAuthExt dynFig8RedFSAuthExt_inst liftRed_dynFig8RedFSAuth_totalQueries_eq)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynFig8Red dynFig8XF dynFig8XI
  dynFig8XS mkDynFig8RedParams)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (DynSinglePair dynSinglePair_challSim
  dynSinglePair_compileSmAtomic dynSinglePair_privRedB)
open Computational.Proofs.WordRAM.Session.Fig8Compile (atomicSessionOps_tabled_cost_pos
  compileFig8Adv compileSessAdv dropSamplePtC dropSamplePtC_cost dropSamplePtC_queries fig8ToSessOps
  fig8ToSessOps_eval inlOpsC inlOpsC_cost inlOpsE inlOpsE_cost inlOpsRed liftSessBaseRed
  liftSessBaseRed_totalQueries ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (fig8QOutBounds_clamped qFree_sum_inlOpsE)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos
  liftRed_totalQueries_wOpSamp_le_totalCost postLe_sessTblL wOpSamp wOpSamp_inl wOpSamp_inr_inl
  wOpSamp_inr_inr)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCost (PhaseLe clamped_challSim_phaseLe
  clamped_privRedB_phaseLe clamped_redCKAAuth_phaseLe clamped_redCKAPriv_phaseLe
  clamped_redCKAPrivU_phaseLe clamped_redFSPrivCoin_phaseLe clamped_redFSPriv_phaseLe
  clamped_redPRNGAuth_phaseLe clamped_redPRNGPriv_phaseLe fig8SrcCap fig8_q_lt_of_slice)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8QC fig8XF fig8XI fig8XS fsQC
  prngQC)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (fig8StepTD fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8SimHCost (clamped_redFSAuth_phaseLe)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (liftC_queries_wBaseQ_eq
  liftRed_totalQueries_wBaseQ_eq wBaseQ)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_renameM)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.RedFSAuthInst (redFSAuth_regimeA_maxℓ_hW)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst (redFSAuth_regimeA_hW
  redFSAuth_regimeB_hW)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (sessionRAMTimeMax_four_mul_lt_bankSize)

/-! ## §0. Named Regime A & Regime B Parameter Satisfiability Witnesses (Proved First) -/

private theorem ramWidthOK_of_mul_lt_pow {w T n : ℕ} (h : (T + n + 1) * (w + 1) < 2 ^ w) :
    RAMWidthOK w T n := by
  unfold RAMWidthOK
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) h)

/-- **Regime A (`w = 64, ℓ = 64, n_red = 2 ^ 20, q = 100, qep = 105`)** parameter satisfiability
witness discharging `RAMWordWindow`, `ℓ < 10 ^ 6`, `2 * (q + 1) + 25002 < 2 ^ 32`, `q < 2 ^ 192`,
`RAMWidthOK 64 (2 * sessionRAMTimeMax 64 105 100 (2 ^ 20)) (2 ^ 20)`, and `> 4×` bank headroom. -/
theorem fig8DynBudgets_regimeA_params :
    RAMWordWindow 64 ∧
    64 < 10 ^ 6 ∧
    2 * (100 + 1) + 25002 < 2 ^ 32 ∧
    100 < 2 ^ 192 ∧
    RAMWidthOK 64 (2 * sessionRAMTimeMax 64 105 100 (2 ^ 20)) (2 ^ 20) ∧
    4 * (2 * sessionRAMTimeMax 64 105 100 (2 ^ 20) + 2 ^ 20 + 2) < 2 ^ (64 - 4) :=
  ⟨⟨le_rfl, by decide⟩, by norm_num, by decide, by norm_num, redFSAuth_regimeA_hW,
    sessionRAMTimeMax_four_mul_lt_bankSize le_rfl redFSAuth_regimeA_hW⟩

/-- **Regime A max-`ℓ` (`w = 64, ℓ = 999999, n_red = 2 ^ 20, q = 100, qep = 105`)** parameter
satisfiability witness discharging `RAMWordWindow`, `ℓ < 10 ^ 6`, `2 * (q + 1) + 25002 < 2 ^ 32`,
`q < 2 ^ 192`, `RAMWidthOK 64 (2 * sessionRAMTimeMax 999999 105 100 (2 ^ 20)) (2 ^ 20)`, and `> 4×`
bank headroom. -/
theorem fig8DynBudgets_regimeA_maxℓ_params :
    RAMWordWindow 64 ∧
    999999 < 10 ^ 6 ∧
    2 * (100 + 1) + 25002 < 2 ^ 32 ∧
    100 < 2 ^ 192 ∧
    RAMWidthOK 64 (2 * sessionRAMTimeMax 999999 105 100 (2 ^ 20)) (2 ^ 20) ∧
    4 * (2 * sessionRAMTimeMax 999999 105 100 (2 ^ 20) + 2 ^ 20 + 2) < 2 ^ (64 - 4) :=
  ⟨⟨le_rfl, by decide⟩, by norm_num, by decide, by norm_num, redFSAuth_regimeA_maxℓ_hW,
    sessionRAMTimeMax_four_mul_lt_bankSize le_rfl redFSAuth_regimeA_maxℓ_hW⟩

/-- **Regime A 8-hop `sessionTimeH` max-`ℓ` (`w = 64, ℓ = 999999, n_red = 2 ^ 20, q = 4, qep = 9,
T_A = 2 ^ 30`)** parameter satisfiability witness discharging `RAMWidthOK` for BOTH
`2 * sessionRAMTimeMax` AND `16 * sessionTimeH` (both `sessionIOBound` and `+ (n_red + 2)` forms). -/
theorem fig8DynBudgets_regimeA_timeH_maxℓ_params :
    RAMWordWindow 64 ∧
    999999 < 10 ^ 6 ∧
    2 * (4 + 1) + 25002 < 2 ^ 32 ∧
    4 < 2 ^ 192 ∧
    RAMWidthOK 64 (2 * sessionRAMTimeMax 999999 9 4 (2 ^ 20)) (2 ^ 20) ∧
    RAMWidthOK 64 (16 * sessionTimeH 999999 9 4 (2 ^ 30) (2 ^ 20))
      (sessionIOBound 999999 9 (2 ^ 20)) ∧
    RAMWidthOK 64 (16 * sessionTimeH 999999 9 4 (2 ^ 30) (2 ^ 20) + (2 ^ 20 + 2)) (2 ^ 20) := by
  have hlog10 : Nat.log 2 (9 + 1) = 3 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by norm_num)).mpr (by norm_num))
    · exact (Nat.le_log_iff_pow_le (by decide) (by norm_num)).mpr (by norm_num)
  have hlog9 : Nat.log 2 9 = 3 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by norm_num)).mpr (by norm_num))
    · exact (Nat.le_log_iff_pow_le (by decide) (by norm_num)).mpr (by norm_num)
  have hlog5 : Nat.log 2 (4 + 1) = 2 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by norm_num)).mpr (by norm_num))
    · exact (Nat.le_log_iff_pow_le (by decide) (by norm_num)).mpr (by norm_num)
  have hmf : maxForwardJumps = 25000 := rfl
  refine ⟨⟨le_rfl, by decide⟩, by norm_num, by decide, by norm_num, ?_, ?_, ?_⟩
  · refine ramWidthOK_of_mul_lt_pow ?_
    unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0
      fsRatchetCostBudgetN ratchetCostBudgetN ratchetFsAdapterBudgetN
      spkHopBudgetN spkLeakRedUBudgetN
    rw [hmf, hlog10, hlog9, hlog5]
    norm_num
  · refine ramWidthOK_of_mul_lt_pow ?_
    unfold sessionTimeH sessionStepTimeMax sessionPrimCap sessionCostSum
      CryptoVerification.E2E.Abstract.fsRatchetCostBudgetA
      CryptoVerification.E2E.Abstract.ratchetCostBudgetA
      CryptoVerification.E2E.Abstract.ratchetFsAdapterBudgetA
      CryptoVerification.E2E.Abstract.spkHopBudgetA
      CryptoVerification.E2E.Abstract.spkLeakRedUBudgetA
      sessionIOBound sessionGameAnsBound sessionAnsSlack
      ramTime ramTimeK ramQueryIOK ramTime0 linkOverhead
    rw [hmf, hlog10, hlog9, hlog5]
    norm_num
  · refine ramWidthOK_of_mul_lt_pow ?_
    unfold sessionTimeH sessionStepTimeMax sessionPrimCap sessionCostSum
      CryptoVerification.E2E.Abstract.fsRatchetCostBudgetA
      CryptoVerification.E2E.Abstract.ratchetCostBudgetA
      CryptoVerification.E2E.Abstract.ratchetFsAdapterBudgetA
      CryptoVerification.E2E.Abstract.spkHopBudgetA
      CryptoVerification.E2E.Abstract.spkLeakRedUBudgetA
      sessionIOBound sessionGameAnsBound sessionAnsSlack
      ramTime ramTimeK ramQueryIOK ramTime0 linkOverhead
    rw [hmf, hlog10, hlog9, hlog5]
    norm_num

/-- **Regime B max-`ℓ` (`w = 192, ℓ = 999999, n_red = 2 ^ 130, q = 2 ^ 30, qep = 2 ^ 30 + 5,
T_A = 2 ^ 140`, ZERO `n_red ≤ ramWireMax`)** parameter satisfiability witness discharging
`RAMWordWindow`, `ℓ < 10 ^ 6`, `2 * (q + 1) + 25002 < 2 ^ 32`, `q < 2 ^ 192`, AND both
`2 * sessionRAMTimeMax` and `16 * sessionTimeH` `RAMWidthOK` conditions simultaneously. -/
theorem fig8DynBudgets_regimeB_maxℓ_params :
    RAMWordWindow 192 ∧
    999999 < 10 ^ 6 ∧
    2 * (2 ^ 30 + 1) + 25002 < 2 ^ 32 ∧
    2 ^ 30 < 2 ^ 192 ∧
    RAMWidthOK 192 (2 * sessionRAMTimeMax 999999 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 130)) (2 ^ 130) ∧
    RAMWidthOK 192 (16 * sessionTimeH 999999 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 140) (2 ^ 130))
      (sessionIOBound 999999 (2 ^ 30 + 5) (2 ^ 130)) ∧
    RAMWidthOK 192
      (16 * sessionTimeH 999999 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 140) (2 ^ 130) + (2 ^ 130 + 2))
      (2 ^ 130) := by
  have hlog1 : Nat.log 2 (2 ^ 30 + 5 + 1) < 31 :=
    (Nat.log_lt_iff_lt_pow (by decide) (by norm_num)).mpr (by norm_num)
  have hlog2 : Nat.log 2 (2 ^ 30 + 5) < 31 :=
    (Nat.log_lt_iff_lt_pow (by decide) (by norm_num)).mpr (by norm_num)
  have _hlog3 : Nat.log 2 (2 ^ 30 + 1) < 31 :=
    (Nat.log_lt_iff_lt_pow (by decide) (by norm_num)).mpr (by norm_num)
  have hmf : maxForwardJumps = 25000 := rfl
  have hcLe : sessionCostSum 999999 (2 ^ 30 + 5) (2 ^ 30) ≤
      2 ^ 12 * (2 ^ 30 + 3) ^ 2 * 25032 +
        (2 ^ 24 * (2 ^ 30 + 3) + 2 ^ 10 * (2 ^ 30 + 3) ^ 2 + 2 ^ 12 * (2 ^ 30 + 3) * 32) +
        (2 ^ 14 * (2 ^ 30 + 3) ^ 2 + 2 ^ 15 * (2 ^ 30 + 3) * 25032) +
        (2 ^ 10 * (2 ^ 30 + 1) ^ 2 + 2 ^ 9 * 25000 * (2 ^ 30 + 1) + 2 ^ 8 * (2 ^ 30 + 1) * 32) +
        16 * (2 ^ 30 + 2) := by
    unfold sessionCostSum
      CryptoVerification.E2E.Abstract.fsRatchetCostBudgetA
      CryptoVerification.E2E.Abstract.ratchetCostBudgetA
      CryptoVerification.E2E.Abstract.ratchetFsAdapterBudgetA
      CryptoVerification.E2E.Abstract.spkHopBudgetA
      CryptoVerification.E2E.Abstract.spkLeakRedUBudgetA
    rw [hmf]
    have ha : 2 ^ 12 * (2 ^ 30 + 2 + 1) ^ 2 * (25000 + (Nat.log 2 (2 ^ 30 + 5 + 1) + 1)) ≤
        2 ^ 12 * (2 ^ 30 + 3) ^ 2 * 25032 := Nat.mul_le_mul_left _ (by linarith)
    have hb : 2 ^ 12 * (2 ^ 30 + 2 + 1) * (Nat.log 2 (2 ^ 30 + 5 + 1) + 1) ≤
        2 ^ 12 * (2 ^ 30 + 3) * 32 := Nat.mul_le_mul_left _ (by linarith)
    have hc : min (2 ^ 12 * (2 ^ 30 + 2 + 1) ^ 2 * (25000 + (Nat.log 2 (2 ^ 30 + 5 + 1) + 1)))
        (2 ^ 14 * (2 ^ 30 + 2 + 1) ^ 2 +
          2 ^ 15 * (2 ^ 30 + 2 + 1) * (25000 + (Nat.log 2 (2 ^ 30 + 5 + 1) + 1))) ≤
        2 ^ 14 * (2 ^ 30 + 3) ^ 2 + 2 ^ 15 * (2 ^ 30 + 3) * 25032 :=
      (Nat.min_le_right _ _).trans (by linarith)
    have hd : min
        (2 ^ 10 * (2 ^ 30 + 1) ^ 2 + 2 ^ 9 * 25000 * (2 ^ 30 + 1) +
          2 ^ 8 * (2 ^ 30 + 1) * (Nat.log 2 (2 ^ 30 + 5) + 1))
        ((2 ^ 30 + 1) * (64 * (999999 + 512) + 64 * (Nat.log 2 (2 ^ 30 + 1) + 1) +
          64 * (Nat.log 2 (2 ^ 30 + 5) + 1) + 2 ^ 9 * 25000)) ≤
        2 ^ 10 * (2 ^ 30 + 1) ^ 2 + 2 ^ 9 * 25000 * (2 ^ 30 + 1) +
          2 ^ 8 * (2 ^ 30 + 1) * 32 :=
      (Nat.min_le_left _ _).trans (by linarith)
    linarith
  have hioLe : sessionIOBound 999999 (2 ^ 30 + 5) (2 ^ 130) ≤
      2 ^ 130 + (18 * 999999 + 2 ^ 28 + 64 * 32) + 2 ^ 23 := by
    unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
    linarith
  refine ⟨⟨by decide, le_rfl⟩, by norm_num, by decide, by norm_num, redFSAuth_regimeB_hW, ?_, ?_⟩
  · refine ramWidthOK_of_mul_lt_pow ?_
    unfold sessionTimeH sessionStepTimeMax sessionPrimCap ramTime ramTimeK ramQueryIOK ramTime0
      linkOverhead
    dsimp only at hcLe hioLe ⊢
    have hm1 := Nat.mul_le_mul_left (1024 * (2 ^ 30 + 2 + 1)) (Nat.add_le_add_right hioLe 1)
    linarith
  · refine ramWidthOK_of_mul_lt_pow ?_
    unfold sessionTimeH sessionStepTimeMax sessionPrimCap ramTime ramTimeK ramQueryIOK ramTime0
      linkOverhead
    dsimp only at hcLe hioLe ⊢
    have hm1 := Nat.mul_le_mul_left (1024 * (2 ^ 30 + 2 + 1)) (Nat.add_le_add_right hioLe 1)
    linarith

/-! ## §1. Sharp `fig8SrcCap q` Lifted Dynamic Phase-Cost Bounds & `SessAdv1Spec` Fuel Inequalities -/

/-- Tight `init` deserializer step cap on `dynInTy .unit` (`512` bits, `w + 2 ^ 19 + 16`). -/
@[expose] def fig8InitTD (ℓ w : ℕ) : ℕ :=
  let _ := ℓ
  w + 2 ^ 19 + 16

/-- Tight `finish` deserializer step cap on `.bool` (`w + 2048 + 16`). -/
@[expose] def fig8FinTD (w : ℕ) : ℕ := w + 2048 + 16

/-- Tight `#40/#41` (`challSim`, `privRedB`) step-extra budget (`330 * n_red` slope). -/
@[expose] def fig8XSTight (ℓ n q : ℕ) : ℕ :=
  330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)

theorem fig8XSTight_le_dynFig8XS (ℓ n q : ℕ) :
    fig8XSTight ℓ n q ≤ dynFig8XS ℓ n q := by
  dsimp only [fig8XSTight, dynFig8XS, fig8XS]
  omega

theorem q_lt_two_pow_192_of_hq32 {q : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    q < 2 ^ 192 := by
  omega

/-- **Sharp linear upper bound on `fig8SrcCap q`** (`≤ 29,000,000 * (q + 2)` under `q < 2 ^ 192`,
giving `> 25×` slack below `131072 * ratchetCostBudgetN q (qep + 1)`). -/
theorem fig8SrcCap_le_linear {q : ℕ} (hq : q < 2 ^ 192) :
    fig8SrcCap q ≤ 29000000 * (q + 2) := by
  have hb : bits (q + 5) ≤ 193 :=
    ReductionDsl.bits_le_of_lt (k := 193) (by omega) (by omega)
  unfold fig8SrcCap Computational.Proofs.ReductionDsl.Fig8WeightedParts.fig8AtomicStepBound
  dsimp only
  have hm : maxForwardJumps = 25000 := rfl
  rw [hm]
  generalize bits (q + 5) = b at hb ⊢
  have h1 := Nat.mul_le_mul_left (q + 1) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hb) 60)
  nlinarith

theorem fig8SrcCap_le_linear_of_hq32 {q : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    fig8SrcCap q ≤ 29000000 * (q + 2) :=
  fig8SrcCap_le_linear (q_lt_two_pow_192_of_hq32 hq32)

theorem fig8SrcCap_le_linear_of_slice {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    fig8SrcCap q ≤ 29000000 * (q + 2) :=
  fig8SrcCap_le_linear (fig8_q_lt_of_slice hWin hW)

private theorem liftRe_phaseLe_twenty {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    {X : ℕ} (h : PhaseLe R₀ X) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    PhaseLe R_re (20 * X) := by
  intro f R_re
  obtain ⟨hi, hh, hf⟩ := h
  have hc := atomicSessionOps_cost_pos (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  have hP := postLe_sessTblL ℓ Pt W C K Dh encPt encT decT lam
  have e1 := liftC_cost_le (I := withAtomicSmp I)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (stbl := ptStbl ℓ Pt W I) hc hP (inlOpsC (inlOpsC R₀.init))
  have e2 := liftC_cost_le (I := withAtomicSmp I)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (stbl := ptStbl ℓ Pt W I) hc hP (inlOpsC (inlOpsC R₀.handle))
  have e3 := liftC_cost_le (I := withAtomicSmp I)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (stbl := ptStbl ℓ Pt W I) hc hP (inlOpsC (inlOpsC R₀.finish))
  simp only [inlOpsC_cost] at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))).init.cost ≤ 20 * X
    simp only [reSampR, cost_reSampC]
    exact (dropSamplePtC_cost _ _).trans_le (e1.trans (by omega))
  · change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))).handle.cost ≤ 20 * X
    simp only [reSampR, cost_reSampC]
    exact (dropSamplePtC_cost _ _).trans_le (e2.trans (by omega))
  · change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))).finish.cost ≤ 20 * X
    simp only [reSampR, cost_reSampC]
    exact (dropSamplePtC_cost _ _).trans_le (e3.trans (by omega))

private theorem expr_renameM_cost_eq {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    (Expr.renameM ξ e).cost = e.cost := by
  induction e generalizing Δ <;> simp only [Expr.renameM, Expr.cost, *]

private theorem comp_renameM_cost_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (c : Comp O I Γ t) :
    (Comp.renameM ξ c).cost = c.cost := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.cost, expr_renameM_cost_eq, *]

private theorem comp_renameM_queries_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (c : Comp O I Γ t) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (Comp.renameM ξ c).queries w ws = c.queries w ws := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.queries, *]

/-- **Generic lifted phase-cost bound for `dynFig8SingleRed`**: from `DynSinglePair idA idB R_def R_id`
and `PhaseLe R_id (fig8SrcCap q)`, concludes `PhaseLe R_re (20 * fig8SrcCap q + 260)`. -/
theorem dynFig8SingleRed_lifted_phaseLe {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {idA idB : IdentityKey}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool}
    (hp : DynSinglePair idA idB R_def R_id)
    (hId : PhaseLe R_id (fig8SrcCap q)) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
    PhaseLe R_re (20 * fig8SrcCap q + 260) := by
  have hDynSrc : PhaseLe (dynFig8SingleRed R_def) (fig8SrcCap q + 13) := by
    cases hp with
    | splitTail σ tail hdl fin =>
        obtain ⟨hI, hH, hF⟩ := hId
        have hca : (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) idA).cost = 98 :=
          idKeyLitExpr_cost ℓ Pt C Dh encPt encT lam idA
        have hcb : (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) idB).cost = 98 :=
          idKeyLitExpr_cost ℓ Pt C Dh encPt encT lam idB
        refine ⟨?_, hH.trans (by omega), hF.trans (by omega)⟩
        dsimp only [dynFig8SingleRed, dynPureAuxInit, dynPureAuxBind]
        simp only [Comp.cost, Expr.cost, Expr.v0, hca, hcb] at hI ⊢
        rw [comp_renameM_cost_eq]
        omega
    | dummyRet hdl fin _ _ =>
        obtain ⟨_, hH, hF⟩ := hId
        refine ⟨?_, hH.trans (by omega), hF.trans (by omega)⟩
        change (Comp.bind (.ret (.snd .v0)) (.ret (.pair .unit .unit)) :
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
            [dynInTy .unit] (.prod .unit .unit)).cost ≤ fig8SrcCap q + 13
        simp only [Comp.cost, Expr.cost, Expr.v0]
        omega
  exact (liftRe_phaseLe_twenty (K := K) (decT := decT) hw0 (dynFig8SingleRed R_def) hDynSrc).mono
    (by omega)

/-- `DynSinglePair` for `compileCkaAtomic` (`redCKAAuth`, `redCKAPriv`, `redCKAPrivU`). -/
def dynSinglePair_compileCkaAtomic {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (B0 : ℕ)
    (idA idB : IdentityKey)
    (R_def : CostedReduction (Computational.Proofs.SessionCostedFig8.Bundles.fig8CkaOpsShallow
        ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0) _ _ _ .unit .unit .bool .bool)
    (R_id : CostedReduction (Computational.Proofs.SessionCostedFig8.Bundles.fig8CkaOpsShallow
        ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0) _ _ _ .unit .unit .bool .bool)
    (hEq : compilePureAuxRed
        (ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0
          ($ᵗ (BitVec 256)))
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam) R_def =
      compilePureAuxRed
        (ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 ($ᵗ (BitVec 256)))
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam) R_id) :
    DynSinglePair (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) idA idB
      (compileCkaAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 R_def)
      (compileCkaAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 R_id) := by
  unfold compileCkaAtomic guardRed
  split_ifs with hℓ
  · rw [← hEq]
    exact DynSinglePair.splitTail _ _ _ _
  · exact DynSinglePair.dummyRet _ _
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])

/-!
Wait: notice we don't even need `DynSinglePair` with `idA idB` vs `defaultIdKey` to get
`PhaseLe` on `dynFig8*`! Look: `clamped_*_phaseLe` ALREADY holds at `(defaultIdKey, defaultIdKey)`
because `fig8SrcCap q` is `(idA, idB)`-INDEPENDENT (`DynSinglePair defaultIdKey defaultIdKey R_def R_def`!)!
-/

/-- Self-pair `DynSinglePair defaultIdKey defaultIdKey R_def R_def` for any `compileSmAtomic`. -/
def dynSinglePairSelf_compileSmAtomic {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (R) :
    DynSinglePair (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) defaultIdKey defaultIdKey
      (compileSmAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam R)
      (compileSmAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam R) :=
  dynSinglePair_compileSmAtomic C Dh encPt encT lam defaultIdKey defaultIdKey R

/-- Self-pair `DynSinglePair defaultIdKey defaultIdKey R_def R_def` for any `compileCkaAtomic`. -/
def dynSinglePairSelf_compileCkaAtomic {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (B0 : ℕ) (R) :
    DynSinglePair (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) defaultIdKey defaultIdKey
      (compileCkaAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 R)
      (compileCkaAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 R) := by
  unfold compileCkaAtomic guardRed
  split_ifs
  · exact DynSinglePair.splitTail _ _ _ _
  · exact DynSinglePair.dummyRet _ _
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])

/-- Self-pair `DynSinglePair defaultIdKey defaultIdKey R_def R_def` for any `compilePrngAtomic`. -/
def dynSinglePairSelf_compilePrngAtomic {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (B0 : ℕ) (R) :
    DynSinglePair (W := PrngG Pt) (I := prngTargetIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) defaultIdKey defaultIdKey
      (compilePrngAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 R)
      (compilePrngAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 R) := by
  unfold compilePrngAtomic guardRed
  split_ifs
  · exact DynSinglePair.splitTail _ _ _ _
  · exact DynSinglePair.dummyRet _ _
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])

/-- Self-pair `DynSinglePair defaultIdKey defaultIdKey R_def R_def` for any `compileFsAtomic`. -/
def dynSinglePairSelf_compileFsAtomic {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (B0 : ℕ) (R) :
    DynSinglePair (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) defaultIdKey defaultIdKey
      (compileFsAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 R)
      (compileFsAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 R) := by
  unfold compileFsAtomic guardRed
  split_ifs
  · exact DynSinglePair.splitTail _ _ _ _
  · exact DynSinglePair.dummyRet _ _
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])

private def dynSinglePairSelf_dummyFig8SmRed {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    DynSinglePair (W := W) (I := I) (G := Fig8G Pt ℓ) (Cd := fig8SmCodec ℓ Pt)
      defaultIdKey defaultIdKey
      (dummyFig8SmRed ℓ C Dh encPt encT lam (withAtomicSmp I))
      (dummyFig8SmRed ℓ C Dh encPt encT lam (withAtomicSmp I)) :=
  DynSinglePair.dummyRet _ _
    (by simp [Comp.cost, Expr.cost])
    (by simp [Comp.cost, Expr.cost])

/-- Self-pair `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.redCKAAuth`. -/
def dynSinglePairSelf_redCKAAuth {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) :
    DynSinglePair (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) defaultIdKey defaultIdKey
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redCKAAuth tL)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redCKAAuth tL) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact dynSinglePairSelf_compileCkaAtomic C Dh encPt encT lam _ _
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact dynSinglePairSelf_compileCkaAtomic C Dh encPt encT lam _ _
    · exact dynSinglePairSelf_dummyFig8SmRed C Dh encPt encT lam _

/-- Self-pair `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.redPRNGAuth`. -/
def dynSinglePairSelf_redPRNGAuth {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (tL : Option ℕ) (t : ℕ) :
    DynSinglePair (W := PrngG Pt) (I := prngTargetIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) defaultIdKey defaultIdKey
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redPRNGAuth tL t)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redPRNGAuth tL t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact dynSinglePairSelf_compilePrngAtomic C Dh encPt encT lam _ _
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact dynSinglePairSelf_compilePrngAtomic C Dh encPt encT lam _ _
    · exact dynSinglePairSelf_dummyFig8SmRed C Dh encPt encT lam _

/-- Self-pair `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.redCKAPriv`. -/
def dynSinglePairSelf_redCKAPriv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (tL : Option ℕ) (i : ℕ) :
    DynSinglePair (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) defaultIdKey defaultIdKey
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redCKAPriv tL i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redCKAPriv tL i) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact dynSinglePairSelf_compileCkaAtomic C Dh encPt encT lam _ _
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact dynSinglePairSelf_compileCkaAtomic C Dh encPt encT lam _ _
    · exact dynSinglePairSelf_dummyFig8SmRed C Dh encPt encT lam _

/-- Self-pair `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.redCKAPrivU`. -/
def dynSinglePairSelf_redCKAPrivU {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (tL : Option ℕ) (i : ℕ) :
    DynSinglePair (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) defaultIdKey defaultIdKey
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redCKAPrivU tL i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redCKAPrivU tL i) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact dynSinglePairSelf_compileCkaAtomic C Dh encPt encT lam _ _
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact dynSinglePairSelf_compileCkaAtomic C Dh encPt encT lam _ _
    · exact dynSinglePairSelf_dummyFig8SmRed C Dh encPt encT lam _

/-- Self-pair `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.redPRNGPriv`. -/
def dynSinglePairSelf_redPRNGPriv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (tL : Option ℕ) (i : ℕ) :
    DynSinglePair (W := PrngG Pt) (I := prngTargetIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) defaultIdKey defaultIdKey
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redPRNGPriv tL i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redPRNGPriv tL i) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact dynSinglePairSelf_compilePrngAtomic C Dh encPt encT lam _ _
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact dynSinglePairSelf_compilePrngAtomic C Dh encPt encT lam _ _
    · exact dynSinglePairSelf_dummyFig8SmRed C Dh encPt encT lam _

/-- Self-pair `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.redFSPriv`. -/
def dynSinglePairSelf_redFSPriv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) :
    DynSinglePair (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) defaultIdKey defaultIdKey
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redFSPriv i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redFSPriv i) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact dynSinglePairSelf_compileFsAtomic C Dh encPt encT lam _ _
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact dynSinglePairSelf_compileFsAtomic C Dh encPt encT lam _ _
    · exact dynSinglePairSelf_dummyFig8SmRed C Dh encPt encT lam _

/-- Self-pair `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.redFSPrivCoin`. -/
def dynSinglePairSelf_redFSPrivCoin {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) :
    DynSinglePair (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) defaultIdKey defaultIdKey
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redFSPrivCoin i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redFSPrivCoin i) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact dynSinglePairSelf_compileFsAtomic C Dh encPt encT lam _ _
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact dynSinglePairSelf_compileFsAtomic C Dh encPt encT lam _ _
    · exact dynSinglePairSelf_dummyFig8SmRed C Dh encPt encT lam _

section ConcreteLiftedPhaseLe

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hw0 : 0 < w)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)

/-- 1/10 (`#40 challSim`): `PhaseLe R_re (20 * fig8SrcCap q + 260)`. -/
theorem dynFig8ChallSim_lifted_phaseLe :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    PhaseLe
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
        (fig8ToSessOps K decT (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q))))
      (20 * fig8SrcCap q + 260) :=
  dynFig8SingleRed_lifted_phaseLe hw0
    (dynSinglePair_challSim C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)
    (clamped_challSim_phaseLe ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)

/-- 2/10 (`#41 privRedB`): `PhaseLe R_re (20 * fig8SrcCap q + 260)` (`i < qep + 3`). -/
theorem dynFig8PrivRedB_lifted_phaseLe (i : ℕ) (hi : i < qep + 3) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    PhaseLe
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
        (fig8ToSessOps K decT (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i))))
      (20 * fig8SrcCap q + 260) :=
  dynFig8SingleRed_lifted_phaseLe hw0
    (dynSinglePair_privRedB C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q i)
    (clamped_privRedB_phaseLe ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q i hi)

/-- 3/10 (`#42 redCKAAuth`): `PhaseLe R_re (20 * fig8SrcCap q + 260)`. -/
theorem dynFig8RedCKAAuth_lifted_phaseLe (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2)) :
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    PhaseLe
      (reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
        (fig8ToSessOps K decT
          (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL))))
      (20 * fig8SrcCap q + 260) :=
  dynFig8SingleRed_lifted_phaseLe hw0
    (dynSinglePairSelf_redCKAAuth C K Dh encPt encT decT lam qep q tL)
    (clamped_redCKAAuth_phaseLe ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL htL)

/-- 4/10 (`#45 redPRNGAuth`): `PhaseLe R_re (20 * fig8SrcCap q + 260)`. -/
theorem dynFig8RedPRNGAuth_lifted_phaseLe (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2)) (t : ℕ) (ht : t < qep + 3) :
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    PhaseLe
      (reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        (fig8ToSessOps K decT
          (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t))))
      (20 * fig8SrcCap q + 260) :=
  dynFig8SingleRed_lifted_phaseLe hw0
    (dynSinglePairSelf_redPRNGAuth C K Dh encPt encT decT lam qep q tL t)
    (clamped_redPRNGAuth_phaseLe ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
      tL htL t ht)

/-- 5/10 (`#47 redFSAuth`): `PhaseLe R_re (480 * fig8SrcCap q + 1000)` (`12×` router × `2×`
`elimDynRed` × `20×` `liftC`). -/
theorem dynFig8RedFSAuth_lifted_phaseLe (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2)) :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    PhaseLe
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt)
        (fig8ToSessOps K decT
          (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t))))
      (480 * fig8SrcCap q + 1000) := by
  have hInst := dynFig8RedFSAuthExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey
    defaultIdKey decT qep q stage la j tL t
  have hStat := clamped_redFSAuth_phaseLe (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT
    decT lam qep q stage la j tL t htL
  rw [← hInst] at hStat
  obtain ⟨hSI, hSH, hSF⟩ := hStat
  simp only [instDynRed, instDynComp_cost] at hSI hSH hSF
  have hEI := elimDynComp_cost_le_two (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
    (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).init
  have hEH := elimDynComp_cost_le_two (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
    (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).handle
  have hEF := elimDynComp_cost_le_two (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
    (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).finish
  have hDynSrc : PhaseLe
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)
      (24 * fig8SrcCap q + 50) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [dynFig8RedFSAuth, elimDynRed]
      simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
      rw [comp_renameM_cost_eq]
      omega
    · dsimp only [dynFig8RedFSAuth, elimDynRed]
      simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v2, Expr.v3]
      rw [comp_renameM_cost_eq]
      omega
    · dsimp only [dynFig8RedFSAuth, elimDynRed]
      simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v2]
      rw [comp_renameM_cost_eq]
      omega
  exact (liftRe_phaseLe_twenty (K := K) (decT := decT) hw0 _ hDynSrc).mono (by omega)

/-- 6/10 (`#43 redCKAPriv`): `PhaseLe R_re (20 * fig8SrcCap q + 260)`. -/
theorem dynFig8RedCKAPriv_lifted_phaseLe (tL : Option ℕ) (i : ℕ) (hi : i < qep + 3)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    PhaseLe
      (reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
        (fig8ToSessOps K decT
          (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i))))
      (20 * fig8SrcCap q + 260) :=
  dynFig8SingleRed_lifted_phaseLe hw0
    (dynSinglePairSelf_redCKAPriv C K Dh encPt encT decT lam qep q tL i)
    (clamped_redCKAPriv_phaseLe ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
      tL i hi htL)

/-- 7/10 (`#44 redCKAPrivU`): `PhaseLe R_re (20 * fig8SrcCap q + 260)`. -/
theorem dynFig8RedCKAPrivU_lifted_phaseLe (tL : Option ℕ) (i : ℕ) (hi : i < qep + 3)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    PhaseLe
      (reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
        (fig8ToSessOps K decT
          (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i))))
      (20 * fig8SrcCap q + 260) :=
  dynFig8SingleRed_lifted_phaseLe hw0
    (dynSinglePairSelf_redCKAPrivU C K Dh encPt encT decT lam qep q tL i)
    (clamped_redCKAPrivU_phaseLe ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
      tL i hi htL)

/-- 8/10 (`#46 redPRNGPriv`): `PhaseLe R_re (20 * fig8SrcCap q + 260)`. -/
theorem dynFig8RedPRNGPriv_lifted_phaseLe (tL : Option ℕ) (i : ℕ) (hi : i < qep + 3)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    PhaseLe
      (reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        (fig8ToSessOps K decT
          (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i))))
      (20 * fig8SrcCap q + 260) :=
  dynFig8SingleRed_lifted_phaseLe hw0
    (dynSinglePairSelf_redPRNGPriv C K Dh encPt encT decT lam qep q tL i)
    (clamped_redPRNGPriv_phaseLe ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
      tL i hi htL)

/-- 9/10 (`#48 redFSPriv`): `PhaseLe R_re (20 * fig8SrcCap q + 260)`. -/
theorem dynFig8RedFSPriv_lifted_phaseLe (i : ℕ) (hi : i < qep + 3) :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    PhaseLe
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt)
        (fig8ToSessOps K decT
          (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i))))
      (20 * fig8SrcCap q + 260) :=
  dynFig8SingleRed_lifted_phaseLe hw0
    (dynSinglePairSelf_redFSPriv C K Dh encPt encT decT lam qep q i)
    (clamped_redFSPriv_phaseLe ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q i hi)

/-- 10/10 (`#49 redFSPrivCoin`): `PhaseLe R_re (20 * fig8SrcCap q + 260)`. -/
theorem dynFig8RedFSPrivCoin_lifted_phaseLe (i : ℕ) (hi : i < qep + 3) :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    PhaseLe
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt)
        (fig8ToSessOps K decT
          (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i))))
      (20 * fig8SrcCap q + 260) :=
  dynFig8SingleRed_lifted_phaseLe hw0
    (dynSinglePairSelf_redFSPrivCoin C K Dh encPt encT decT lam qep q i)
    (clamped_redFSPrivCoin_phaseLe ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
      i hi)

end ConcreteLiftedPhaseLe

/-! ### Closed `660`-Slope (`#40/#41`) & `930`-Slope (`#42–#49`) `SessAdv1Spec` Fuel-Sum Lemmas -/

private theorem ratchetCostBudgetN_ge_base (q qep : ℕ) :
    102404096 * (q * q + 2 * q + 1) ≤ ratchetCostBudgetN q (qep + 1) := by
  have hm : maxForwardJumps = 25000 := rfl
  have hsq : (q + 1) ^ 2 = q * q + 2 * q + 1 := by ring
  unfold ratchetCostBudgetN
  rw [hm, hsq]
  have h1 : 25001 ≤ 25000 + (Nat.log 2 (qep + 1) + 1) := by omega
  have h2 := Nat.mul_le_mul_left (2 ^ 12 * (q * q + 2 * q + 1)) h1
  linarith

private theorem fig8StepTD_le_linear {ℓ w n : ℕ} (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) :
    fig8StepTD ℓ w n ≤ 134 * n + 2 ^ 32 := by
  dsimp only [fig8StepTD, Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxF8]
  omega

private theorem fig8StepTS_le_linear {ℓ w n q : ℕ} (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) :
    fig8StepTS ℓ w n q ≤ 192 * n + 3776 * 2 ^ 28 * (q + 2) + 2 ^ 38 := by
  unfold fig8StepTS
  have hw' : 2 * (9 * w + 160) ≤ 3776 := by omega
  have hm :=
    Nat.mul_le_mul hw' (Nat.add_le_add_right (Nat.mul_le_mul_left 48 hℓ.le) (2 ^ 28 * (q + 2)))
  have h1 : 3776 * (48 * 10 ^ 6 + 2 ^ 28 * (q + 2)) =
      3776 * 48 * 10 ^ 6 + 3776 * 2 ^ 28 * (q + 2) := by ring
  have h2 : 96 * (48 * ℓ + 2 ^ 26) + 2048 ≤ 96 * (48 * 10 ^ 6 + 2 ^ 26) + 2048 := by linarith
  have h3 : 3776 * 48 * 10 ^ 6 + (96 * (48 * 10 ^ 6 + 2 ^ 26) + 2048) ≤ 2 ^ 38 := by norm_num
  linarith

/-- **Closed `660`-slope (`#40/#41`) `SessAdv1Spec` total-fuel inequality** on C7B's tight
`(fig8InitTD, tStep, fig8FinTD)` expressions. -/
theorem fig8_fuel_sum_660 {ℓ w n_red qep q cI cS cF : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 192)
    (hcI : cI ≤ 20 * fig8SrcCap q + 260)
    (hcS : cS ≤ 20 * fig8SrcCap q + 260)
    (hcF : cF ≤ 20 * fig8SrcCap q + 260) :
    let tInit := fig8InitTD ℓ w + (35 * cI + dynFig8XI ℓ q + 142)
    let tStep := fig8StepTD ℓ w n_red +
      (35 * cS + fig8XSTight ℓ n_red q + fig8StepTS ℓ w n_red q)
    let tFin := fig8FinTD w + (35 * cF + fig8XF + 142)
    tInit + q * tStep + tFin ≤
      131072 * ratchetCostBudgetN q (qep + 1) + 660 * (q + 1) * (n_red + 1) + 512 := by
  intro tInit tStep tFin
  have hw192 : w ≤ 192 := hWin.2
  have hcap := fig8SrcCap_le_linear hq
  clear hq
  have hrb := ratchetCostBudgetN_ge_base q qep
  have htd := fig8StepTD_le_linear (n := n_red) hw192 hℓ
  have hts := fig8StepTS_le_linear (n := n_red) (q := q) hw192 hℓ
  have hℓ' : ℓ < 1000000 := by norm_num at hℓ; exact hℓ
  have hI_le : 35 * cI ≤ 700 * (29000000 * (q + 2)) + 9100 := by linarith
  have hS_le : 35 * cS ≤ 700 * (29000000 * (q + 2)) + 9100 := by linarith
  have hF_le : 35 * cF ≤ 700 * (29000000 * (q + 2)) + 9100 := by linarith
  have hinit_le : tInit ≤ (700 * 29000000 + 2 ^ 32) * (q + 2) + 2 ^ 41 := by
    dsimp only [tInit, fig8InitTD, dynFig8XI, fig8XI]
    linarith
  have hstep_le : tStep ≤
      656 * n_red + (700 * 29000000 + 2 ^ 42 + 3776 * 2 ^ 28) * (q + 2) + 2 ^ 41 := by
    dsimp only [tStep, fig8XSTight]
    linarith
  have hqm : q * tStep ≤
      656 * (q * n_red) + (700 * 29000000 + 2 ^ 42 + 3776 * 2 ^ 28) * (q * q + 2 * q) +
        2 ^ 41 * q :=
    (Nat.mul_le_mul_left q hstep_le).trans (by ring_nf; exact le_rfl)
  have hfin_le : tFin ≤ 700 * 29000000 * (q + 2) + 2 ^ 26 := by
    dsimp only [tFin, fig8FinTD, fig8XF]
    linarith
  generalize tInit = ti, tStep = ts, tFin = tf at hinit_le hqm hfin_le ⊢
  have hnr_exp : 660 * (q + 1) * (n_red + 1) = 660 * (q * n_red) + 660 * n_red + 660 * q + 660 := by
    ring
  rw [hnr_exp]
  linarith [Nat.zero_le n_red, Nat.zero_le (q * n_red), Nat.zero_le (q * q), Nat.zero_le q]

/-- **`compileDynFig8Red` full-transducer `660`-slope (`#40/#41`) total-fuel inequality** at
`xS := fig8XSTight ℓ n_red q` (even with full `T.tInit` and `T.tFin`). -/
theorem compileDynFig8Red_fuel_sum_660 {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 192)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hPhase :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      PhaseLe (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))) (20 * fig8SrcCap q + 260)) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynFig8Red C K Dh encPt encT decT lam I w hw0 n_red q qc R₀
      (fig8XSTight ℓ n_red q)
    T.tInit + q * T.tStep + T.tFin ≤
      131072 * ratchetCostBudgetN q (qep + 1) + 660 * (q + 1) * (n_red + 1) + 512 := by
  intro hw0 T
  obtain ⟨hcI, hcS, hcF⟩ := hPhase
  have hw192 : w ≤ 192 := hWin.2
  have hcap := fig8SrcCap_le_linear hq
  clear hq
  have hrb := ratchetCostBudgetN_ge_base q qep
  have htd := fig8StepTD_le_linear (n := n_red) hw192 hℓ
  have hts := fig8StepTS_le_linear (n := n_red) (q := q) hw192 hℓ
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
  have hci_eq : (reSampR f RL).init.cost = RL.init.cost := cost_reSampC f RL.init
  have hcs_eq : (reSampR f RL).handle.cost = RL.handle.cost := cost_reSampC f RL.handle
  have hcf_eq : (reSampR f RL).finish.cost = RL.finish.cost := cost_reSampC f RL.finish
  rw [hci_eq] at hcI
  rw [hcs_eq] at hcS
  rw [hcf_eq] at hcF
  have hI_le : 35 * RL.init.cost ≤ 700 * (29000000 * (q + 2)) + 9100 := by omega
  have hS_le : 35 * RL.handle.cost ≤ 700 * (29000000 * (q + 2)) + 9100 := by omega
  have hF_le : 35 * RL.finish.cost ≤ 700 * (29000000 * (q + 2)) + 9100 := by omega
  have hstep_le : T.tStep ≤
      656 * n_red + (700 * 29000000 + 2 ^ 42 + 3776 * 2 ^ 28) * (q + 2) + 2 ^ 41 := by
    change (fig8StepTD ℓ w n_red + 5) + (35 * RL.handle.cost + fig8XSTight ℓ n_red q) +
        (7 + (2 + fig8StepTS ℓ w n_red q)) + 1 ≤ _
    dsimp only [fig8XSTight]
    omega
  have hqm : q * T.tStep ≤
      656 * (q * n_red) + (700 * 29000000 + 2 ^ 42 + 3776 * 2 ^ 28) * (q * q + 2 * q) +
        2 ^ 41 * q :=
    (Nat.mul_le_mul_left q hstep_le).trans (by ring_nf; exact le_rfl)
  have hinit_le : T.tInit ≤
      326 * n_red + (700 * 29000000 + 2 ^ 32 + 3776 * 2 ^ 28) * (q + 2) + 2 ^ 41 := by
    change (1 + (fig8StepTD ℓ w n_red + 5)) + (35 * RL.init.cost + dynFig8XI ℓ q) +
        (7 + (2 + fig8StepTS ℓ w n_red q)) + 1 ≤ _
    dsimp only [dynFig8XI, fig8XI]
    omega
  have hfin_le : T.tFin ≤
      326 * n_red + (700 * 29000000 + 3776 * 2 ^ 28) * (q + 2) + 2 ^ 39 := by
    change (fig8StepTD ℓ w n_red + 5) + (35 * RL.finish.cost + dynFig8XF) +
        (3 + (2 + fig8StepTS ℓ w n_red q)) + 1 ≤ _
    dsimp only [dynFig8XF, fig8XF]
    omega
  have hnr_exp : 660 * (q + 1) * (n_red + 1) = 660 * (q * n_red) + 660 * n_red + 660 * q + 660 := by
    ring
  rw [hnr_exp]
  omega

/-- Pointwise dominance between C7B's tight `#40/#41` `tStep` and `(compileDynFig8Red ...).tStep`. -/
theorem fig8_tight_step_le_compileDynFig8Red {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    let T := compileDynFig8Red C K Dh encPt encT decT lam I w hw0 n_red q qc R₀
      (dynFig8XS ℓ n_red q)
    fig8InitTD ℓ w + (35 * R_re.init.cost + dynFig8XI ℓ q + 142) ≤ T.tInit ∧
    fig8StepTD ℓ w n_red +
      (35 * R_re.handle.cost + fig8XSTight ℓ n_red q + fig8StepTS ℓ w n_red q) ≤ T.tStep ∧
    fig8FinTD w + (35 * R_re.finish.cost + fig8XF + 142) ≤ T.tFin := by
  intro f R_re T
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
  have hci : R_re.init.cost = RL.init.cost := cost_reSampC f RL.init
  have hcs : R_re.handle.cost = RL.handle.cost := cost_reSampC f RL.handle
  have hcf : R_re.finish.cost = RL.finish.cost := cost_reSampC f RL.finish
  have hxS := fig8XSTight_le_dynFig8XS ℓ n_red q
  refine ⟨?_, ?_, ?_⟩
  · change fig8InitTD ℓ w + (35 * R_re.init.cost + dynFig8XI ℓ q + 142) ≤
      (1 + (fig8StepTD ℓ w n_red + 5)) + (35 * RL.init.cost + dynFig8XI ℓ q) +
        (7 + (2 + fig8StepTS ℓ w n_red q)) + 1
    rw [hci]
    dsimp only [fig8InitTD, fig8StepTD, fig8StepTS,
      Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxF8]
    omega
  · change fig8StepTD ℓ w n_red +
        (35 * R_re.handle.cost + fig8XSTight ℓ n_red q + fig8StepTS ℓ w n_red q) ≤
      (fig8StepTD ℓ w n_red + 5) + (35 * RL.handle.cost + dynFig8XS ℓ n_red q) +
        (7 + (2 + fig8StepTS ℓ w n_red q)) + 1
    rw [hcs]
    omega
  · change fig8FinTD w + (35 * R_re.finish.cost + fig8XF + 142) ≤
      (fig8StepTD ℓ w n_red + 5) + (35 * RL.finish.cost + dynFig8XF) +
        (3 + (2 + fig8StepTS ℓ w n_red q)) + 1
    rw [hcf]
    dsimp only [fig8FinTD, fig8StepTD, fig8StepTS, dynFig8XF,
      Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxF8]
    omega

/-- **Closed `930`-slope (`#42–#49`) `SessAdv1Spec` total-fuel inequality** on
`compileDynFig8Red ... (dynFig8XS ℓ n_red q)` under `PhaseLe R_re (480 * fig8SrcCap q + 1000)`
(covering both `20 * fig8SrcCap q + 260` on `#42–#46, #48, #49` and `480 * fig8SrcCap q + 1000` on
`#47`). -/
theorem compileDynFig8Red_fuel_sum_930 {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 192)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hPhase :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      PhaseLe (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))) (480 * fig8SrcCap q + 1000)) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynFig8Red C K Dh encPt encT decT lam I w hw0 n_red q qc R₀
      (dynFig8XS ℓ n_red q)
    T.tInit + q * T.tStep + T.tFin ≤
      131072 * ratchetCostBudgetN q (qep + 1) + 930 * (q + 1) * (n_red + 1) + 512 := by
  intro hw0 T
  obtain ⟨hcI, hcS, hcF⟩ := hPhase
  have hw192 : w ≤ 192 := hWin.2
  have hcap := fig8SrcCap_le_linear hq
  clear hq
  have hrb := ratchetCostBudgetN_ge_base q qep
  have htd := fig8StepTD_le_linear (n := n_red) hw192 hℓ
  have hts := fig8StepTS_le_linear (n := n_red) (q := q) hw192 hℓ
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
  have hci_eq : (reSampR f RL).init.cost = RL.init.cost := cost_reSampC f RL.init
  have hcs_eq : (reSampR f RL).handle.cost = RL.handle.cost := cost_reSampC f RL.handle
  have hcf_eq : (reSampR f RL).finish.cost = RL.finish.cost := cost_reSampC f RL.finish
  rw [hci_eq] at hcI
  rw [hcs_eq] at hcS
  rw [hcf_eq] at hcF
  have hI_le : 35 * RL.init.cost ≤ 16800 * (29000000 * (q + 2)) + 35000 := by omega
  have hS_le : 35 * RL.handle.cost ≤ 16800 * (29000000 * (q + 2)) + 35000 := by omega
  have hF_le : 35 * RL.finish.cost ≤ 16800 * (29000000 * (q + 2)) + 35000 := by omega
  have hstep_le : T.tStep ≤
      926 * n_red + (16800 * 29000000 + 2 ^ 42 + 3776 * 2 ^ 28) * (q + 2) + 2 ^ 41 := by
    change (fig8StepTD ℓ w n_red + 5) + (35 * RL.handle.cost + dynFig8XS ℓ n_red q) +
        (7 + (2 + fig8StepTS ℓ w n_red q)) + 1 ≤ _
    dsimp only [dynFig8XS, fig8XS]
    omega
  have hqm : q * T.tStep ≤
      926 * (q * n_red) + (16800 * 29000000 + 2 ^ 42 + 3776 * 2 ^ 28) * (q * q + 2 * q) +
        2 ^ 41 * q :=
    (Nat.mul_le_mul_left q hstep_le).trans (by ring_nf; exact le_rfl)
  have hinit_le : T.tInit ≤
      326 * n_red + (16800 * 29000000 + 2 ^ 32 + 3776 * 2 ^ 28) * (q + 2) + 2 ^ 41 := by
    change (1 + (fig8StepTD ℓ w n_red + 5)) + (35 * RL.init.cost + dynFig8XI ℓ q) +
        (7 + (2 + fig8StepTS ℓ w n_red q)) + 1 ≤ _
    dsimp only [dynFig8XI, fig8XI]
    omega
  have hfin_le : T.tFin ≤
      326 * n_red + (16800 * 29000000 + 3776 * 2 ^ 28) * (q + 2) + 2 ^ 39 := by
    change (fig8StepTD ℓ w n_red + 5) + (35 * RL.finish.cost + dynFig8XF) +
        (3 + (2 + fig8StepTS ℓ w n_red q)) + 1 ≤ _
    dsimp only [dynFig8XF, fig8XF]
    omega
  have hnr_exp : 930 * (q + 1) * (n_red + 1) = 930 * (q * n_red) + 930 * n_red + 930 * q + 930 := by
    ring
  rw [hnr_exp]
  omega

theorem compileDynFig8Red_fuel_sum_930_of_slice {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hPhase :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      PhaseLe (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))) (480 * fig8SrcCap q + 1000)) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynFig8Red C K Dh encPt encT decT lam I w hw0 n_red q qc R₀
      (dynFig8XS ℓ n_red q)
    T.tInit + q * T.tStep + T.tFin ≤
      131072 * ratchetCostBudgetN q (qep + 1) + 930 * (q + 1) * (n_red + 1) + 512 :=
  compileDynFig8Red_fuel_sum_930 hWin hℓ (fig8_q_lt_of_slice hWin hW) C K Dh encPt encT decT lam
    I qc R₀ hPhase

/-! ## §2. Per-Field `qPrim`, Per-Phase/Total Syntactic `qGame`, & Semantic `IsQueryBoundP` (`qPred`) -/

/-- Tag weight counting primitive-oracle calls (`inl` tabled ops + tabled samplers) on `reSampI`. -/
@[expose] def wFig8Prim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → ℕ :=
  wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)

/-- Tag weight counting challenger-game calls (`inr` target-game tags) on `reSampI`. -/
@[expose] def wFig8Game {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → ℕ :=
  wBaseQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (fun _ => 1)

@[simp] theorem wFig8Prim_tags {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    (∀ o, wFig8Prim W C K Dh encPt encT decT lam I (.inl o) = 1) ∧
    (∀ s, wFig8Prim W C K Dh encPt encT decT lam I (.inr (.inl s)) = 1) ∧
    (∀ g, wFig8Prim W C K Dh encPt encT decT lam I (.inr (.inr g)) = 0) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

@[simp] theorem wFig8Game_tags {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    (∀ o, wFig8Game W C K Dh encPt encT decT lam I (.inl o) = 0) ∧
    (∀ s, wFig8Game W C K Dh encPt encT decT lam I (.inr (.inl s)) = 0) ∧
    (∀ g, wFig8Game W C K Dh encPt encT decT lam I (.inr (.inr g)) = 1) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Packaged syntactic query bounds (`qPrim` total + per-phase/total `qGame`) on a lifted re-sampled
dynamic `Fig8` reduction `R_re`. -/
structure Fig8SyntacticQueryPkg {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (qep q : ℕ)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool) : Prop where
  qPrim_le :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    CostedReduction.totalQueries
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀)))
      (wFig8Prim W C K Dh encPt encT decT lam I) (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1)
  qGame_init_le :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    Comp.queries
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (wFig8Game W C K Dh encPt encT decT lam I) (fun _ => 0)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))).init ≤ 2
  qGame_step_le :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    Comp.queries
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (wFig8Game W C K Dh encPt encT decT lam I) (fun _ => 0)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))).handle ≤ 2
  qGame_fin_eq :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    Comp.queries
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (wFig8Game W C K Dh encPt encT decT lam I) (fun _ => 0)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))).finish = 0
  qGame_total_le :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    CostedReduction.totalQueries
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀)))
      (wFig8Game W C K Dh encPt encT decT lam I) (fun _ => 0) q ≤ 2 * (q + 1)

private theorem inlOpsC_queries_eq {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (wQ : I.Tag → ℕ) (wsQ : I.smp.Samp → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t) :
    (inlOpsC (O₂ := O₂) c).queries wQ wsQ = c.queries wQ wsQ := by
  induction c <;> simp only [inlOpsC, Comp.queries, *]

private theorem reSamp_liftFig8_phase_queries_wGame {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    let wG := wFig8Game W C K Dh encPt encT decT lam I
    Comp.queries (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      wG (fun _ => 0) R_re.init = R₀.init.queries (fun _ => 1) (fun _ => 0) ∧
    Comp.queries (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      wG (fun _ => 0) R_re.handle = R₀.handle.queries (fun _ => 1) (fun _ => 0) ∧
    Comp.queries (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      wG (fun _ => 0) R_re.finish = R₀.finish.queries (fun _ => 1) (fun _ => 0) := by
  intro f R_re wG
  let J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
  have key : ∀ {Γ t} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
      (h : _),
      Comp.queries (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
        wG (fun _ => 0)
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f
          (dropSamplePtC (J := J)
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
              (inlOpsC (inlOpsC c))) h)) =
        c.queries (fun _ => 1) (fun _ => 0) := by
    intro Γ t c h
    exact (queries_reSampC f wG (fun _ => 0) _).trans
      ((dropSamplePtC_queries (J := J) wG _ h).trans
        ((liftC_queries_wBaseQ_eq (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (fun _ => 1)
          (inlOpsC (inlOpsC c))).trans
          ((inlOpsC_queries_eq _ _ _).trans (inlOpsC_queries_eq _ _ _))))
  exact ⟨key R₀.init _, key R₀.handle _, key R₀.finish _⟩

private theorem dynSinglePair_queries_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {idA idB : IdentityKey}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (hp : DynSinglePair idA idB R_def R_id) :
    (dynFig8SingleRed R_def).init.queries (fun _ => 1) (fun _ => 0) =
      R_id.init.queries (fun _ => 1) (fun _ => 0) ∧
    (dynFig8SingleRed R_def).handle.queries (fun _ => 1) (fun _ => 0) =
      R_id.handle.queries (fun _ => 1) (fun _ => 0) ∧
    (dynFig8SingleRed R_def).finish.queries (fun _ => 1) (fun _ => 0) =
      R_id.finish.queries (fun _ => 1) (fun _ => 0) := by
  cases hp with
  | splitTail σ tail hdl fin =>
      refine ⟨?_, rfl, rfl⟩
      dsimp only [dynFig8SingleRed, dynPureAuxInit, dynPureAuxBind]
      simp only [Comp.queries, zero_add]
      exact comp_renameM_queries_eq _ tail _ _
  | dummyRet hdl fin _ _ =>
      refine ⟨?_, rfl, rfl⟩
      change (Comp.bind (.ret (.snd .v0)) (.ret (.pair .unit .unit)) :
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
          [dynInTy .unit] (.prod .unit .unit)).queries (fun _ => 1) (fun _ => 0) = 0
      simp [Comp.queries]

private theorem min_ratchetCostBudgetN (q qep : ℕ) :
    10 * q + 20 ≤ ratchetCostBudgetN q (qep + 1) := by
  have h := ratchetCostBudgetN_ge_base q qep
  nlinarith

private theorem dynSinglePair_qPrim_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {idA idB : IdentityKey}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (hp : DynSinglePair idA idB R_def R_id) {qep q : ℕ}
    (hCost : R_id.totalCost q ≤ ratchetCostBudget q (qep + 1)) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    CostedReduction.totalQueries
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT (dynFig8SingleRed R_def))))
      (wFig8Prim W C K Dh encPt encT decT lam I) (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  intro f
  exact (totalQueries_reSampR f _ _ _ q).trans_le
    ((liftSessBaseRed_totalQueries _ _ q).trans_le
      (DynSessionSlices.DynSinglePair.wOpSamp_le K decT hp hCost (min_ratchetCostBudgetN q qep)))

private theorem phaseQueries_of_le_two_mul {i h f : ℕ}
    (hAll : ∀ qRun : ℕ, i + qRun * h + f ≤ 2 * qRun) (q : ℕ) :
    i ≤ 2 ∧ h ≤ 2 ∧ f = 0 ∧ i + q * h + f ≤ 2 * (q + 1) := by
  have h0 := hAll 0
  have h1 := hAll 1
  have hq := hAll q
  omega

private theorem phaseQueries_of_le_two_add_two_mul {i h f : ℕ}
    (hAll : ∀ qRun : ℕ, i + qRun * h + f ≤ 2 + 2 * qRun) (hf : f = 0) (q : ℕ) :
    i ≤ 2 ∧ h ≤ 2 ∧ f = 0 ∧ i + q * h + f ≤ 2 * (q + 1) := by
  have h0 := hAll 0
  have h3 := hAll 3
  have hq := hAll q
  omega

private theorem compilePureAuxComp_queries_zero {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (hSamp : ∀ s, (M.sampMacro s).queries (fun _ => 1) (fun _ => 0) = 0) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      c.queries (fun _ => 1) (fun _ => 0) = 0 →
      (compilePureAuxComp M c).queries (fun _ => 1) (fun _ => 0) = 0 := by
  intro Γ t c hc
  induction c with
  | ret _ => simp [compilePureAuxComp, Comp.queries]
  | sample s _ =>
      simp [compilePureAuxComp, Comp.queries, hSamp s]
  | query _ _ => simp [Comp.queries] at hc
  | bind _ _ ih1 ih2 =>
      simp only [Comp.queries, Nat.add_eq_zero_iff] at hc
      simp [compilePureAuxComp, Comp.queries, ih1 hc.1, ih2 hc.2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [Comp.queries, Nat.max_eq_zero_iff] at hc
      simp [compilePureAuxComp, Comp.queries, ih1 hc.1, ih2 hc.2]
  | iter K _ body ih | findM K _ body ih | anyM K _ body ih | mapM K _ body ih =>
      simp only [Comp.queries, mul_eq_zero] at hc
      rcases hc with rfl | hb
      · simp [compilePureAuxComp, Comp.queries]
      · simp [compilePureAuxComp, Comp.queries, ih hb]
  | consumeFirstM K _ p _ ih =>
      simp only [Comp.queries, mul_eq_zero] at hc
      rcases hc with rfl | hp
      · simp [compilePureAuxComp, Comp.queries]
      · simp [compilePureAuxComp, Comp.queries, ih hp]
  | foldM K _ _ f ih =>
      simp only [Comp.queries, mul_eq_zero] at hc
      rcases hc with rfl | hf
      · simp [compilePureAuxComp, Comp.queries]
      · simp [compilePureAuxComp, Comp.queries, ih hf]

private theorem guardRed_totalQueries_le {P : Prop} [Decidable P]
    {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out : Ty S}
    (realR : CostedReduction O I G C rIn aIn aOut out)
    (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] C.R) (dfltOut : Expr O [] out)
    {qRun b : ℕ} (hReal : realR.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ b) :
    (guardRed P realR dfltAIn dfltR dfltOut).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ b := by
  unfold guardRed
  split_ifs
  · exact hReal
  · simp [dummyRed, CostedReduction.totalQueries, Comp.queries]

private theorem compileSmAtomic_totalQueries_all {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (R) {qRun b : ℕ} (hR : R.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ b) :
    (compileSmAtomic ℓ Pt C Dh encPt encT idOf lam R).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤
      b := by
  unfold compileSmAtomic
  refine guardRed_totalQueries_le _ _ _ _ ?_
  refine (compilePureAuxRed_totalQueries_le _ _ R _ _ _ _ ?_ ?_ qRun).trans hR
  · intro s; cases s <;> simp [smPureAuxBundle, smSampMacro, Comp.queries]
  · intro g; cases g <;> simp [Comp.queries]

private theorem compileCkaAtomic_totalQueries_all {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (B0 : ℕ) (R) {qRun b : ℕ} (hR : R.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ b) :
    (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R).totalQueries
      (fun _ => 1) (fun _ => 0) qRun ≤ b := by
  unfold compileCkaAtomic
  refine guardRed_totalQueries_le _ _ _ _ ?_
  refine (compilePureAuxRed_totalQueries_le _ _ R _ _ _ _ ?_ ?_ qRun).trans hR
  · intro s; cases s <;> simp [ckaPureAuxBundle, ckaSampMacro, Comp.queries]
  · intro g; cases g <;> simp [Comp.queries]

private theorem compilePrngAtomic_totalQueries_all {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (B0 : ℕ) (R) {qRun b : ℕ} (hR : R.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ b) :
    (compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R).totalQueries
      (fun _ => 1) (fun _ => 0) qRun ≤ b := by
  unfold compilePrngAtomic
  refine guardRed_totalQueries_le _ _ _ _ ?_
  refine (compilePureAuxRed_totalQueries_le _ _ R _ _ _ _ ?_ ?_ qRun).trans hR
  · intro s; cases s <;> simp [prngPureAuxBundle, prngSampMacro, Comp.queries]
  · intro g; cases g <;> simp [Comp.queries]

private def finishQueries0 {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {C : GameCodec S G}
    {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G C rIn aIn aOut out) : ℕ :=
  R.finish.queries (fun _ => 1) (fun _ => 0)

private theorem guardRed_finish_queries_zero {P : Prop} [Decidable P]
    {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out : Ty S}
    (realR : CostedReduction O I G C rIn aIn aOut out)
    (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] C.R) (dfltOut : Expr O [] out)
    (hReal : finishQueries0 realR = 0) :
    finishQueries0 (guardRed P realR dfltAIn dfltR dfltOut) = 0 := by
  by_cases h : P <;> simp only [guardRed, h, ↓reduceIte]
  · exact hReal
  · rfl

private theorem compilePrngAtomic_finish_queries_zero {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (B0 : ℕ) (R) (hf : finishQueries0 R = 0) :
    finishQueries0 (compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) = 0 := by
  unfold compilePrngAtomic
  refine guardRed_finish_queries_zero _ _ _ _ ?_
  have h0 := compilePureAuxComp_queries_zero
    (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (fun s => by cases s <;> simp [prngPureAuxBundle, prngSampMacro, Comp.queries])
    R.finish hf
  dsimp only [finishQueries0, compilePureAuxRed, Comp.wkTop3]
  simp only [Comp.queries, comp_renameM_queries_eq, h0, add_zero]

private theorem compileFsAtomic_totalQueries_all {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (B0 : ℕ) (R) {qRun b : ℕ} (hR : R.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ b) :
    (compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R).totalQueries
      (fun _ => 1) (fun _ => 0) qRun ≤ b := by
  unfold compileFsAtomic
  refine guardRed_totalQueries_le _ _ _ _ ?_
  refine (compilePureAuxRed_totalQueries_le _ _ R _ _ _ _ ?_ ?_ qRun).trans hR
  · intro s; cases s <;> simp [fsPureAuxBundle, fsSampMacro, Comp.queries]
  · intro g; cases g <;> simp [Comp.queries]

private theorem compileFsMultiAtomic_totalQueries_all {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (stage la : Bool) (j qep qR B0 : ℕ) (R) {qRun b : ℕ}
    (hR : R.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ b) :
    (compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).totalQueries
      (fun _ => 1) (fun _ => 0) qRun ≤ b := by
  unfold compileFsMultiAtomic
  split_ifs with hP
  · refine (substQueryRed_totalQueries_le _ _ _ (fun _ => 1) (fun _ => 1)
      (fun _ {_} _ => by simp [Comp.queries])
      (fun g =>
        (routerQueryMacro_cost_queries ℓ Pt C Dh encPt encT idOf lam hP.1 stage la hP.2.1 g).2)
      _ qRun).trans ?_
    refine (compilePureAuxRed_totalQueries_le _ _ _ _ _ _ _
      (fun s => by cases s <;> rfl)
      (fun g => by cases g <;> rfl) qRun).trans hR
  · simp [CostedReduction.totalQueries, Comp.queries]

private theorem redCKAAuthBucketProg_totalQueries_all
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
    {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
    {fsInitSender : K → SS} {fsInitReceiver : K → RS}
    {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
    {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
    {lam : I} {defaultE : E}
    {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I} {sampK : ProbComp K}
    (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (qRun : ℕ) :
    (CryptoGames.SM.Construction.redCKAAuthBucketProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip tL).totalQueries
      (fun _ => 1) (fun _ => 0) qRun ≤ 2 * qRun := by
  simp only [CostedReduction.totalQueries, CryptoGames.SM.Construction.redCKAAuthBucketProg,
    CryptoGames.SM.Construction.initCKAEStateC_queries, CryptoGames.SM.Engine.deliverEC,
    CryptoGames.SM.Engine.injectEC, CryptoGames.SM.Engine.vSendC, CryptoGames.SM.Engine.vSendStep1C,
    CryptoGames.SM.Engine.vRecvC, CryptoGames.SM.Engine.vRecvStep1C, CryptoGames.SM.Engine.commitEC,
    CryptoGames.SM.Construction.hooksCKABucketC, CryptoGames.SM.Construction.ckaStartSendC,
    CryptoGames.SM.Construction.ckaFsSendC, CryptoGames.SM.Construction.ckaFsRecvC,
    CryptoGames.SM.Construction.ckaCommitC, CryptoGames.SM.Construction.ckaRevealC,
    Comp.queries, zero_add, add_zero, max_self, Nat.zero_max, Nat.max_zero, Nat.reduceAdd,
    show max 2 1 = 2 from rfl]
  omega

private theorem redCKAPrivUProg_totalQueries_all
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
    {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
    {fsInitSender : K → SS} {fsInitReceiver : K → RS}
    {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
    {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
    {lam : I} {defaultE : E}
    {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I} {sampK : ProbComp K}
    (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (i qRun : ℕ) :
    (CryptoGames.SM.Construction.redCKAPrivUProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip tL i).totalQueries
      (fun _ => 1) (fun _ => 0) qRun ≤ 2 * qRun := by
  simp [CostedReduction.totalQueries, CryptoGames.SM.Construction.redCKAPrivUProg,
    CryptoGames.SM.Construction.initCKAEStateC_queries, CryptoGames.SM.Engine.privOutC,
    CryptoGames.SM.Engine.implEC, CryptoGames.SM.Engine.transmitEC, CryptoGames.SM.Engine.challEC,
    CryptoGames.SM.Engine.deliverEC, CryptoGames.SM.Engine.injectEC, CryptoGames.SM.Engine.corrEC,
    CryptoGames.SM.Engine.vSendC, CryptoGames.SM.Engine.vSendStep1C,
    CryptoGames.SM.Engine.vRecvC, CryptoGames.SM.Engine.vRecvStep1C,
    CryptoGames.SM.Engine.commitEC, CryptoGames.SM.Construction.hooksCKAUC,
    CryptoGames.SM.Construction.ckaStartSendUC, Comp.queries, Nat.mul_comm]

private theorem redFSPrivUniProg_totalQueries_all
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
    {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
    {fsInitSender : K → SS} {fsInitReceiver : K → RS}
    {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
    {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
    {lam : I} {defaultE : E}
    {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I} {sampK : ProbComp K}
    (L B Δcka qep maxSkip i qRun : ℕ) :
    (CryptoGames.SM.Construction.redFSPrivUniProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip i).totalQueries
      (fun _ => 1) (fun _ => 0) qRun ≤ 2 * qRun := by
  simp [CostedReduction.totalQueries, CryptoGames.SM.Construction.redFSPrivUniProg,
    CryptoGames.SM.Construction.implUniEC, CryptoGames.SM.Construction.initFSEStateC_queries,
    CryptoGames.SM.Engine.implEC, CryptoGames.SM.Engine.transmitEC, CryptoGames.SM.Engine.challEC,
    CryptoGames.SM.Engine.deliverEC, CryptoGames.SM.Engine.injectEC, CryptoGames.SM.Engine.corrEC,
    CryptoGames.SM.Engine.vSendC, CryptoGames.SM.Engine.vSendStep1C,
    CryptoGames.SM.Engine.vRecvC, CryptoGames.SM.Engine.vRecvStep1C,
    CryptoGames.SM.Engine.commitEC, CryptoGames.SM.Construction.hooksFSC, Comp.queries]
  omega

private theorem redFSPrivUniCoinProg_totalQueries_all
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
    {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
    {fsInitSender : K → SS} {fsInitReceiver : K → RS}
    {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
    {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
    {lam : I} {defaultE : E}
    {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I} {sampK : ProbComp K}
    (L B Δcka qep maxSkip i qRun : ℕ) :
    (CryptoGames.SM.Construction.redFSPrivUniCoinProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam)
      (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip i).totalQueries
      (fun _ => 1) (fun _ => 0) qRun ≤ 2 * qRun := by
  simp [CostedReduction.totalQueries, CryptoGames.SM.Construction.redFSPrivUniCoinProg,
    CryptoGames.SM.Construction.implUniEC, CryptoGames.SM.Construction.initFSEStateC_queries,
    CryptoGames.SM.Engine.implEC, CryptoGames.SM.Engine.transmitEC, CryptoGames.SM.Engine.challEC,
    CryptoGames.SM.Engine.deliverEC, CryptoGames.SM.Engine.injectEC, CryptoGames.SM.Engine.corrEC,
    CryptoGames.SM.Engine.vSendC, CryptoGames.SM.Engine.vSendStep1C,
    CryptoGames.SM.Engine.vRecvC, CryptoGames.SM.Engine.vRecvStep1C,
    CryptoGames.SM.Engine.commitEC, CryptoGames.SM.Construction.hooksFSC, Comp.queries]
  omega

section SyntacticAndSemanticQueries

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hw0 : 0 < w)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)

/-- 1/10 (`#40 challSim`) syntactic query package (`qPrim ≤ ratchetCostBudgetN q (qep + 1)`,
`init ≤ 2`, `step ≤ 2`, `fin = 0`, `total ≤ 2 * (q + 1)`). -/
theorem dynFig8ChallSim_queryPkg :
    Fig8SyntacticQueryPkg hw0 (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) qep q
      (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) := by
  have hb := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh
    encPt encT decT lam qep q).2.1
  have hp := dynSinglePair_challSim (ℓ := ℓ) C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
  have hre := reSamp_liftFig8_phase_queries_wGame (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt)
    (K := K) (decT := decT) hw0
    (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
  have hdyn := dynSinglePair_queries_eq hp
  have hAll : ∀ qRun : ℕ,
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.challSim.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ 2 * qRun := by
    intro qRun
    rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily
    split_ifs <;> rw [v1SessionRedsHaltedRaw_eq] <;>
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, fig8RedsInst] <;>
      exact (compileSmAtomic_totalQueries_all C Dh encPt encT _ lam _
        (by rw [CryptoGames.SM.challSimProg_totalQueries])).trans (by omega)
  obtain ⟨hi, hh, hf, htot⟩ := phaseQueries_of_le_two_mul hAll q
  have hi_eq := hre.1.trans hdyn.1
  have hh_eq := hre.2.1.trans hdyn.2.1
  have hf_eq := hre.2.2.trans hdyn.2.2
  refine ⟨dynSinglePair_qPrim_le hw0 hp hb.1.1,
    hi_eq.trans_le hi, hh_eq.trans_le hh, hf_eq.trans hf, ?_⟩
  intro f
  dsimp only [CostedReduction.totalQueries]
  rw [hi_eq, hh_eq, hf_eq]; exact htot

/-- 2/10 (`#41 privRedB`) syntactic query package (`i < qep + 2`). -/
theorem dynFig8PrivRedB_queryPkg (i : ℕ) (hi : i < qep + 2) :
    Fig8SyntacticQueryPkg hw0 (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) qep q
      (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) := by
  have hb := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh
    encPt encT decT lam qep q).2.1
  have hp := dynSinglePair_privRedB (ℓ := ℓ) C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q i
  have hre := reSamp_liftFig8_phase_queries_wGame (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt)
    (K := K) (decT := decT) hw0
    (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i)
  have hdyn := dynSinglePair_queries_eq hp
  have hAll : ∀ qRun : ℕ,
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.privRedB i).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ 2 * qRun := by
    intro qRun
    rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily
    split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]
      exact (compileSmAtomic_totalQueries_all C Dh encPt encT _ lam _
        (by rw [CryptoGames.SM.privRedBProg_totalQueries])).trans (by omega)
    · rw [v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      split_ifs
      · exact (compileSmAtomic_totalQueries_all C Dh encPt encT _ lam _
          (by rw [CryptoGames.SM.privRedBProg_totalQueries])).trans (by omega)
      · simp [dummyFig8SmRed, CostedReduction.totalQueries, Comp.queries]
  obtain ⟨hi0, hh0, hf0, htot⟩ := phaseQueries_of_le_two_mul hAll q
  have hi_eq := hre.1.trans hdyn.1
  have hh_eq := hre.2.1.trans hdyn.2.1
  have hf_eq := hre.2.2.trans hdyn.2.2
  refine ⟨dynSinglePair_qPrim_le hw0 hp (hb.2.1 i hi).1,
    hi_eq.trans_le hi0, hh_eq.trans_le hh0, hf_eq.trans hf0, ?_⟩
  intro f
  dsimp only [CostedReduction.totalQueries]
  rw [hi_eq, hh_eq, hf_eq]; exact htot

/-- 3/10 (`#42 redCKAAuth`) syntactic query package. -/
theorem dynFig8RedCKAAuth_queryPkg (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2)) :
    Fig8SyntacticQueryPkg hw0 (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) qep q
      (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL) := by
  have hb := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh
    encPt encT decT lam qep q).2.1
  have hp := dynSinglePairSelf_redCKAAuth (ℓ := ℓ) C K Dh encPt encT decT lam qep q tL
  have hre := reSamp_liftFig8_phase_queries_wGame (W := CkaG Pt) (I := ckaTargetIface ℓ Pt)
    (K := K) (decT := decT) hw0
    (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL)
  have hdyn := dynSinglePair_queries_eq hp
  have hAll : ∀ qRun : ℕ,
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redCKAAuth tL).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ 2 * qRun := by
    intro qRun
    rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily
    split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]
      exact compileCkaAtomic_totalQueries_all C Dh encPt encT _ lam _ _
        (redCKAAuthBucketProg_totalQueries_all _ _ _ _ _ _ _)
    · rw [v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      split_ifs
      · exact compileCkaAtomic_totalQueries_all C Dh encPt encT _ lam _ _
          (redCKAAuthBucketProg_totalQueries_all _ _ _ _ _ _ _)
      · simp [dummyFig8SmRed, CostedReduction.totalQueries, Comp.queries]
  obtain ⟨hi0, hh0, hf0, htot⟩ := phaseQueries_of_le_two_mul hAll q
  have hi_eq := hre.1.trans hdyn.1
  have hh_eq := hre.2.1.trans hdyn.2.1
  have hf_eq := hre.2.2.trans hdyn.2.2
  refine ⟨dynSinglePair_qPrim_le hw0 hp (hb.2.2.1 tL htL).1,
    hi_eq.trans_le hi0, hh_eq.trans_le hh0, hf_eq.trans hf0, ?_⟩
  intro f
  dsimp only [CostedReduction.totalQueries]
  rw [hi_eq, hh_eq, hf_eq]; exact htot

/-- 4/10 (`#45 redPRNGAuth`) syntactic query package. -/
theorem dynFig8RedPRNGAuth_queryPkg (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3)) :
    Fig8SyntacticQueryPkg hw0 (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) qep q
      (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) := by
  have hb := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh
    encPt encT decT lam qep q).2.1
  have hp := dynSinglePairSelf_redPRNGAuth (ℓ := ℓ) C K Dh encPt encT decT lam qep q tL t
  have hre := reSamp_liftFig8_phase_queries_wGame (W := PrngG Pt) (I := prngTargetIface ℓ Pt)
    (K := K) (decT := decT) hw0
    (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t)
  have hdyn := dynSinglePair_queries_eq hp
  let _ : Inhabited Pt := ⟨0⟩
  have hAll : ∀ qRun : ℕ,
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redPRNGAuth tL t).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤
        2 + 2 * qRun := by
    intro qRun
    rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily
    split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]
      exact compilePrngAtomic_totalQueries_all C Dh encPt encT _ lam _ _
        (by rw [redPRNGAuthBucketHybridProg_totalQueries]; omega)
    · rw [v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      split_ifs
      · exact compilePrngAtomic_totalQueries_all C Dh encPt encT _ lam _ _
          (by rw [redPRNGAuthBucketHybridProg_totalQueries]; omega)
      · simp [dummyFig8SmRed, CostedReduction.totalQueries, Comp.queries]
  have hfZero :
      finishQueries0 ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh
        encPt encT decT lam qep q).fig8.redPRNGAuth tL t) = 0 := by
    rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily
    split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]
      exact compilePrngAtomic_finish_queries_zero C Dh encPt encT _ lam _ _ rfl
    · rw [v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      split_ifs
      · exact compilePrngAtomic_finish_queries_zero C Dh encPt encT _ lam _ _ rfl
      · rfl
  obtain ⟨hi0, hh0, hf0, htot⟩ := phaseQueries_of_le_two_add_two_mul hAll hfZero q
  have hi_eq := hre.1.trans hdyn.1
  have hh_eq := hre.2.1.trans hdyn.2.1
  have hf_eq := hre.2.2.trans hdyn.2.2
  refine ⟨dynSinglePair_qPrim_le hw0 hp (hb.2.2.2.1 tL htL t ht).1,
    hi_eq.trans_le hi0, hh_eq.trans_le hh0, hf_eq.trans hf0, ?_⟩
  intro f
  dsimp only [CostedReduction.totalQueries]
  rw [hi_eq, hh_eq, hf_eq]; exact htot

private theorem guardQ_queries_congr_het {S : Sig} {Oₐ Oᵦ : Ops S}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    (tbl₁ : OpQTbl Oₐ T₁) (tbl₂ : OpQTbl Oᵦ T₂)
    {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (e₁ : Expr Oₐ Γ₁ t) (e₂ : Expr Oᵦ Γ₂ t)
    (c₁ : Comp Oₐ I₁ Γ₁ t) (c₂ : Comp Oᵦ I₂ Γ₂ t)
    {w₁ : I₁.Tag → ℕ} {ws₁ : I₁.smp.Samp → ℕ}
    {w₂ : I₂.Tag → ℕ} {ws₂ : I₂.smp.Samp → ℕ}
    (hq : qFree tbl₁ e₁ = qFree tbl₂ e₂)
    (hc : c₁.queries w₁ ws₁ = c₂.queries w₂ ws₂) :
    (guardQ tbl₁ e₁ c₁).queries w₁ ws₁ = (guardQ tbl₂ e₂ c₂).queries w₂ ws₂ := by
  unfold guardQ
  rw [hq]
  cases qFree tbl₂ e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries, hc]

private theorem ite_queries_congr_het {S : Sig} {Oₐ Oᵦ : Ops S}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    {b₁ b₂ : Bool} {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (c₁ d₁ : Comp Oₐ I₁ Γ₁ t) (c₂ d₂ : Comp Oᵦ I₂ Γ₂ t)
    {w₁ : I₁.Tag → ℕ} {ws₁ : I₁.smp.Samp → ℕ}
    {w₂ : I₂.Tag → ℕ} {ws₂ : I₂.smp.Samp → ℕ}
    (hb : b₁ = b₂)
    (hc : c₁.queries w₁ ws₁ = c₂.queries w₂ ws₂)
    (hd : d₁.queries w₁ ws₁ = d₂.queries w₂ ws₂) :
    (if b₁ then c₁ else d₁).queries w₁ ws₁ = (if b₂ then c₂ else d₂).queries w₂ ws₂ := by
  rw [hb]
  cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, hc, hd]

private theorem liftE_sum_inlOpsE_queries_wOpSamp {S : Sig} {O₁ O₂ : Ops S}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T')
    (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T') (stbl : SampQTbl I T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) :
    (liftE I E (OpQTbl.sum t₁ t₂) stbl (inlOpsE (O₂ := O₂) e)).queries
        (wOpSamp I E (OpQTbl.sum t₁ t₂) stbl) (fun _ => 0) =
      (liftE I E t₁ stbl e).queries (wOpSamp I E t₁ stbl) (fun _ => 0) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
    dsimp only [inlOpsE, liftE]
    have his : ((OpQTbl.sum t₁ t₂) (.inl o)).isSome = (t₁ o).isSome := by
      dsimp only [OpQTbl.sum]; cases t₁ o <;> rfl
    by_cases h : (t₁ o).isSome = true
    · have h' : ((OpQTbl.sum t₁ t₂) (.inl o)).isSome = true := his.trans h
      rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h)]
      simp only [Comp.queries, wOpSamp_inl]
      exact congrArg (· + (1 + 0)) iha
    · have h' : ¬ (((OpQTbl.sum t₁ t₂) (.inl o)).isSome = true) := by rw [his]; exact h
      rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_right_of_eq_false (eq_false h)]
      exact guardQ_queries_congr_het (OpQTbl.sum t₁ t₂) t₁
        (Expr.op (O := Ops.sum O₁ O₂) (Sum.inl o) (inlOpsE a)) (.op o a) _ _
        (qFree_sum_inlOpsE t₁ t₂ (.op o a))
        (by simp only [Comp.queries]; exact congrArg (· + 0) iha)
  | _ =>
    simp only [inlOpsE, liftE]
    refine guardQ_queries_congr_het (OpQTbl.sum t₁ t₂) t₁ _ _ _ _
      (by simp only [qFree, qFree_sum_inlOpsE]) ?_
    simp only [Comp.queries, Comp.wk1, Comp.wk2, comp_renameM_queries_eq, *]

private theorem liftC_sum_inlOpsC_queries_wOpSamp {S : Sig} {O₁ O₂ : Ops S}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T')
    (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T') (stbl : SampQTbl I T')
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t) :
    (liftC I E (OpQTbl.sum t₁ t₂) stbl (inlOpsC (O₂ := O₂) c)).queries
        (wOpSamp I E (OpQTbl.sum t₁ t₂) stbl) (fun _ => 0) =
      (liftC I E t₁ stbl c).queries (wOpSamp I E t₁ stbl) (fun _ => 0) := by
  induction c with
  | ret e => exact liftE_sum_inlOpsE_queries_wOpSamp I E t₁ t₂ stbl e
  | bind _ _ ihc ihk => simp only [inlOpsC, liftC, Comp.queries, ihc, ihk]
  | sample s e =>
    dsimp only [inlOpsC, liftC]
    by_cases hs : (stbl s).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hs), dite_eq_left_of_eq_true (eq_true hs)]
      exact ite_queries_congr_het _ _ _ _ (qFree_sum_inlOpsE t₁ t₂ e) rfl
        (by simp only [Comp.queries, wOpSamp_inr_inl, liftE_sum_inlOpsE_queries_wOpSamp])
    · rw [dite_eq_right_of_eq_false (eq_false hs), dite_eq_right_of_eq_false (eq_false hs)]
      exact ite_queries_congr_het _ _ _ _ (qFree_sum_inlOpsE t₁ t₂ e) rfl
        (by simp only [Comp.queries, liftE_sum_inlOpsE_queries_wOpSamp])
  | query g e =>
    dsimp only [inlOpsC, liftC]
    exact ite_queries_congr_het _ _ _ _ (qFree_sum_inlOpsE t₁ t₂ e) rfl
      (by simp only [Comp.queries, wOpSamp_inr_inr, liftE_sum_inlOpsE_queries_wOpSamp])
  | _ =>
    simp only [inlOpsC, liftC]
    refine ite_queries_congr_het _ _ _ _ (by simp only [qFree_sum_inlOpsE])
      (by simp only [Comp.queries, *]) ?_
    simp only [Comp.queries, Comp.wk1, comp_renameM_queries_eq,
      liftE_sum_inlOpsE_queries_wOpSamp, *]

private theorem liftRed_sum_inlOpsRed_totalQueries_wOpSamp {S : Sig} {O₁ O₂ : Ops S}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T')
    (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T') (stbl : SampQTbl I T')
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O₁ I G Cd rIn aIn aOut out) (q : ℕ) :
    (liftRed I E (OpQTbl.sum t₁ t₂) stbl (inlOpsRed (O₂ := O₂) R)).totalQueries
        (wOpSamp I E (OpQTbl.sum t₁ t₂) stbl) (fun _ => 0) q =
      (liftRed I E t₁ stbl R).totalQueries (wOpSamp I E t₁ stbl) (fun _ => 0) q := by
  dsimp only [CostedReduction.totalQueries, liftRed, inlOpsRed]
  rw [liftC_sum_inlOpsC_queries_wOpSamp, liftC_sum_inlOpsC_queries_wOpSamp,
    liftC_sum_inlOpsC_queries_wOpSamp]

omit [BitCodec Pt] in
private theorem liftRed_fig8ToSessOps_totalQueries_wOpSamp {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) :
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (fig8ToSessOps K decT R₀)).totalQueries
        (wFig8Prim W C K Dh encPt encT decT lam I) (fun _ => 0) q =
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (fig8Tbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C Dh encPt encT lam)
        (ptStbl ℓ Pt W I) R₀).totalQueries
        (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (fig8Tbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C Dh encPt encT lam)
          (ptStbl ℓ Pt W I))
        (fun _ => 0) q := by
  unfold wFig8Prim fig8ToSessOps sessTblL sessTbl
  exact (liftRed_sum_inlOpsRed_totalQueries_wOpSamp _ _ _ _ _ _ q).trans
    (liftRed_sum_inlOpsRed_totalQueries_wOpSamp _ _ _ _ _ R₀ q)

/-- 5/10 (`#47 redFSAuth`) syntactic query package. -/
theorem dynFig8RedFSAuth_queryPkg (stage la : Bool) (j : ℕ) (hj : j < q + 1)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3)) :
    Fig8SyntacticQueryPkg hw0 (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) qep q
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  have hb := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh
    encPt encT decT lam qep q).2.1
  have hre := reSamp_liftFig8_phase_queries_wGame (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt)
    (K := K) (decT := decT) hw0
    (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)
  have hInst := dynFig8RedFSAuthExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey
    defaultIdKey decT qep q stage la j tL t
  let R_stat := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt
    encT decT lam qep q).fig8.redFSAuth stage la j tL t
  have hPhEq :
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).init.queries
        (fun _ => 1) (fun _ => 0) = R_stat.init.queries (fun _ => 1) (fun _ => 0) ∧
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).handle.queries
        (fun _ => 1) (fun _ => 0) = R_stat.handle.queries (fun _ => 1) (fun _ => 0) ∧
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).finish.queries
        (fun _ => 1) (fun _ => 0) = R_stat.finish.queries (fun _ => 1) (fun _ => 0) := by
    refine ⟨?_, ?_, ?_⟩
    · change _ = ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt
        encT decT lam qep q).fig8.redFSAuth stage la j tL t).init.queries _ _
      rw [← hInst]
      dsimp only [dynFig8RedFSAuth, elimDynRed, instDynRed]
      simp only [Comp.queries, comp_renameM_queries_eq, elimDynComp_queries, instDynComp_queries,
        zero_add, add_zero]
    · change _ = ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt
        encT decT lam qep q).fig8.redFSAuth stage la j tL t).handle.queries _ _
      rw [← hInst]
      dsimp only [dynFig8RedFSAuth, elimDynRed, instDynRed]
      simp only [Comp.queries, comp_renameM_queries_eq, elimDynComp_queries, instDynComp_queries,
        zero_add, add_zero]
    · change _ = ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt
        encT decT lam qep q).fig8.redFSAuth stage la j tL t).finish.queries _ _
      rw [← hInst]
      dsimp only [dynFig8RedFSAuth, elimDynRed, instDynRed]
      simp only [Comp.queries, comp_renameM_queries_eq, elimDynComp_queries, instDynComp_queries,
        zero_add]
  have hAll : ∀ qRun : ℕ, R_stat.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ 2 * qRun := by
    intro qRun
    change ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt
      encT decT lam qep q).fig8.redFSAuth stage la j tL t).totalQueries _ _ qRun ≤ _
    let _ : Inhabited Pt := ⟨0⟩
    rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily
    split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]
      exact compileFsMultiAtomic_totalQueries_all C Dh encPt encT _ lam stage la _ _ _ _ _
        (redFSAuthMultiBucketProg_totalQueries _ _ _ _ _ _ _ _ _ qRun)
    · rw [v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      split_ifs
      · exact compileFsMultiAtomic_totalQueries_all C Dh encPt encT _ lam stage la _ _ _ _ _
          (redFSAuthMultiBucketProg_totalQueries _ _ _ _ _ _ _ _ _ qRun)
      · simp [dummyFig8SmRed, CostedReduction.totalQueries, Comp.queries]
  obtain ⟨hi0, hh0, hf0, htot⟩ := phaseQueries_of_le_two_mul hAll q
  have hi_eq := hre.1.trans hPhEq.1
  have hh_eq := hre.2.1.trans hPhEq.2.1
  have hf_eq := hre.2.2.trans hPhEq.2.2
  refine ⟨?_, hi_eq.trans_le hi0, hh_eq.trans_le hh0, hf_eq.trans hf0, ?_⟩
  · intro f
    refine (totalQueries_reSampR f _ _ _ q).trans_le
      ((liftSessBaseRed_totalQueries _ _ q).trans_le ?_)
    have hLiftEq :
        (liftRed (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (fig8ToSessOps K decT
            (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t))).totalQueries
          (wFig8Prim (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
          (fun _ => 0) q =
        (liftRed (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (fig8ToSessOps K decT R_stat)).totalQueries
          (wFig8Prim (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
          (fun _ => 0) q := by
      rw [liftRed_fig8ToSessOps_totalQueries_wOpSamp C K Dh encPt encT decT lam q
            (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt),
          liftRed_fig8ToSessOps_totalQueries_wOpSamp C K Dh encPt encT decT lam q
            (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)]
      exact liftRed_dynFig8RedFSAuth_totalQueries_eq (Pt := Pt) ℓ C Dh encPt encT lam K
        defaultIdKey defaultIdKey decT qep q stage la j tL t _ _ _
        (fun _ => rfl) _ _ q
    rw [hLiftEq]
    refine (liftRed_totalQueries_wOpSamp_le_totalCost
      (fun o ho => atomicSessionOps_tabled_cost_pos o ho)
      (fun s hs => by
        rcases s with _ | _ | (_ | _ | _ | _)
        · exact nomatch hs
        · exact nomatch hs
        · exact nomatch hs
        · exact nomatch hs
        · exact nomatch hs
        · simp [ReductionDsl.AtomicUnifBase.cost])
      (fig8ToSessOps K decT R_stat) q).trans ?_
    rw [Computational.Proofs.WordRAM.Session.Fig8Compile.fig8ToSessOps_totalCost]
    exact (hb.2.2.2.2.1 tL htL t ht j hj stage la).1
  · intro f
    dsimp only [CostedReduction.totalQueries]
    rw [hi_eq, hh_eq, hf_eq]; exact htot

/-- 6/10 (`#43 redCKAPriv`) syntactic query package. -/
theorem dynFig8RedCKAPriv_queryPkg (tL : Option ℕ) (i : ℕ) (hi : i < qep + 2)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    Fig8SyntacticQueryPkg hw0 (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) qep q
      (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) := by
  have hb := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh
    encPt encT decT lam qep q).2.1
  have hp := dynSinglePairSelf_redCKAPriv (ℓ := ℓ) C K Dh encPt encT decT lam qep q tL i
  have hre := reSamp_liftFig8_phase_queries_wGame (W := CkaG Pt) (I := ckaTargetIface ℓ Pt)
    (K := K) (decT := decT) hw0
    (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i)
  have hdyn := dynSinglePair_queries_eq hp
  have hAll : ∀ qRun : ℕ,
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redCKAPriv tL i).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤
        2 * qRun := by
    intro qRun
    rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily
    split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]
      exact compileCkaAtomic_totalQueries_all C Dh encPt encT _ lam _ _
        (by rw [CryptoGames.SM.Construction.redCKAPrivProg_totalQueries]; omega)
    · rw [v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      split_ifs
      · exact compileCkaAtomic_totalQueries_all C Dh encPt encT _ lam _ _
          (by rw [CryptoGames.SM.Construction.redCKAPrivProg_totalQueries]; omega)
      · simp [dummyFig8SmRed, CostedReduction.totalQueries, Comp.queries]
  obtain ⟨hi0, hh0, hf0, htot⟩ := phaseQueries_of_le_two_mul hAll q
  have hi_eq := hre.1.trans hdyn.1
  have hh_eq := hre.2.1.trans hdyn.2.1
  have hf_eq := hre.2.2.trans hdyn.2.2
  refine ⟨dynSinglePair_qPrim_le hw0 hp (hb.2.2.2.2.2.1 i hi tL htL).1,
    hi_eq.trans_le hi0, hh_eq.trans_le hh0, hf_eq.trans hf0, ?_⟩
  intro f
  dsimp only [CostedReduction.totalQueries]
  rw [hi_eq, hh_eq, hf_eq]; exact htot

/-- 7/10 (`#44 redCKAPrivU`) syntactic query package. -/
theorem dynFig8RedCKAPrivU_queryPkg (tL : Option ℕ) (i : ℕ) (hi : i < qep + 2)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    Fig8SyntacticQueryPkg hw0 (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) qep q
      (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) := by
  have hb := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh
    encPt encT decT lam qep q).2.1
  have hp := dynSinglePairSelf_redCKAPrivU (ℓ := ℓ) C K Dh encPt encT decT lam qep q tL i
  have hre := reSamp_liftFig8_phase_queries_wGame (W := CkaG Pt) (I := ckaTargetIface ℓ Pt)
    (K := K) (decT := decT) hw0
    (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i)
  have hdyn := dynSinglePair_queries_eq hp
  have hAll : ∀ qRun : ℕ,
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redCKAPrivU tL i).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤
        2 * qRun := by
    intro qRun
    rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily
    split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]
      exact compileCkaAtomic_totalQueries_all C Dh encPt encT _ lam _ _
        (redCKAPrivUProg_totalQueries_all _ _ _ _ _ _ _ _)
    · rw [v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      split_ifs
      · exact compileCkaAtomic_totalQueries_all C Dh encPt encT _ lam _ _
          (redCKAPrivUProg_totalQueries_all _ _ _ _ _ _ _ _)
      · simp [dummyFig8SmRed, CostedReduction.totalQueries, Comp.queries]
  obtain ⟨hi0, hh0, hf0, htot⟩ := phaseQueries_of_le_two_mul hAll q
  have hi_eq := hre.1.trans hdyn.1
  have hh_eq := hre.2.1.trans hdyn.2.1
  have hf_eq := hre.2.2.trans hdyn.2.2
  refine ⟨dynSinglePair_qPrim_le hw0 hp (hb.2.2.2.2.2.2.1 i hi tL htL).1,
    hi_eq.trans_le hi0, hh_eq.trans_le hh0, hf_eq.trans hf0, ?_⟩
  intro f
  dsimp only [CostedReduction.totalQueries]
  rw [hi_eq, hh_eq, hf_eq]; exact htot

/-- 8/10 (`#46 redPRNGPriv`) syntactic query package. -/
theorem dynFig8RedPRNGPriv_queryPkg (tL : Option ℕ) (i : ℕ) (hi : i < qep + 2)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    Fig8SyntacticQueryPkg hw0 (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) qep q
      (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) := by
  have hb := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh
    encPt encT decT lam qep q).2.1
  have hp := dynSinglePairSelf_redPRNGPriv (ℓ := ℓ) C K Dh encPt encT decT lam qep q tL i
  have hre := reSamp_liftFig8_phase_queries_wGame (W := PrngG Pt) (I := prngTargetIface ℓ Pt)
    (K := K) (decT := decT) hw0
    (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i)
  have hdyn := dynSinglePair_queries_eq hp
  have hAll : ∀ qRun : ℕ,
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redPRNGPriv tL i).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤
        2 + 2 * qRun := by
    intro qRun
    rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily
    split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]
      exact compilePrngAtomic_totalQueries_all C Dh encPt encT _ lam _ _
        (by rw [CryptoGames.SM.Construction.redPRNGPrivProg_totalQueries]; omega)
    · rw [v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      split_ifs
      · exact compilePrngAtomic_totalQueries_all C Dh encPt encT _ lam _ _
          (by rw [CryptoGames.SM.Construction.redPRNGPrivProg_totalQueries]; omega)
      · simp [dummyFig8SmRed, CostedReduction.totalQueries, Comp.queries]
  have hfZero :
      finishQueries0 ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh
        encPt encT decT lam qep q).fig8.redPRNGPriv tL i) = 0 := by
    rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily
    split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]
      exact compilePrngAtomic_finish_queries_zero C Dh encPt encT _ lam _ _ rfl
    · rw [v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      split_ifs
      · exact compilePrngAtomic_finish_queries_zero C Dh encPt encT _ lam _ _ rfl
      · rfl
  obtain ⟨hi0, hh0, hf0, htot⟩ := phaseQueries_of_le_two_add_two_mul hAll hfZero q
  have hi_eq := hre.1.trans hdyn.1
  have hh_eq := hre.2.1.trans hdyn.2.1
  have hf_eq := hre.2.2.trans hdyn.2.2
  refine ⟨dynSinglePair_qPrim_le hw0 hp (hb.2.2.2.2.2.2.2.1 i hi tL htL).1,
    hi_eq.trans_le hi0, hh_eq.trans_le hh0, hf_eq.trans hf0, ?_⟩
  intro f
  dsimp only [CostedReduction.totalQueries]
  rw [hi_eq, hh_eq, hf_eq]; exact htot

/-- 9/10 (`#48 redFSPriv`) syntactic query package. -/
theorem dynFig8RedFSPriv_queryPkg (i : ℕ) (hi : i < qep + 2) :
    Fig8SyntacticQueryPkg hw0 (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) qep q
      (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) := by
  have hb := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh
    encPt encT decT lam qep q).2.1
  have hp := dynSinglePairSelf_redFSPriv (ℓ := ℓ) C K Dh encPt encT decT lam qep q i
  have hre := reSamp_liftFig8_phase_queries_wGame (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt)
    (K := K) (decT := decT) hw0
    (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i)
  have hdyn := dynSinglePair_queries_eq hp
  have hAll : ∀ qRun : ℕ,
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redFSPriv i).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ 2 * qRun := by
    intro qRun
    rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily
    split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]
      exact compileFsAtomic_totalQueries_all C Dh encPt encT _ lam _ _
        (redFSPrivUniProg_totalQueries_all _ _ _ _ _ _ _)
    · rw [v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      split_ifs
      · exact compileFsAtomic_totalQueries_all C Dh encPt encT _ lam _ _
          (redFSPrivUniProg_totalQueries_all _ _ _ _ _ _ _)
      · simp [dummyFig8SmRed, CostedReduction.totalQueries, Comp.queries]
  obtain ⟨hi0, hh0, hf0, htot⟩ := phaseQueries_of_le_two_mul hAll q
  have hi_eq := hre.1.trans hdyn.1
  have hh_eq := hre.2.1.trans hdyn.2.1
  have hf_eq := hre.2.2.trans hdyn.2.2
  refine ⟨dynSinglePair_qPrim_le hw0 hp (hb.2.2.2.2.2.2.2.2.1 i hi).1,
    hi_eq.trans_le hi0, hh_eq.trans_le hh0, hf_eq.trans hf0, ?_⟩
  intro f
  dsimp only [CostedReduction.totalQueries]
  rw [hi_eq, hh_eq, hf_eq]; exact htot

/-- 10/10 (`#49 redFSPrivCoin`) syntactic query package. -/
theorem dynFig8RedFSPrivCoin_queryPkg (i : ℕ) (hi : i < qep + 2) :
    Fig8SyntacticQueryPkg hw0 (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) qep q
      (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) := by
  have hb := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh
    encPt encT decT lam qep q).2.1
  have hp := dynSinglePairSelf_redFSPrivCoin (ℓ := ℓ) C K Dh encPt encT decT lam qep q i
  have hre := reSamp_liftFig8_phase_queries_wGame (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt)
    (K := K) (decT := decT) hw0
    (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i)
  have hdyn := dynSinglePair_queries_eq hp
  have hAll : ∀ qRun : ℕ,
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redFSPrivCoin i).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤
        2 * qRun := by
    intro qRun
    rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily
    split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]
      exact compileFsAtomic_totalQueries_all C Dh encPt encT _ lam _ _
        (redFSPrivUniCoinProg_totalQueries_all _ _ _ _ _ _ _)
    · rw [v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      split_ifs
      · exact compileFsAtomic_totalQueries_all C Dh encPt encT _ lam _ _
          (redFSPrivUniCoinProg_totalQueries_all _ _ _ _ _ _ _)
      · simp [dummyFig8SmRed, CostedReduction.totalQueries, Comp.queries]
  obtain ⟨hi0, hh0, hf0, htot⟩ := phaseQueries_of_le_two_mul hAll q
  have hi_eq := hre.1.trans hdyn.1
  have hh_eq := hre.2.1.trans hdyn.2.1
  have hf_eq := hre.2.2.trans hdyn.2.2
  refine ⟨dynSinglePair_qPrim_le hw0 hp (hb.2.2.2.2.2.2.2.2.2.1 i hi).1,
    hi_eq.trans_le hi0, hh_eq.trans_le hh0, hf_eq.trans hf0, ?_⟩
  intro f
  dsimp only [CostedReduction.totalQueries]
  rw [hi_eq, hh_eq, hf_eq]; exact htot

/-! ### All 10 Semantic `IsQueryBoundP` (`qPred`) Target-Query Bounds on Dynamic `Fig8` Reductions -/

/-- All 10 semantic `qOut` target-query bounds (`IsQueryBoundP (·.isRight = true) qOut`) on
`fig8ToSessOps K decT (dynFig8* ...)` evaluated at `((idA, idB), ())`. -/
structure DynFig8SemanticQOutPkg (ℓ n : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) : Prop where
  challSim : ∀ X, (qbClasses Pt ℓ n q).f8 X →
    ((fig8ToSessOps K decT
      (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)).eval
      (fun _ => X) ((idA, idB), ())).IsQueryBoundP (fun qy => qy.isRight = true) q
  privRedB : ∀ i < qep + 2, ∀ X, (qbClasses Pt ℓ n q).f8 X →
    ((fig8ToSessOps K decT
      (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i)).eval
      (fun _ => X) ((idA, idB), ())).IsQueryBoundP (fun qy => qy.isRight = true) q
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2), ∀ X, (qbClasses Pt ℓ n q).f8 X →
    ((fig8ToSessOps K decT
      (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL)).eval
      (fun _ => X) ((idA, idB), ())).IsQueryBoundP (fun qy => qy.isRight = true)
      (min (2 * q) (q + 2))
  redPRNGAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 3), ∀ X, (qbClasses Pt ℓ n q).f8 X →
      ((fig8ToSessOps K decT
        (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t)).eval
        (fun _ => X) ((idA, idB), ())).IsQueryBoundP (fun qy => qy.isRight = true)
        (min (2 + 2 * q) (q + 3))
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2),
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 3), ∀ j < q + 1, ∀ stage la,
      ∀ X, (qbClasses Pt ℓ n q).f8 X →
        ((fig8ToSessOps K decT
          (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)).eval
          (fun _ => X) ((idA, idB), ())).IsQueryBoundP (fun qy => qy.isRight = true)
          (min (2 * q) (q + 2))
  redCKAPriv : ∀ i < qep + 2, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    ∀ X, (qbClasses Pt ℓ n q).f8 X →
      ((fig8ToSessOps K decT
        (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i)).eval
        (fun _ => X) ((idA, idB), ())).IsQueryBoundP (fun qy => qy.isRight = true)
        (min (2 * q) (q + 2))
  redCKAPrivU : ∀ i < qep + 2, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    ∀ X, (qbClasses Pt ℓ n q).f8 X →
      ((fig8ToSessOps K decT
        (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i)).eval
        (fun _ => X) ((idA, idB), ())).IsQueryBoundP (fun qy => qy.isRight = true)
        (min (2 * q) (q + 2))
  redPRNGPriv : ∀ i < qep + 2, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
    ∀ X, (qbClasses Pt ℓ n q).f8 X →
      ((fig8ToSessOps K decT
        (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i)).eval
        (fun _ => X) ((idA, idB), ())).IsQueryBoundP (fun qy => qy.isRight = true)
        (min (2 + 2 * q) (min (q + 3) (2 * (qep + 1) + 2)))
  redFSPriv : ∀ i < qep + 2, ∀ X, (qbClasses Pt ℓ n q).f8 X →
    ((fig8ToSessOps K decT
      (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i)).eval
      (fun _ => X) ((idA, idB), ())).IsQueryBoundP (fun qy => qy.isRight = true)
      (min (2 * q) (q + 2))
  redFSPrivCoin : ∀ i < qep + 2, ∀ X, (qbClasses Pt ℓ n q).f8 X →
    ((fig8ToSessOps K decT
      (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i)).eval
      (fun _ => X) ((idA, idB), ())).IsQueryBoundP (fun qy => qy.isRight = true)
      (min (2 * q) (q + 2))

omit [BitCodec Pt] in
/-- **Unconditional semantic `qOut` package across all 10 dynamic `Fig8` reductions.** -/
theorem dynFig8_semanticQOut_clamped (n : ℕ) (idA idB : IdentityKey) :
    DynFig8SemanticQOutPkg ℓ n C K idA idB Dh encPt encT decT lam qep q := by
  have hQ := fig8QOutBounds_clamped (Pt := Pt) ℓ n C K idA idB Dh encPt encT decT lam qep q
  refine
    { challSim := fun X hX => by
        rw [fig8ToSessOps_eval, dynFig8ChallSim_eval ℓ C K idA idB Dh encPt encT decT lam qep q,
          ← fig8ToSessOps_eval]
        exact hQ.challSim X hX
      privRedB := fun i hi X hX => by
        rw [fig8ToSessOps_eval, dynFig8PrivRedB_eval ℓ C K idA idB Dh encPt encT decT lam qep q i,
          ← fig8ToSessOps_eval]
        exact hQ.privRedB i hi X hX
      redCKAAuth := fun tL htL X hX => by
        rw [fig8ToSessOps_eval,
          dynFig8RedCKAAuth_eval ℓ C K idA idB Dh encPt encT decT lam qep q tL,
          ← fig8ToSessOps_eval]
        exact hQ.redCKAAuth tL htL X hX
      redPRNGAuth := fun tL htL t ht X hX => by
        rw [fig8ToSessOps_eval,
          dynFig8RedPRNGAuth_eval ℓ C K idA idB Dh encPt encT decT lam qep q tL t,
          ← fig8ToSessOps_eval]
        exact hQ.redPRNGAuth tL htL t ht X hX
      redFSAuth := fun tL htL t ht j hj stage la X hX => by
        rw [fig8ToSessOps_eval,
          dynFig8RedFSAuth_eval ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL t,
          ← fig8ToSessOps_eval]
        exact hQ.redFSAuth tL htL t ht j hj stage la X hX
      redCKAPriv := fun i hi tL htL X hX => by
        rw [fig8ToSessOps_eval,
          dynFig8RedCKAPriv_eval ℓ C K idA idB Dh encPt encT decT lam qep q tL i,
          ← fig8ToSessOps_eval]
        exact hQ.redCKAPriv i hi tL htL X hX
      redCKAPrivU := fun i hi tL htL X hX => by
        rw [fig8ToSessOps_eval,
          dynFig8RedCKAPrivU_eval ℓ C K idA idB Dh encPt encT decT lam qep q tL i,
          ← fig8ToSessOps_eval]
        exact hQ.redCKAPrivU i hi tL htL X hX
      redPRNGPriv := fun i hi tL htL X hX => by
        rw [fig8ToSessOps_eval,
          dynFig8RedPRNGPriv_eval ℓ C K idA idB Dh encPt encT decT lam qep q tL i,
          ← fig8ToSessOps_eval]
        exact hQ.redPRNGPriv i hi tL htL X hX
      redFSPriv := fun i hi X hX => by
        rw [fig8ToSessOps_eval,
          dynFig8RedFSPriv_eval ℓ C K idA idB Dh encPt encT decT lam qep q i,
          ← fig8ToSessOps_eval]
        exact hQ.redFSPriv i hi X hX
      redFSPrivCoin := fun i hi X hX => by
        rw [fig8ToSessOps_eval,
          dynFig8RedFSPrivCoin_eval ℓ C K idA idB Dh encPt encT decT lam qep q i,
          ← fig8ToSessOps_eval]
        exact hQ.redFSPrivCoin i hi X hX }

end SyntacticAndSemanticQueries

end Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore
