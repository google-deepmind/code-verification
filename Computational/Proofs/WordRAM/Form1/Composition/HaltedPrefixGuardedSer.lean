/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (compFullEMFInst / prefixLiftQueryCodecSpecInst in signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
-- proof-setup: allow-public-import (haltedPurePrefixRed2Guarded in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
-- proof-setup: allow-public-import (PrefixCanonicalInv / GuardedPrefixReachOK in signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSerBase
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.InlineOps
public import Computational.Proofs.WordRAM.Compile.Interface -- proof-setup: allow-public-import gsupp, wireEval in guarded_handlePost_ser_time_le
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer -- proof-setup: allow-public-import bhRespPairSer in guarded_handlePost_ser_time_le
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer -- proof-setup: allow-public-import prefixLiftAnsPred in guarded_handlePost_ser_time_le
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst -- proof-setup: allow-public-import e2eTargetGameCodecSat in guarded_handlePost_ser_time_le
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK -- proof-setup: allow-public-import prefixQTot in guarded_handlePost_ser_time_le
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat -- proof-setup: allow-public-import PrefixReach2Inv in guarded_handlePost_ser_time_le
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPostClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD -- proof-setup: allow-public-import PrefixExecSigmaTy, bhQueryTightTD in public signatures
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1 -- proof-setup: allow-public-import hwPos in guarded_handlePost_ser_time_le
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2 -- proof-setup: allow-public-import prefixLiftIface in guarded_handlePost_ser_time_le
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.Composition.WireBij
import Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport
/-!
# Guarded 2-Stage `#67` Serializer Time Bounds (`HaltedPrefixGuardedSer`)

**Not trusted.** Split from `HaltedPrefixGuardedClose` for fast compilation: defines the guarded
serializer budgets (`guardedTDS`, `guardedTSP`, `guardedTSR`, `guardedTSO`) and proves
`guarded_handlePost_ser_time_le`.
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleSpec OracleComp
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted
  redsHalted_familyBounded redsHalted_prefixRed_totalCost_le_min)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT atomicSmRT)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (defaultPrefixCtxHaltedE
  defaultPrefixCtxHaltedE_cost drvSetBitHaltedE drvSetBitHaltedE_cost drvTy emptyDrvStateHaltedE
  emptyDrvStateHaltedE_cost extSmStepHaltedC localStartHaltedClampedC sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (liftSessionComp)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixKiStepHaltedC)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (bhKindCounts_zero onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (forwardExtSmC)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx renComp renExpr)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl RestQ SampQTbl
  TEmbed WireBij guardQ inlRed2 liftC liftE liftRed2 qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE modelPE modelPP)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode bits_pos exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR2 size_reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryTD bhRespPairSer
  bhRespPairSer_tS_le compNatRC2SaveQ)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (prefixLiftAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL compNodes_le_size
  e2eRawTbl_post_size_le35 exprCostAtL five12_le_sessionIOBound redsHalted_prefixRed_size_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst
  redsHalted_prefixRed_unlifted_costs_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO stOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (bhAnsBudgetTight_le_sessionIOBound
  compNatFB compNatHB compNatTDC compNatTDF compNatTDI compNatTDR compNatTSC compNatTSF compNatTSI
  encode_bhG_range_le_of_shortAnsAt two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (bhAns_of_prefixHandleAnsPost
  prefixHandleAnsPost_guard_dflt prefixQTot two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (Bundle32OkProp
  guardPurePrefixRed2 guardPurePrefixRed2_size_le haltedPurePrefixRed2Guarded
  haltedPurePrefixRed2Guarded_totalCost_le qEncBundle32OkPureE qEncBundle32OkPureE_eval
  qEncBundle32OkPureE_roQuery_costAtL_le qEncBundle32OkPureE_roQuery_exprExtra_eq_zero)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat (PrefixReach2Inv)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase (PrefixKiRespLenInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem (PrefixCanonicalInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPostClosed (prefixKiPostArm_kiRespLen
  prefixStartPostArm_kiRespLen)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (CSuppNF PSuppNF
  gsupp_liftPureRed2_phases lowerPrefixOpC lowerPrefixOpC_bind lowerPrefixOpC_caseSum_of_qFree
  lowerPrefixOpC_ite_of_qFree lowerPrefixOpC_ret_of_qFree prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixHandleAnsPost
  PrefixReach2 PrefixReach2Sem PrefixStateSem prefixReach2_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy
  bhQueryTightTD bhRespPairSer_time_tight48_sm prefixSat_roQuery_compCostAtL_le
  prefix_XS1_XS2_roQuery_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (MPrimGuardOn
  extSmStepHaltedC_psupp_gen haltedStepLocalSm_prefixSmSem liftPfxExpr
  mprimGuardOn_prefixLiftAnsPred two_prefixQTot_add_two_le_144)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (PostLe60 atomicE2EOps_one_le_cost hwPos
  liftC_cost_le60 modelRawTbl_postLe60)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR
  liftPureRed2 prefixLiftIface prefixSampCode)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compUnInl_cost
  pureifyRed2_size)
open Computational.Proofs.WordRAM.Form1.Composition.WireBij (e2eSessionAnsFwd e2eSessionToQ)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl_cons)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetByKindN
  bhKindCounts
  bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.Costed (e2eOps e2eSig smQT)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec OracleRangeCodec RAMWidthOK RAMWordWindow ShortAnsAt)
open MainSecurity.RAMBound (RAMKindBudget2 RAMTwoStageTotalTime)
open ReductionDsl (Comp E2ESessionTag Env Expr GameCodec GhostStT Iface Ops Sig
  TwoStageCostedReduction Ty Var atomicE2EOps atomicPureOps atomicSig e2eSessionTargetIface keyIndQT
  keyIndQenc prefixCtxT recvResultDec sidT smRT)
open SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery Primitives QueryBudget Setup)
open SignalPqxdh.Security.Abstract (SpqrOutBounded)

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSer

open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSerBase (ExtSmRespCap
  guarded_handlePost_ans_or_extSmCap_arms guardedTDS guardedTSO guardedTSP guardedTSR
  haltedPurePrefixRed2Sat_handlePost_gsupp
  respPair_time_le_guardedTSO_of_shortAnsAt
  sm_rdec_encode_len_le_of_extSmRespCap)

export HaltedPrefixGuardedSerBase (guardedTDS guardedTSP guardedTSR guardedTSO)

section GuardedSerBounds

private theorem guarded_handlePost_ser_time_le_of_disj {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] (S : Setup) (ℓ : ℕ) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    {m : ℕ} {t : (BhG S ℓ).Domain} {r1 : (e2eTargetGameCodecSat S ℓ Pt w).R.denote}
    (hDisj : PrefixHandleAnsPost ℓ (Pt := Pt)
        (prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - m)) r1 ∨
      ∃ i sq y1, t = .inr ⟨i, sq⟩ ∧ r1 = .inr y1 ∧
        ExtSmRespCap ℓ (sessionIOBound ℓ qep n) y1) :
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r1) + 5) ≤
      guardedTSO (sessionIOBound ℓ qep n) := by
  have huW : 2 * prefixQTot b qStart qs + 4 < 2 ^ (w - 32) :=
    two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK hWin hW
  rcases hDisj with hPost | ⟨i, sq, y1, rfl, rfl, hCap⟩
  · exact respPair_time_le_guardedTSO_of_shortAnsAt t r1
      (bhAns_of_prefixHandleAnsPost S ℓ w _ hWin (by omega) t r1 hPost).1
  · have hLen := sm_rdec_encode_len_le_of_extSmRespCap (S := S) (w := w) i sq y1 hCap
    have ht48 := bhRespPairSer_time_tight48_sm S ℓ w Pt (π := []) (by decide) i sq (.inr y1)
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    have hrdec : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).rdec =
        (e2eTargetGameCodecSat S ℓ Pt w).rdec := rfl
    rw [hq, hrdec] at ht48
    have hmul := Nat.mul_le_mul_left 48 hLen
    generalize (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩) = qt at ht48 ⊢
    dsimp only [guardedTSO]
    omega

private theorem one_le_sessionIOBound (ℓ qep n : ℕ) : 1 ≤ sessionIOBound ℓ qep n :=
  Nat.le_trans (by decide : 1 ≤ 512) (five12_le_sessionIOBound ℓ qep n)

/-- **Full Stage-2 `Rp'.handlePost` serializer time bound (`≤ guardedTSO nIO`) under `qcs.A`**:
covers all 5 branches (guard-false, `.ki`, `.ctl`, promoted external `.sm`, and local `.sm`). -/
theorem guarded_handlePost_ser_time_le {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    {m : ℕ} (hm : m < prefixQTot b qStart qs)
    {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain}
    (hs : PrefixReach2Inv S ℓ (sessionIOBound ℓ qep n) b qStart (prefixQTot b qStart qs)
      (PrefixCanonicalInv S ℓ b qStart) (m + 1) s)
    (ht : (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n)
    (rs : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)).denote) :
    rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      (prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n))
      (wireEval (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).handlePost
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, rs.1) + 5) ≤
      guardedTSO (sessionIOBound ℓ qep n) :=
  Function.comp
    (guarded_handlePost_ser_time_le_of_disj S ℓ qep w n hWin b qStart qs hW)
    (guarded_handlePost_ans_or_extSmCap_arms S ℓ MP qep w n hWin b qStart qs k
      (one_le_sessionIOBound ℓ qep n)
      (two_prefixQTot_add_two_le_144 S ℓ qep w n b qStart qs hWin hW)
      (cPost := (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).handlePost)
      (cPost0 := (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).handlePost)
      rfl
      (haltedPurePrefixRed2Sat_handlePost_gsupp S ℓ MP qep w n hWin b qStart qs k)
      hm hs ht rs)

end GuardedSerBounds

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSer
