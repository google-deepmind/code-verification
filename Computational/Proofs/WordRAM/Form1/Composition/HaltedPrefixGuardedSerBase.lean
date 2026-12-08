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
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import prefixSubprogramsHalted, redsHalted in public signatures
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim -- proof-setup: allow-public-import haltedStepLocalSmGenC in guarded_post_loc_arm
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch -- proof-setup: allow-public-import atomicSmQT, atomicSmRT in guarded_handlePost_ans_or_extSmCap_for
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs -- proof-setup: allow-public-import drvTy, sessHTy in guarded_handlePost_ans_or_extSmCap_for
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux -- proof-setup: allow-public-import liftSessionComp in psupp_forwardExtSm_capS
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
public import Computational.Proofs.E2E.Dsl.PrefixRedHalted -- proof-setup: allow-public-import prefixKiStepHaltedC in guarded_post_ki_arm
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind -- proof-setup: allow-public-import onlineClampedBudget in guarded_post_ki_arm
public import Computational.Proofs.E2E.Dsl.StartAndExtSm -- proof-setup: allow-public-import forwardExtSmC in psupp_forwardExtSm_capS
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
public import Computational.Proofs.ReductionDsl.OpQuery -- proof-setup: allow-public-import liftC in liftC_withCodec2Sat_reSampR2_handlePost_local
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
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import reSampR2 in liftC_withCodec2Sat_reSampR2_handlePost_local
import Computational.Proofs.WordRAM.Compile.Simulation
public import Computational.Proofs.WordRAM.Compile.Spec -- proof-setup: allow-public-import compFitsW in signatures
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslWordCodecProofs
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import bhAnsBudgetTight in respPair_time_le_guardedTSO_of_shortAnsAt
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer -- proof-setup: allow-public-import bhRespPairSer in guarded_handlePost_ser_time_le
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer -- proof-setup: allow-public-import prefixLiftAnsPred in guarded_handlePost_ser_time_le
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst -- proof-setup: allow-public-import e2eTargetGameCodecSat, haltedPurePrefixRed2Sat in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef -- proof-setup: allow-public-import KindGsInv in guarded_handlePost_ans_or_extSmCap_for
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk -- proof-setup: allow-public-import stOps in guarded_post_loc_arm
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK -- proof-setup: allow-public-import prefixQTot in guarded_handlePost_ser_time_le
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat -- proof-setup: allow-public-import PrefixReach2Inv in guarded_handlePost_ser_time_le
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPostClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem -- proof-setup: allow-public-import PSuppNF, lowerPrefixOpC, prefixOpIface in psupp_forwardExtSm_capS
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit -- proof-setup: allow-public-import PrefixHandleAnsPost in respPair_time_le_guardedTSO_of_shortAnsAt
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD -- proof-setup: allow-public-import PrefixExecSigmaTy, bhQueryTightTD in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem -- proof-setup: allow-public-import liftPfxExpr in psupp_forwardExtSm_capS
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
public import Computational.Proofs.WordRAM.Session.FsSim2Base -- proof-setup: allow-public-import AnsPred.inl in liftC_withCodec2Sat_reSampR2_handlePost_local
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport
/-!
# Guarded 2-Stage `#67` Serializer Helper Lemmas (`HaltedPrefixGuardedSerBase`)

**Not trusted.** Base helper lemmas for `HaltedPrefixGuardedSer`: guarded serializer budgets
(`guardedTDS`, `guardedTSP`, `guardedTSR`, `guardedTSO`), `ExtSmRespCap`, and
`psupp_forwardExtSm_capS`.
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

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSerBase



@[expose] def guardedTDS (w nIO : ℕ) : ℕ := bhQueryTightTD w nIO
@[expose] def guardedTSP (nIO : ℕ) : ℕ := 48 * nIO + 9000000
@[expose] def guardedTSR : ℕ := 9000000
@[expose] def guardedTSO (nIO : ℕ) : ℕ := 48 * nIO + 9000000


section GuardedSerBounds

private theorem respPair_time_le_of_shortAnsAt_inl {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (t : (BhG S ℓ).Domain) (ht : ∃ x, t = .inl x)
    (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hSh : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)) :
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤ 9000000 := by
  obtain ⟨kq | cq, rfl⟩ := ht
  · have hEnc := encode_bhG_range_le_of_shortAnsAt (.inl (.inl kq)) _ hSh
    have h17 : bhAnsBudgetTight S ℓ (.inl (.inl kq)) = 2 ^ 17 := rfl
    rw [h17] at hEnc
    have ht1 := bhRespPairSer_tS_le S ℓ w Pt (.inl (.inl kq)) r hEnc
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    rw [hq] at ht1
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht1; omega
  · have hEnc := encode_bhG_range_le_of_shortAnsAt (.inl (.inr cq)) _ hSh
    have h17 : bhAnsBudgetTight S ℓ (.inl (.inr cq)) = 2 ^ 17 := rfl
    rw [h17] at hEnc
    have ht1 := bhRespPairSer_tS_le S ℓ w Pt (.inl (.inr cq)) r hEnc
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    rw [hq] at ht1
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht1; omega

theorem respPair_time_le_guardedTSO_of_shortAnsAt {S : Setup} {ℓ qep w n : ℕ} {Pt : Type}
    [BitCodec Pt] (t : (BhG S ℓ).Domain) (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hSh : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)) :
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤
      guardedTSO (sessionIOBound ℓ qep n) := by
  rcases t with x | ⟨i, sq⟩
  · have h := respPair_time_le_of_shortAnsAt_inl (.inl x) ⟨x, rfl⟩ r hSh
    dsimp only [guardedTSO]; omega
  · have hEnc := (encode_bhG_range_le_of_shortAnsAt (.inr ⟨i, sq⟩) _ hSh).trans
      (bhAnsBudgetTight_le_sessionIOBound S ℓ qep n (.inr ⟨i, sq⟩))
    have ht := bhRespPairSer_time_tight48_sm S ℓ w Pt (π := []) (by decide) i sq r
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    have hrdec : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).rdec =
        (e2eTargetGameCodecSat S ℓ Pt w).rdec := rfl
    rw [hq, hrdec] at ht
    have hmul := Nat.mul_le_mul_left 48 hEnc
    generalize (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩) = qt at ht ⊢
    dsimp only [guardedTSO]
    omega

/-- Componentwise encoded bit-length bound `≤ capS` on `atomicSmRT` answers from `forwardExtSmC`
under `prefixLiftAnsPred ... capS`. -/
@[expose] def ExtSmRespCap (ℓ capS : ℕ) {Pt : Type} [BitCodec Pt]
    (r : (atomicSmRT ℓ Pt).denote) : Prop :=
  (BitCodec.encode r.1).length ≤ capS ∧
    (BitCodec.encode (r.2.1.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))).length ≤ capS ∧
    (BitCodec.encode r.2.2).length ≤ capS

theorem extSmRespCap_none (ℓ : ℕ) {capS : ℕ} (h1 : 1 ≤ capS) {Pt : Type} [BitCodec Pt] :
    ExtSmRespCap ℓ capS (Pt := Pt) (none, (none, none)) := by
  refine ⟨?_, ?_, ?_⟩ <;> (change ([false] : List Bool).length ≤ capS; simp; exact h1)

private theorem addOracleSigma_encode_eq' {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitCodec W₂.Domain]
    [BitCodec (Σ q : W₁.Domain, W₁.Range q)] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    [OracleRangeCodec W₁] [OracleRangeCodec W₂]
    (h₁ : ∀ q (r : W₁.Range q),
      BitCodec.encode (⟨q, r⟩ : Σ q' : W₁.Domain, W₁.Range q') =
        BitCodec.encode q ++ @BitCodec.encode (W₁.Range q) (OracleRangeCodec.codec q) r)
    (h₂ : ∀ q (r : W₂.Range q),
      BitCodec.encode (⟨q, r⟩ : Σ q' : W₂.Domain, W₂.Range q') =
        BitCodec.encode q ++ @BitCodec.encode (W₂.Range q) (OracleRangeCodec.codec q) r) :
    ∀ q (r : (W₁ + W₂).Range q),
      BitCodec.encode (⟨q, r⟩ : Σ q' : (W₁ + W₂).Domain, (W₁ + W₂).Range q') =
        BitCodec.encode q ++
          @BitCodec.encode ((W₁ + W₂).Range q) (OracleRangeCodec.codec q) r
  | .inl q, r => by
      change false :: BitCodec.encode (⟨q, r⟩ : Σ q' : W₁.Domain, W₁.Range q') =
        (false :: BitCodec.encode q) ++ @BitCodec.encode (W₁.Range q) (OracleRangeCodec.codec q) r
      rw [h₁ q r, List.cons_append]
  | .inr q, r => by
      change true :: BitCodec.encode (⟨q, r⟩ : Σ q' : W₂.Domain, W₂.Range q') =
        (true :: BitCodec.encode q) ++ @BitCodec.encode (W₂.Range q) (OracleRangeCodec.codec q) r
      rw [h₂ q r, List.cons_append]

private theorem singleOracleSigma_encode_eq' {Q R : Type} [BitCodec Q] [BitCodec R] [Inhabited R]
    (q : (Q →ₒ R).Domain) (r : (Q →ₒ R).Range q) :
    BitCodec.encode (⟨q, r⟩ : Σ q' : (Q →ₒ R).Domain, (Q →ₒ R).Range q') =
      BitCodec.encode q ++
        @BitCodec.encode ((Q →ₒ R).Range q) (OracleRangeCodec.codec q) r := rfl

private theorem sessG_sigma_encode_eq' (ℓ : ℕ) :
    ∀ (sq : (SessG ℓ).Domain) (r : (SessG ℓ).Range sq),
      BitCodec.encode (⟨sq, r⟩ : Σ q' : (SessG ℓ).Domain, (SessG ℓ).Range q') =
        BitCodec.encode sq ++
          @BitCodec.encode ((SessG ℓ).Range sq) (OracleRangeCodec.codec sq) r :=
  addOracleSigma_encode_eq'
    (addOracleSigma_encode_eq'
      (addOracleSigma_encode_eq'
        (addOracleSigma_encode_eq' singleOracleSigma_encode_eq' singleOracleSigma_encode_eq')
        singleOracleSigma_encode_eq')
      singleOracleSigma_encode_eq')
    singleOracleSigma_encode_eq'

private theorem encode_sessG_range_le_of_shortAnsAt {ℓ capS : ℕ}
    (sq : (SessG ℓ).Domain) (a : (SessG ℓ).Range sq)
    (h : ShortAnsAt (SessG ℓ) (fun _ => capS) sq a) :
    (@BitCodec.encode ((SessG ℓ).Range sq) (OracleRangeCodec.codec sq) a).length ≤ capS := by
  have h' : (BitCodec.encode (⟨sq, a⟩ : Σ q', (SessG ℓ).Range q')).length ≤
      (BitCodec.encode sq).length + capS := h
  rw [sessG_sigma_encode_eq' ℓ sq a, List.length_append] at h'
  omega

private theorem shortAnsAt_sessG_of_sum_inr {ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    (sq : (SessG ℓ).Domain) (a : (SessG ℓ).Range sq)
    (h : ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => capS) (.inr sq) a) :
    ShortAnsAt (SessG ℓ) (fun _ => capS) sq a := by
  have h' : (true :: BitCodec.encode (⟨sq, a⟩ : Σ q', (SessG ℓ).Range q')).length ≤
      (true :: BitCodec.encode sq).length + capS := h
  change (BitCodec.encode (⟨sq, a⟩ : Σ q', (SessG ℓ).Range q')).length ≤
    (BitCodec.encode sq).length + capS
  simp only [List.length_cons] at h'
  omega

private theorem liftC_query_of_qFree_local {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} (g : I.Tag) (e : Expr O Γ (I.dom g)) (hq : qFree tbl e = true) :
    liftC I Emb tbl stbl (.query g e) =
      .query (I := withOpQ I Emb tbl stbl) (Sum.inr (Sum.inr g)) e := by
  dsimp only [liftC]; rw [hq]; rfl

private theorem lowerPrefixOpC_query_of_qFree_local (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} (g : E2ESessionTag)
    (e : Expr (KO ℓ MP) Γ ((e2eSessionTargetIface ℓ Pt).dom g))
    (hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true) :
    lowerPrefixOpC ℓ Pt MP w hw0 (.query g e) =
      .query (I := prefixOpIface ℓ Pt MP w hw0) (.inr (.inr g)) e :=
  liftC_query_of_qFree_local (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0)) g e hq

private theorem qFree_renExpr_local {S₀ : Sig} {O₀ : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O₀ T') {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (ξ : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O₀ Γ₁ t) :
    qFree tbl (renExpr ξ e) = qFree tbl e := by
  induction e generalizing Γ₂ <;> simp [renExpr, qFree, *]

private theorem liftSessionComp_forwardExtSmC_eq_local {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ₀ : List (Ty (e2eSig ℓ))}
    (sq0 : Expr (e2eOps ℓ P C K decT encT) Γ₀ smQT) :
    liftSessionComp (Pt := Pt) (forwardExtSmC sq0) =
      .caseSum (liftPfxExpr (Pt := Pt) sq0)
        (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .tr (.var .zero))
          (.ret (.pair (.var .zero) (.pair .none .none))))
        (.caseSum (.var .zero)
          (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .ch (.var .zero))
            (.ret (.pair (.var .zero) (.pair .none .none))))
          (.caseSum (.var .zero)
            (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .dl (.var .zero))
              (.ret (.pair .none (.pair (.var .zero) .none))))
            (.caseSum (.var .zero)
              (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .ij (.var .zero))
                (.ret (.pair .none (.pair (.var .zero) .none))))
              (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .cr (.var .zero))
                (.ret (.pair .none (.pair .none (.var .zero)))))))) := rfl

theorem psupp_forwardExtSm_capS {ℓ w capM capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} (h1 : 1 ≤ capS)
    {Γ₀ : List (Ty (e2eSig ℓ))}
    {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ξ : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₀) u → Var Γ' u)
    (sq0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀ smQT)
    (hsq0 : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) sq0) = true)
    {P' : Env Γ' → Prop} :
    PSuppNF ℓ Pt MP w hw0 (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) P'
      (renComp ξ (liftSessionComp (Pt := Pt) (forwardExtSmC sq0)))
      (fun _ sr => ExtSmRespCap ℓ capS sr) := by
  have hsq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (renExpr ξ (liftPfxExpr (Pt := Pt) sq0)) =
      true :=
    (qFree_renExpr_local _ ξ _).trans hsq0
  have hNone := extSmRespCap_none ℓ h1 (Pt := Pt)
  rw [liftSessionComp_forwardExtSmC_eq_local]
  dsimp only [renComp, renExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen]
  unfold PSuppNF
  rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ hsq]
  refine CSuppNF.caseSum ?_ ?_
  · rw [lowerPrefixOpC_bind, lowerPrefixOpC_query_of_qFree_local ℓ Pt MP w hw0 .tr _ rfl]
    refine CSuppNF.bind
      (Ra := fun ρ1 y =>
        ShortAnsAt (SessG ℓ) (fun _ => capS) (e2eSessionToQ ℓ Pt .tr (envHd ρ1))
          (e2eSessionAnsFwd ℓ Pt .tr (envHd ρ1) y))
      (CSuppNF.query _ _ fun ρ1 _ y hy => by
        rcases ρ1 with _ | ⟨⟨pB, m0, r0⟩, _⟩
        exact shortAnsAt_sessG_of_sum_inr _ _ hy) ?_
    rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
    refine CSuppNF.ret _ fun ρ2 ⟨_, hS⟩ => ?_
    rcases ρ2 with _ | ⟨y, _ | ⟨⟨pB, m0, r0⟩, _⟩⟩
    dsimp only [envHd_cons, envTl_cons, e2eSessionToQ, e2eSessionAnsFwd] at hS
    have hL := encode_sessG_range_le_of_shortAnsAt _ _ hS
    dsimp only [Expr.eval, Env.get]
    exact ⟨hL, hNone.2⟩
  · rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ rfl]
    refine CSuppNF.caseSum ?_ ?_
    · rw [lowerPrefixOpC_bind, lowerPrefixOpC_query_of_qFree_local ℓ Pt MP w hw0 .ch _ rfl]
      refine CSuppNF.bind
        (Ra := fun ρ1 y =>
          ShortAnsAt (SessG ℓ) (fun _ => capS) (e2eSessionToQ ℓ Pt .ch (envHd ρ1))
            (e2eSessionAnsFwd ℓ Pt .ch (envHd ρ1) y))
        (CSuppNF.query _ _ fun ρ1 _ y hy => by
          rcases ρ1 with _ | ⟨⟨pB, m0, m1, r0⟩, _⟩
          exact shortAnsAt_sessG_of_sum_inr _ _ hy) ?_
      rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
      refine CSuppNF.ret _ fun ρ2 ⟨_, hS⟩ => ?_
      rcases ρ2 with _ | ⟨y, _ | ⟨⟨pB, m0, m1, r0⟩, _⟩⟩
      dsimp only [envHd_cons, envTl_cons, e2eSessionToQ, e2eSessionAnsFwd] at hS
      have hL := encode_sessG_range_le_of_shortAnsAt _ _ hS
      dsimp only [Expr.eval, Env.get]
      exact ⟨hL, hNone.2⟩
    · rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ rfl]
      refine CSuppNF.caseSum ?_ ?_
      · rw [lowerPrefixOpC_bind, lowerPrefixOpC_query_of_qFree_local ℓ Pt MP w hw0 .dl _ rfl]
        refine CSuppNF.bind
          (Ra := fun ρ1 y =>
            ShortAnsAt (SessG ℓ) (fun _ => capS) (e2eSessionToQ ℓ Pt .dl (envHd ρ1))
              (e2eSessionAnsFwd ℓ Pt .dl (envHd ρ1) y))
          (CSuppNF.query _ _ fun ρ1 _ y hy => by
            rcases ρ1 with _ | ⟨⟨pB, c0⟩, _⟩
            exact shortAnsAt_sessG_of_sum_inr _ _ hy.1) ?_
        rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
        refine CSuppNF.ret _ fun ρ2 ⟨_, hS⟩ => ?_
        rcases ρ2 with _ | ⟨y, _ | ⟨⟨pB, c0⟩, _⟩⟩
        dsimp only [envHd_cons, envTl_cons, e2eSessionToQ, e2eSessionAnsFwd] at hS
        have hL := encode_sessG_range_le_of_shortAnsAt _ _ hS
        dsimp only [Expr.eval, Env.get]
        exact ⟨hNone.1, hL, hNone.2.2⟩
      · rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ rfl]
        refine CSuppNF.caseSum ?_ ?_
        · rw [lowerPrefixOpC_bind, lowerPrefixOpC_query_of_qFree_local ℓ Pt MP w hw0 .ij _ rfl]
          refine CSuppNF.bind
            (Ra := fun ρ1 y =>
              ShortAnsAt (SessG ℓ) (fun _ => capS) (e2eSessionToQ ℓ Pt .ij (envHd ρ1))
                (e2eSessionAnsFwd ℓ Pt .ij (envHd ρ1) y))
            (CSuppNF.query _ _ fun ρ1 _ y hy => by
              rcases ρ1 with _ | ⟨⟨pB, c0⟩, _⟩
              exact shortAnsAt_sessG_of_sum_inr _ _ hy.1) ?_
          rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
          refine CSuppNF.ret _ fun ρ2 ⟨_, hS⟩ => ?_
          rcases ρ2 with _ | ⟨y, _ | ⟨⟨pB, c0⟩, _⟩⟩
          dsimp only [envHd_cons, envTl_cons, e2eSessionToQ, e2eSessionAnsFwd] at hS
          have hL := encode_sessG_range_le_of_shortAnsAt _ _ hS
          dsimp only [Expr.eval, Env.get]
          exact ⟨hNone.1, hL, hNone.2.2⟩
        · rw [lowerPrefixOpC_bind, lowerPrefixOpC_query_of_qFree_local ℓ Pt MP w hw0 .cr _ rfl]
          refine CSuppNF.bind
            (Ra := fun ρ1 y =>
              ShortAnsAt (SessG ℓ) (fun _ => capS) (e2eSessionToQ ℓ Pt .cr (envHd ρ1))
                (e2eSessionAnsFwd ℓ Pt .cr (envHd ρ1) y))
            (CSuppNF.query _ _ fun ρ1 _ y hy => by
              rcases ρ1 with _ | ⟨pB, _⟩
              exact shortAnsAt_sessG_of_sum_inr _ _ hy) ?_
          rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
          refine CSuppNF.ret _ fun ρ2 ⟨_, hS⟩ => ?_
          rcases ρ2 with _ | ⟨y, _ | ⟨pB, _⟩⟩
          dsimp only [envHd_cons, envTl_cons, e2eSessionToQ, e2eSessionAnsFwd] at hS
          have hL := encode_sessG_range_le_of_shortAnsAt _ _ hS
          dsimp only [Expr.eval, Env.get]
          exact ⟨hNone.1, hNone.2.1, hL⟩

theorem sm_rdec_encode_len_le_of_extSmRespCap {S : Setup} {ℓ w capS : ℕ} {Pt : Type}
    [BitCodec Pt] (i : ℕ) (sq : (SessG ℓ).Domain) (r : (atomicSmRT ℓ Pt).denote)
    (hr : ExtSmRespCap ℓ capS r) :
    (@BitCodec.encode ((BhG S ℓ).Range (.inr ⟨i, sq⟩))
      (OracleRangeCodec.codec (G := BhG S ℓ) (.inr ⟨i, sq⟩))
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec (.inr ⟨i, sq⟩) (.inr r))).length ≤ capS := by
  obtain ⟨h1, h2, h3⟩ := hr
  rcases sq with (((qTr | qCh) | qDl) | qIj) | qCr
  · exact h1
  · exact h1
  · exact h2
  · exact h2
  · have hid : r.2.2.map id = r.2.2 := by cases r.2.2 <;> rfl
    change (BitCodec.encode (r.2.2.map id)).length ≤ capS
    rwa [hid]

theorem liftC_withCodec2Sat_reSampR2_handlePost_local {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt)
      (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt)
      rIn aIn aOut ch rIn2 out)
    (A0 : AnsPred (prefixOpIface ℓ Pt MP w hw0))
    (ρ : Env [R.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) :
    let I_rs := reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)
    gsupp (withOpQ I_rs (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_rs)) A0
      (wireEval (liftC I_rs (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_rs)
        (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)).handlePost) ρ) =
    gsupp (prefixOpIface ℓ Pt MP w hw0) A0
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R.handlePost) ρ) := rfl

theorem guarded_handlePost_ans_or_extSmCap_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qTot : ℕ) (hu144 : 2 * qTot + 2 ≤ 2 ^ 144)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))) (kNat : ℕ)
    {gE : Expr (atomicPureOps ℓ Pt)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] .bool}
    {cPost cPost0 : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    {cKi : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [keyIndQT (ℓ := ℓ) (Pt := Pt) S,
        .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt))}
    {cStep : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [sidT (ℓ := ℓ) (Pt := Pt) S,
        .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt))}
    {cExtStep : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [.prod .nat (atomicSmQT ℓ Pt),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (drvTy S ℓ Pt))}
    {cLocStep : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [.prod .nat (atomicSmQT ℓ Pt),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (PrefixExecSigmaTy S ℓ Pt))}
    (hguard : cPost = .ite gE cPost0 (.ret (.pair (.inl (.inl (.inl .unit))) (.var .zero))))
    (hgE : ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain),
      gE.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) =
        decide (Bundle32OkProp t))
    (hgs : ∀ ρ : Env [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q],
      gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A (wireEval cPost0 ρ) =
        gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
            (.caseSum .v1
              (.caseSum .v0 cKi (.bind cStep (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
              (.ite (.eqN (.fst .v0) (.nat kNat))
                (.bind cExtStep (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
                (.bind cLocStep (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))))) ρ))
    (hKi : ∀ m, m < qTot → ∀ kq : KeyIndQuery S,
      PSuppNF ℓ Pt MP w (hwPos hWin) A
        (fun ρ =>
          (Expr.v0 : Expr (KO ℓ MP) _ _).eval ρ = keyIndQenc kq ∧
          Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)) ∧
          (BitCodec.encode (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO ∧
          PrefixReach2 S ℓ nIO b qStart qTot (m + 1) ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ) ∧
          KindGsInv S ℓ ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ) ∧
          PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt)
            ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ).1.2.2.2.2.2.1)
        cKi
        (fun _ rs =>
          PrefixReach2Sem S ℓ b qStart qTot m rs.2 ∧
          KindGsInv S ℓ rs.2 ∧
          PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) rs.2.1.2.2.2.2.2.1 ∧
          PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) rs.1))
    (hSt : ∀ m, m < qTot →
      PSuppNF ℓ Pt MP w (hwPos hWin) A
        (fun ρ =>
          PrefixReach2 S ℓ nIO b qStart qTot (m + 1) ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ) ∧
          KindGsInv S ℓ ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ) ∧
          PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt)
            ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ).1.2.2.2.2.2.1)
        cStep
        (fun _ y =>
          PrefixReach2Sem S ℓ b qStart qTot m y.2 ∧
          KindGsInv S ℓ y.2 ∧
          PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) y.2.1.2.2.2.2.2.1 ∧
          PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) (.inl (.inr y.1))))
    (hExtCap : PSuppNF ℓ Pt MP w (hwPos hWin) A (fun _ => True) cExtStep
      (fun _ y => ExtSmRespCap ℓ nIO y.1))
    (hLoc : ∀ u, u + 1 ≤ 2 ^ 144 →
      ∀ {P : Env [.prod .nat (atomicSmQT ℓ Pt),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q] → Prop},
      (∀ ρ, P ρ → PrefixStateSem S ℓ b qStart u ((Expr.v1 : Expr (KO ℓ MP) _ _).eval ρ)) →
      (∀ ρ, P ρ → KindGsInv S ℓ ((Expr.v1 : Expr (KO ℓ MP) _ _).eval ρ)) →
      PSuppNF ℓ Pt MP w (hwPos hWin) A P cLocStep
        (fun ρ y =>
          PrefixStateSem S ℓ b qStart (u + 1) y.2 ∧
          KindGsInv S ℓ y.2 ∧
          PrefixHandleAnsPost ℓ (u + 1) (.inr y.1) ∧
          y.2.1.2.2.2.2.2 = ((Expr.v1 : Expr (KO ℓ MP) _ _).eval ρ).1.2.2.2.2.2))
    {m : ℕ} (hm : m < qTot) {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain}
    (hR2 : PrefixReach2 S ℓ nIO b qStart qTot (m + 1) s)
    (hGs : KindGsInv S ℓ s)
    (hRs : PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) s.1.2.2.2.2.2.1)
    (hLen : (BitCodec.encode t).length ≤ nIO)
    (rs : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)).denote)
    (hrs : rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A
      (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))) :
    PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) rs.1 ∨
      ∃ i sq y1, t = .inr ⟨i, sq⟩ ∧ rs.1 = .inr y1 ∧ ExtSmRespCap ℓ nIO y1 := by
  have hw0 := hwPos hWin
  have hSem := ((prefixReach2_iff S ℓ nIO b qStart qTot (m + 1) s).1 hR2).2.2
  subst hguard
  dsimp only [wireEval] at hrs
  cases hg : gE.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hrs
    obtain rfl := mem_gsupp_pure hrs
    exact Or.inl (prefixHandleAnsPost_guard_dflt ℓ _)
  · simp only [hg, ↓reduceIte] at hrs
    have hb : Bundle32OkProp t := of_decide_eq_true ((hgE s t).symm.trans hg)
    rw [hgs, lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 .v1 _ _ rfl,
      lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 .v0 _ _ rfl,
      lowerPrefixOpC_ite_of_qFree ℓ Pt MP w hw0 (.eqN (.fst .v0) (.nat kNat)) _ _ rfl] at hrs
    rcases t with (kq | cq) | ⟨i, sq⟩
    · have hp : rs ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cKi)
            (.cons (keyIndQenc kq)
              (.cons (Sum.inl (keyIndQenc kq))
                (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl kq)))
                  .nil))))) := hrs
      exact Or.inl (hKi m hm kq _ (by exact ⟨rfl, hb, hLen, hR2, hGs, hRs⟩) rs hp).2.2.2
    · obtain ⟨sv, hsv⟩ : ∃ sv, (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inr cq)) =
          Sum.inl (Sum.inr sv) := ⟨_, rfl⟩
      rw [hsv] at hrs
      obtain ⟨y, hy, hv⟩ := mem_gsupp_bind
        (oa := wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cStep)
          (.cons sv (.cons (Sum.inr sv) (.cons s (.cons (Sum.inl (Sum.inr sv)) .nil))))) hrs
      obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hv
      exact Or.inl (hSt m hm _ (by exact ⟨hR2, hGs, hRs⟩) y hy).2.2.2
    · obtain ⟨sm, hsm⟩ : ∃ sm, (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩) =
          Sum.inr sm := by
        rcases sq with (((_ | _) | _) | _) | _ <;> exact ⟨_, rfl⟩
      rw [hsm] at hrs
      let ρs : Env [.prod .nat (atomicSmQT ℓ Pt), PrefixExecSigmaTy S ℓ Pt,
          (e2eTargetGameCodec S ℓ Pt).Q] :=
        .cons sm (.cons s (.cons (.inr sm) .nil))
      have hp : rs ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (Comp.ite (.eqN (.fst .v0) (.nat kNat))
            (lowerPrefixOpC ℓ Pt MP w hw0
              (.bind cExtStep (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2))))))
            (lowerPrefixOpC ℓ Pt MP w hw0
              (.bind cLocStep (.ret (.pair (.inr (.fst .v0)) (.snd .v0)))))) ρs) := hrs
      dsimp only [wireEval] at hp
      split at hp
      · obtain ⟨y, hy, hv⟩ := mem_gsupp_bind
          (oa := wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cExtStep) ρs) hp
        obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hv
        exact Or.inr ⟨i, sq, y.1, rfl, rfl, hExtCap ρs trivial y hy⟩
      · obtain ⟨y, hy, hv⟩ := mem_gsupp_bind
          (oa := wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cLocStep) ρs) hp
        obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hv
        have hLocOut := hLoc (qTot + 1 + (qTot - (m + 1))) (by omega)
          (P := fun ρ => ρ = ρs)
          (fun ρ h => by subst h; exact hSem)
          (fun ρ h => by subst h; exact hGs) ρs rfl y hy
        have huEq : qTot + 1 + (qTot - (m + 1)) + 1 = qTot + 1 + (qTot - m) := by omega
        rw [huEq] at hLocOut
        exact Or.inl hLocOut.2.2.1



theorem guarded_handlePost_ans_or_extSmCap_arms {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hn1 : 1 ≤ sessionIOBound ℓ qep n)
    (hu144 : 2 * prefixQTot b qStart qs + 2 ≤ 2 ^ 144)
    {cPost cPost0 : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    (hguard : cPost = .ite (qEncBundle32OkPureE S ℓ Pt (σ := PrefixExecSigmaTy S ℓ Pt))
      cPost0 (.ret (.pair (.inl (.inl (.inl .unit))) (.var .zero))))
    (hgs :
      let hw0 := hwPos hWin
      let b_on := onlineClampedBudget b
      let nInst := min qStart (min b_on.q_total S.N_send_tot)
      let qInst := Finset.sup (Finset.range qStart) qs
      let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
        qStart
      let Γ0 : List (Ty (atomicSig ℓ Pt)) :=
        [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      let KQ := keyIndQT (ℓ := ℓ) (Pt := Pt) S
      let SID := sidT (ℓ := ℓ) (Pt := Pt) S
      let SMQ : Ty (atomicSig ℓ Pt) := .prod .nat (atomicSmQT ℓ Pt)
      let cKi := prefixKiStepHaltedC subs0 b_on (Γ := KQ :: .sum KQ SID :: Γ0) .v2 .v0
      let cStep := localStartHaltedClampedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) b_on qStart false
        (Γ := SID :: .sum KQ SID :: Γ0) .v2 .v0
      let cExtStep := extSmStepHaltedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) b_on nInst (Γ := SMQ :: Γ0)
        (.nat (min k nInst)) (.fst .v1) (.snd .v0)
      let cLocStep := haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
        b_on qStart qInst qep (Γ := SMQ :: Γ0) .v1 (.fst .v0) (.snd .v0)
      ∀ ρ : Env [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q],
        gsupp (prefixLiftIface ℓ Pt MP w hw0)
          (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n))
          (wireEval cPost0 ρ) =
        gsupp (prefixOpIface ℓ Pt MP w hw0)
          (AnsPred.inl (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)))
          (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
            (.caseSum .v1
              (.caseSum .v0 cKi (.bind cStep (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
              (.ite (.eqN (.fst .v0) (.nat (min k nInst)))
                (.bind cExtStep (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
                (.bind cLocStep (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))))) ρ))
    {m : ℕ} (hm : m < prefixQTot b qStart qs)
    {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain}
    (hs : PrefixReach2Inv S ℓ (sessionIOBound ℓ qep n) b qStart (prefixQTot b qStart qs)
      (PrefixCanonicalInv S ℓ b qStart) (m + 1) s)
    (ht : (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n)
    (rs : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)).denote)
    (hrs : rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      (prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n))
      (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))) :
    PrefixHandleAnsPost ℓ (Pt := Pt)
        (prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - m)) rs.1 ∨
      ∃ i sq y1, t = .inr ⟨i, sq⟩ ∧ rs.1 = .inr y1 ∧
        ExtSmRespCap ℓ (sessionIOBound ℓ qep n) y1 := by
  have hw0 := hwPos hWin
  have hMPrim : MPrimGuardOn
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)) :=
    mprimGuardOn_prefixLiftAnsPred ℓ Pt MP w hw0 _ _
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let qInst := Finset.sup (Finset.range qStart) qs
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
    qStart
  let Γ0 : List (Ty (atomicSig ℓ Pt)) :=
    [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
  let KQ := keyIndQT (ℓ := ℓ) (Pt := Pt) S
  let SID := sidT (ℓ := ℓ) (Pt := Pt) S
  let SMQ : Ty (atomicSig ℓ Pt) := .prod .nat (atomicSmQT ℓ Pt)
  let cKi := prefixKiStepHaltedC subs0 b_on (Γ := KQ :: .sum KQ SID :: Γ0) .v2 .v0
  let cStep := localStartHaltedClampedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) b_on qStart false
    (Γ := SID :: .sum KQ SID :: Γ0) .v2 .v0
  let cExtStep := extSmStepHaltedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) b_on nInst (Γ := SMQ :: Γ0)
    (.nat (min k nInst)) (.fst .v1) (.snd .v0)
  let cLocStep := haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
    b_on qStart qInst qep (Γ := SMQ :: Γ0) .v1 (.fst .v0) (.snd .v0)
  exact guarded_handlePost_ans_or_extSmCap_for S ℓ MP w (sessionIOBound ℓ qep n) hWin b qStart
    (prefixQTot b qStart qs) hu144
    (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)) (min k nInst)
    (gE := qEncBundle32OkPureE S ℓ Pt (σ := PrefixExecSigmaTy S ℓ Pt))
    (cPost0 := cPost0) (cKi := cKi) (cStep := cStep) (cExtStep := cExtStep) (cLocStep := cLocStep)
    hguard
    (fun s0 t0 => qEncBundle32OkPureE_eval S ℓ w (σ := PrefixExecSigmaTy S ℓ Pt) s0 t0)
    hgs
    (fun m0 hm0 kq =>
      prefixKiPostArm_kiRespLen S ℓ MP w (sessionIOBound ℓ qep n) hWin _ b qStart
        (prefixQTot b qStart qs) hMPrim m0 hm0 .v2 .v0 rfl rfl kq)
    (fun m0 hm0 =>
      prefixStartPostArm_kiRespLen S ℓ MP w (sessionIOBound ℓ qep n) hWin _ b qStart
        (prefixQTot b qStart qs) hMPrim m0 hm0 .v2 .v0 rfl rfl)
    ((extSmStepHaltedC_psupp_gen (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw0 := hw0)
        (A := prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n))
        (P := fun _ => True) (Q_resp := ExtSmRespCap ℓ (sessionIOBound ℓ qep n)) b_on nInst
        (.nat (min k nInst)) (.fst .v1) (.snd .v0) rfl rfl rfl (extSmRespCap_none ℓ hn1)
        (fun ξ sq0 hsq0 => psupp_forwardExtSm_capS hn1 ξ sq0 hsq0)).conseq
      (fun _ h => h) fun _ y _ hy => hy.1)
    (fun u hu {_} hS hG =>
      haltedStepLocalSm_prefixSmSem S ℓ MP qep w hWin hMPrim b qStart qInst u hu _ _ _
        rfl rfl rfl hS hG)
    hm hs.1 hs.2.1 hs.2.2.2 ht rs hrs


theorem redsHalted_prefixRed_handlePost_eq {Pt : Type}
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep : ℕ)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    let b_on := onlineClampedBudget b
    let nInst := min qStart (min b_on.q_total S.N_send_tot)
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
      qStart
    let Γ0 : List (Ty (atomicSig ℓ Pt)) :=
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
    let KQ := keyIndQT (ℓ := ℓ) (Pt := Pt) S
    let SID := sidT (ℓ := ℓ) (Pt := Pt) S
    let SMQ : Ty (atomicSig ℓ Pt) := .prod .nat (atomicSmQT ℓ Pt)
    let cKi := prefixKiStepHaltedC subs0 b_on (Γ := KQ :: .sum KQ SID :: Γ0) .v2 .v0
    let cStep := localStartHaltedClampedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) b_on qStart false
      (Γ := SID :: .sum KQ SID :: Γ0) .v2 .v0
    let cExtStep := extSmStepHaltedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) b_on nInst (Γ := SMQ :: Γ0)
      (.nat (min k nInst)) (.fst .v1) (.snd .v0)
    let cLocStep := haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
      b_on qStart qInst qep (Γ := SMQ :: Γ0) .v1 (.fst .v0) (.snd .v0)
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k).handlePost =
      .caseSum .v1
        (.caseSum .v0 cKi (.bind cStep (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
        (.ite (.eqN (.fst .v0) (.nat (min k nInst)))
          (.bind cExtStep (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
          (.bind cLocStep (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))) := rfl


theorem haltedPurePrefixRed2Sat_handlePost_gsupp {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) :
    let hw0 := hwPos hWin
    let b_on := onlineClampedBudget b
    let nInst := min qStart (min b_on.q_total S.N_send_tot)
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
      qStart
    let Γ0 : List (Ty (atomicSig ℓ Pt)) :=
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
    let KQ := keyIndQT (ℓ := ℓ) (Pt := Pt) S
    let SID := sidT (ℓ := ℓ) (Pt := Pt) S
    let SMQ : Ty (atomicSig ℓ Pt) := .prod .nat (atomicSmQT ℓ Pt)
    let cKi := prefixKiStepHaltedC subs0 b_on (Γ := KQ :: .sum KQ SID :: Γ0) .v2 .v0
    let cStep := localStartHaltedClampedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) b_on qStart false
      (Γ := SID :: .sum KQ SID :: Γ0) .v2 .v0
    let cExtStep := extSmStepHaltedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) b_on nInst (Γ := SMQ :: Γ0)
      (.nat (min k nInst)) (.fst .v1) (.snd .v0)
    let cLocStep := haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
      b_on qStart qInst qep (Γ := SMQ :: Γ0) .v1 (.fst .v0) (.snd .v0)
    ∀ ρ : Env [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q],
      gsupp (prefixLiftIface ℓ Pt MP w hw0)
        (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n))
        (wireEval (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k).handlePost ρ) =
      gsupp (prefixOpIface ℓ Pt MP w hw0)
        (AnsPred.inl (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)))
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
          (.caseSum .v1
            (.caseSum .v0 cKi (.bind cStep (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
            (.ite (.eqN (.fst .v0) (.nat (min k nInst)))
              (.bind cExtStep (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
              (.bind cLocStep (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))))) ρ) := by
  intro hw0 b_on nInst qDR qInst subs0 Γ0 KQ SID SMQ cKi cStep cExtStep cLocStep ρ
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  let R0_sat := withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)
  have hPostEq := redsHalted_prefixRed_handlePost_eq S ℓ MP qep b qStart qDR qInst k
  exact (((gsupp_liftPureRed2_phases (W := SessG ℓ) MP R0_sat _).2.2.2.2.1 ρ).trans
    (liftC_withCodec2Sat_reSampR2_handlePost_local S ℓ MP w hw0 R_orig (AnsPred.inl _) ρ)).trans
    (congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl _)
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c) ρ)) hPostEq)

end GuardedSerBounds

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSerBase
