/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`bhDrvInitiateIkOkE`, `e2eMirrorBaseTy` in the signature)
public import Computational.Proofs.E2E.Dsl.E2EStateRepr
-- proof-setup: allow-public-import (`liftE2EExpr` in the exported signature)
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
-- proof-setup: allow-public-import (`liftCtx` in the exported signature)
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
-- proof-setup: allow-public-import (`Expr.renameM` in the exported signature)
public import Computational.Proofs.ReductionDsl.MacroLift
-- proof-setup: allow-public-import (`modelRawTbl` in the exported signature)
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij
-- proof-setup: allow-public-import (`adapterBaseMP`, `X25519Pt` codec in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import (statements mention HaltedKindRedCodeResidualWide / compTwoOpsInst)
-- proof-setup: allow-public-import (`haltedPureKindRedSat`, `redsHalted` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
-- proof-setup: allow-public-import (`kindNatRC`, `CompXB` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
-- proof-setup: allow-public-import (`KSuppNF`, `KSupp`, `lowerKindC` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`KindInitDesSerOK`, `KindFinDesSerOKG`, `RAMWidthOK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseCount  -- proof-setup: allow-public-import
-- proof-setup: allow-public-import (`kindReachShp`, `KindReachSem` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
-- proof-setup: allow-public-import (`KEOK`, `lowerKindE`, `pureifyExpr`, `rkPureOpW` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`KindStepShp`, `KindStepSem`, `p6SmStep` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts
-- proof-setup: allow-public-import (`ArmShpIn`, `ArmShpPost`, `TrArmShp`, … in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`chArmShp` used in the assembly)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCh
-- proof-setup: allow-public-import (`finRetE_shp` used in the assembly)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpFin
-- proof-setup: allow-public-import (`StepShpPre`, `SessArmOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpGlue
-- proof-setup: allow-public-import (`inlRetE_sat` used in the assembly)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpInl
-- proof-setup: allow-public-import (`recvTailShp_full` used in the assembly)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpRecvTail
-- proof-setup: allow-public-import (`trArmShp` used in the assembly)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrGs
-- proof-setup: allow-public-import (`StepArmPre`, `armCtx`, `stOps`, `tagE` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
-- proof-setup: allow-public-import (`hwFour` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
public import Computational.Proofs.WordRAM.Form1.Composition.HeadlineClose -- proof-setup: allow-public-import (compiledHaltedKindForNative_to_modelAdvKLink)
-- proof-setup: allow-public-import (`NatWidthOK` in exported `kindNatWidthOK_*` signatures)
public import Computational.Proofs.WordRAM.Native.PqPhaseCodec
-- proof-setup: allow-public-import (`RAMWordWindow` in exported signatures)
public import Computational.Specifications.MainSecurity.OracleWordRAM
-- proof-setup: allow-public-import (`X25519Pt` in the witness statements)
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Consolidated P6 Base DesSer, Wire, Init/Fin, & StepShp Support (`AutoCompHaltedKindP6Base`)

Untrusted, proofs only (`std3`). Consolidated internal P6 closure support.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base

open scoped BigOperators ENNReal
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore (fits_of_lt64
  inlR_renameM)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted
  redsHalted_kindRed_totalCost_le_min)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitness (bhE2ECostBudget_eq_factors
  e2eFreshScanInnerFactor e2ePerStepWeightedFactor)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhDrvInitiateIkOkE e2eMirrorBaseTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy emptyDrvStateAtomicE
  finishKindClampedE initKindC liftE2EExpr sessHTy)
open Computational.Proofs.E2E.Dsl.KindRedHalted (haltedKindStepCost kindHandleHalted_cost_le
  kindRedHalted kindRedHalted_totalCost_le_leaf)
open Computational.Proofs.E2E.Dsl.KindRedHaltedInst (HaltedLocalSmKindStepInst
  mkKindSubprogramsHaltedClamped mkKindSubprogramsHaltedClamped_endpointCost_le
  mkKindSubprogramsHaltedClamped_stepCost_le)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget
  onlineClampedBudget_q_total_le)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_queries OpQTbl RestQ SampQTbl
  TEmbed guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exprExtra_eq_exprWork)
open Computational.Proofs.WordRAM.Compile.CompileSim (dsl_phase_cost_le_totalCost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampC)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra blobEqExtra_le_min)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryTD compInit_dsInit
  withCodecSat_totalCost)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (five12_le_sessionIOBound
  gen_of_concreteOn_ops haltedPureKindRedCd_totalCost_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (haltedPureKindRedSat_eq_cd
  mpArgsOfBundle redsHalted_kindRed_unlifted_costs_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (HaltedKindRedCodeResidualWide
  compTwoOpsInst compiledHaltedKindForNative_of_wideRedCodeQ)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_opSize_le_cap haltedPureKindRedSat_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindNatRC kindXF kindXI
  kindXS)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW ShTrackWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF KSupp KSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindFinDesSerOKG
  KindInitDesSerOK KindStepSem KindStepShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseCount (rOrig)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi (exprOps_noOps_pureifyExpr
  exprWork_eq_zero_of_noOps finishKindClampedE_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindInvN kindQTot kindΔ
  kindΔ_init_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (KindReachSem
  kindReachShp kindReach_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK
  compOps_isPure_liftE_kind haltedPureKindRedSat_phases_eq_lowerKindC lowerKindC lowerKindC_bind
  lowerKindC_ret lowerKindC_sample_pure lowerKindE lowerKindE_pure pureifyComp pureifyExpr
  rkPureOpW rkSiteD untabled_isPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KindReach
  compKindQueryCode17 compKindQueryCodecSpec17 kindSessHShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts (p6SmStep_stepC_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn ArmShpPost
  ChArmShp RecvTailShp TrArmShp gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCh (chArmShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpFin (finRetE_shp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpGlue (StepShpPre
  armShpIn_of_stepArmPre stepShpPre_of_reach trackE_shp_step)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpInl (inlRetE_sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpRecvTail (recvTailShp_full)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrGs (trArmShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (StepArmPre armCtx finRetE
  inlRetE outT prepE stOps stepCtx stepGenC_KSuppNF_of_arms stepOutT tagE topE trackE trkCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps extraTblOfTwoOps_ok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compFinish_dsFin_flex
  compNatFB compNatHB compNatRC_pccaps_193 compNatTDF compNatTDI compNatTDS compNatTSF compNatTSI
  compNatTSS compNat_inOK compNat_layoutOK_kind compNat_sR_fits_w two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.HeadlineClose (compiledHaltedKindForNative_to_modelAdvKLink)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindSampCode
  e2eActiveTag e2eKeyIndTargetIfaceR hwPos pureKindRedOf_totalCost_le)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compFullEMF
  compFullEMF_extOKOn_cap compOps_compUnInl compOps_isInl_of_pure compUnInl compUnInl_queries
  exprUnInl exprUnInl_cost)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_pbytes_length)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.E2E (Bytes bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (ModelPrimBundle SessionGroupAndKemOK sessionAnsSlack
  sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.Costed (bundleT e2eSig)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs kindWire modelRAMTime modelRAMTimeByKind
  modelWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMSnapshot RAMWidthOK
  RAMWordWindow nativeWire ramTime)
open _root_.MainSecurity.RAMBound (ramQueryIOK ramTime0 ramTimeK)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty UniformSamplerTag Var atomicE2EOps
  atomicPureOps atomicSig e2eKeyIndTargetIface keyIndQdec keyIndQenc liftRen)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)

section S_PhaseWordsCaps

/-! ## 1. Cost-weighted static op-query bounds of `liftE` / `liftC` -/

section StaticQueriesW

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'}

private theorem mul_le_mul_cost_add1 (M K q c : ℕ) (h : q ≤ M * c) : K * q ≤ M * (K * (c + 1)) := by
  calc K * q ≤ K * (M * c) := Nat.mul_le_mul_left K h
    _ = M * (K * c) := by rw [Nat.mul_left_comm]
    _ ≤ M * (K * (c + 1)) := Nat.mul_le_mul_left M (Nat.mul_le_mul_left K (Nat.le_succ c))

private theorem max_le_mul_max (M a b c d : ℕ) (ha : a ≤ M * c) (hb : b ≤ M * d) :
    max a b ≤ M * max c d :=
  max_le (ha.trans (Nat.mul_le_mul_left M (le_max_left c d)))
    (hb.trans (Nat.mul_le_mul_left M (le_max_right c d)))

variable (wt : (withOpQ I Emb tbl stbl).Tag → ℕ) (M : ℕ)
  (hwt : ∀ g, wt (.inl g) ≤ M * O.cost g.1) (hinr : ∀ g, wt (.inr g) = 0)
include hwt hinr

omit hinr in
/-- `liftE` emits `wt`-weighted op-queries of total weight at most `M * e.cost`. -/
theorem liftE_queries_le_mul_cost {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE I Emb tbl stbl e).queries wt (fun _ => 0) ≤ M * e.cost := by
  induction e with
  | op o a iha =>
    by_cases h : (tbl o).isSome = true
    · have hc : wt (.inl ⟨o, h⟩) ≤ M * O.cost o := hwt ⟨o, h⟩
      simp only [liftE, h, ↓reduceDIte, Comp.queries, Expr.cost, Nat.mul_add]
      omega
    · simp only [liftE, guardQ, h, ↓reduceDIte, Bool.false_eq_true]
      split_ifs <;> simp only [Comp.queries, Expr.cost, Nat.mul_add] <;> omega
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    have hm := mul_le_mul_cost_add1 M K _ _ ihp
    simp only [Nat.mul_add] at hm
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Expr.cost, Comp.renameM_queries, Nat.mul_add] <;> omega
  | foldrB K l z f ihl ihz ihf =>
    have hm := mul_le_mul_cost_add1 M K _ _ ihf
    simp only [Nat.mul_add] at hm
    simp only [liftE, guardQ]
    split_ifs <;>
      simp only [Comp.queries, Expr.cost, Comp.wk2, Comp.renameM_queries, Nat.mul_add] <;> omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
    have hmx := max_le_mul_max M _ _ _ _ iha ihb
    simp only [liftE, guardQ]
    split_ifs <;>
      simp only [Comp.queries, Expr.cost, Comp.wk1, Comp.renameM_queries, Nat.mul_add] <;> omega
  | _ =>
    simp only [liftE, guardQ]
    try split_ifs
    all_goals
      simp only [Comp.queries, Expr.cost, Comp.wk1, Comp.wk2, Comp.renameM_queries,
        Nat.mul_add] at *
    all_goals omega

/-- `liftC` emits `wt`-weighted op-queries of total weight at most `M * c.cost`. -/
theorem liftC_queries_le_mul_cost {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC I Emb tbl stbl c).queries wt (fun _ => 0) ≤ M * c.cost := by
  have hE := fun {Δ : List (Ty S)} {v : Ty S} (e : Expr O Δ v) =>
    liftE_queries_le_mul_cost wt M hwt e
  induction c with
  | ret e =>
    have he := hE e
    simp only [liftC, Comp.cost, Nat.mul_add]
    omega
  | bind c k ihc ihk =>
    simp only [liftC, Comp.queries, Comp.cost, Nat.mul_add]
    omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    have hb := hE b
    have hmx := max_le_mul_max M _ _ _ _ ihc ihd
    simp only [liftC]
    split_ifs <;>
      simp only [Comp.queries, Comp.cost, Comp.wk1, Comp.renameM_queries, Nat.mul_add] <;> omega
  | sample s e =>
    have he := hE e
    simp only [liftC, Comp.cost]
    by_cases hs : (stbl s).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hs)]
      have h0 := hinr (.inl ⟨s, hs⟩)
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, Nat.mul_add] <;> omega
    · rw [dite_eq_right_of_eq_false (eq_false hs)]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, Nat.mul_add] <;> omega
  | query g e =>
    have he := hE e
    have h0 := hinr (.inr g)
    simp only [liftC, Comp.cost]
    by_cases hq : qFree tbl e = true <;>
      simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, Nat.mul_add] <;> omega
  | iter n e body ih =>
    have he := hE e
    have hm := mul_le_mul_cost_add1 M n _ _ ih
    simp only [Nat.mul_add] at hm
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.renameM_queries, Nat.mul_add] <;> omega
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
    have hl := hE l
    have hm := mul_le_mul_cost_add1 M K _ _ ih
    simp only [Nat.mul_add] at hm
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.renameM_queries, Nat.mul_add] <;> omega
  | consumeFirstM K l p mk ih =>
    have hl := hE l
    have hmk := hE mk
    have hsum : (liftE I Emb tbl stbl mk).queries wt (fun _ => 0) +
        (liftC I Emb tbl stbl p).queries wt (fun _ => 0) ≤ M * (p.cost + mk.cost) := by
      rw [Nat.mul_add]; omega
    have hm := mul_le_mul_cost_add1 M K _ _ hsum
    simp only [Nat.mul_add] at hm
    have hm0 := mul_le_mul_cost_add1 M K ((liftC I Emb tbl stbl p).queries wt (fun _ => 0))
      (p.cost + mk.cost) (ih.trans (Nat.mul_le_mul_left M (Nat.le_add_right _ _)))
    simp only [Nat.mul_add] at hm0
    clear hE
    simp only [liftC]
    split_ifs <;>
      simp only [Comp.queries, Comp.cost, Comp.renameM_queries, Nat.add_zero, Nat.zero_add,
        Nat.mul_add] at * <;>
      omega
  | foldM K l z f ih =>
    have hl := hE l
    have hz := hE z
    have hm := mul_le_mul_cost_add1 M K _ _ ih
    simp only [Nat.mul_add] at hm
    simp only [liftC]
    split_ifs <;>
      simp only [Comp.queries, Comp.cost, Comp.wk1, Comp.renameM_queries, Nat.mul_add] <;> omega

end StaticQueriesW

/-! ## 3. `M`-scaled words caps on `haltedPureKindRedSat` -/

section RkWords

variable {Pt : Type} [BitCodec Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
  (qep w : ℕ) (hw : RAMWordWindow w) (b : SignalPqxdh.QueryBudget) (qStart qDR qInst : ℕ)
  (wtW : (compKindIface S ℓ Pt MP w (hwPos hw)).Tag → ℕ) (M : ℕ)
  (hWop : ∀ g, wtW (.inl (.inl g)) ≤
    M * (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cost g.1)
  (hWk : ∀ g, wtW (.inl (.inr (.inr g))) = 0)

include hWk in
theorem wtW_inl_inr_eq_zero
    (g : {s : (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hw)).smp.Samp //
        (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hw)) s).isSome = true} ⊕
      (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hw)).Tag) :
    wtW (.inl (.inr g)) = 0 := by
  rcases g with s | g
  · exact absurd s.2 (by simp [noStbl])
  · exact hWk g

include hWop hWk in
/-- Static `wtW`-weight of the lifted image of any original computation. -/
theorem inlR_liftC_reSampC_queries_wtW_le {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    (Comp.inlR (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hw))
        (modelE ℓ Pt (SignalPqxdh.keyIndSpec S))
        (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP)
        (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hw)))) (e2eRest ℓ Pt (SignalPqxdh.keyIndSpec S))
      (liftC (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hw)) (modelE ℓ Pt (SignalPqxdh.keyIndSpec S))
        (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP)
        (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hw)))
        (reSampC (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w (hwPos hw)) c))).queries
      wtW (fun _ => 0) ≤ M * c.cost := by
  refine (Comp.inlR_queries _ _ _).trans_le ?_
  refine (liftC_queries_le_mul_cost (fun g => wtW (.inl g)) M hWop
    (wtW_inl_inr_eq_zero S ℓ MP w hw wtW hWk) _).trans ?_
  rw [cost_reSampC]

include hWop hWk in
theorem Rk_init_queries_wtW_le :
    (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).init.queries wtW (fun _ => 0) ≤
      M * (rOrig S ℓ MP qep b qStart qDR qInst).init.cost :=
  ((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans_le
    (inlR_liftC_reSampC_queries_wtW_le S ℓ MP w hw wtW M hWop hWk _)

include hWop hWk in
attribute [local irreducible] Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted in
theorem Rk_finish_queries_wtW_le :
    (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).finish.queries wtW (fun _ => 0) ≤
      M * (rOrig S ℓ MP qep b qStart qDR qInst).finish.cost :=
  ((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans_le
    (inlR_liftC_reSampC_queries_wtW_le S ℓ MP w hw wtW M hWop hWk _)

end RkWords

end S_PhaseWordsCaps

section S_PhaseSimIF

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] [BitCodec Pt] in
/-- An op-free pure expression has zero extra cost after `pureifyExpr`. -/
private theorem exprExtra_pureifyExpr_zero {MP' : _root_.CryptoVerification.E2E.RAM.ModelPrimArgs ℓ Pt}
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode
      (_root_.ReductionDsl.atomicPureOps ℓ Pt))
    {Γ : List (Ty (_root_.ReductionDsl.atomicSig ℓ Pt))} {t : Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
    (e : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP'.P MP'.sp.C MP'.sp.K MP'.sp.decT MP'.sp.encT)
      Γ t)
    (h : ExprOps IsPureE2EOp e) (h0 : ExprOps (fun _ => False) e) (ρ : Env Γ) :
    exprExtra E (pureifyExpr e h) ρ = 0 :=
  (exprExtra_eq_exprWork E _ ρ).trans
    (exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ h h0))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- Sampler extra cost on `concreteExtCodeC (compKindSampCode …)`: `XS + 6 = 6`. -/
theorem sampX_le_six (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt
        (mpArgsOfBundle MP) w (hwPos hWin)))
    (s : (Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt
      (mpArgsOfBundle MP) w (hwPos hWin)).smp.Samp) (x) :
    (concreteExtCodeC (O := _root_.ReductionDsl.atomicPureOps ℓ Pt)
      (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qc).sampX s x ≤ 6 := by
  change (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).XS s x + 6 ≤ 6
  have h0 : (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).XS s x = 0 := by
    unfold compKindSampCode
    exact Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSampCodeR_XS
      (I := Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt
        (mpArgsOfBundle MP) w (hwPos hWin))
      (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w (hwPos hWin))
      rfl s x
  rw [h0]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Conjunct (1)**: init extra cost `XI := fun _ => 6 ≤ kindXI`. -/
theorem kindNatRC_xb_init :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    ∃ XI, CompXB qcs.A E EC Rk.init XI ∧ XI (.cons () .nil) ≤ rc.init.xMax := by
  intro qDR qInst Rk E EC rc
  obtain ⟨hI, -, -⟩ := haltedPureKindRedSat_phases_eq_lowerKindC S ℓ (mpArgsOfBundle MP) qep w
    hWin b qStart qDR qInst
  refine ⟨fun _ => 6, ?_, ?_⟩
  · change CompXB qcs.A E EC
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst).init _
    rw [hI]
    change CompXB qcs.A E EC (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.lowerKindC
      S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
      (.bind initKindC (.ret (.pair .unit (.pair (.var .zero) .nil))))) _
    rw [lowerKindC_bind, lowerKindC_ret, initKindC, lowerKindC_bind,
      lowerKindC_sample_pure S ℓ _ w _ _ .unit (by simp [ExprOps]), lowerKindC_ret,
      lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps, emptyDrvStateAtomicE]),
      lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps])]
    refine .bind _ _ (fun _ => 6) (fun _ => 0) _
      (.bind _ _ (fun _ => 6) (fun _ => 0) _ (.sample _ _ _ fun ρ => ?_)
        (.ret _ _ fun ρ => ?_) fun _ => ⟨le_rfl, fun _ _ => Nat.le_of_eq (Nat.add_zero 6)⟩)
      (.ret _ _ fun ρ => ?_) fun _ => ⟨le_rfl, fun _ _ => Nat.le_of_eq (Nat.add_zero 6)⟩
    · exact (Nat.add_le_add (exprExtra_pureifyExpr_zero ℓ (MP' := mpArgsOfBundle MP) E (Γ := [.unit])
        .unit (by simp [ExprOps]) (by simp [ExprOps]) ρ).le
        (sampX_le_six S ℓ MP w hWin qcs.qc _ _)).trans (Nat.le_of_eq (Nat.zero_add 6))
    · exact (exprExtra_pureifyExpr_zero ℓ E _ _ (by simp [ExprOps, emptyDrvStateAtomicE]) ρ).le
    · exact (exprExtra_pureifyExpr_zero ℓ E _ _ (by simp [ExprOps]) ρ).le
  · change 6 ≤ kindXI
    unfold kindXI
    decide

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Conjunct (2), strong form**: finish extra cost `XF0 := fun _ => 0`, below `rc.fin.xMax`
everywhere. -/
theorem kindNatRC_xb_finish_all :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    ∃ XF0, CompXB qcs.A E EC Rk.finish XF0 ∧ ∀ ρ, XF0 ρ ≤ rc.fin.xMax := by
  intro qDR qInst Rk E EC rc
  obtain ⟨-, -, hF⟩ := haltedPureKindRedSat_phases_eq_lowerKindC S ℓ (mpArgsOfBundle MP) qep w
    hWin b qStart qDR qInst
  have h0 := finishKindClampedE_noOps (ℓ := ℓ) (Pt := Pt) (P := (mpArgsOfBundle MP).P)
    (C := (mpArgsOfBundle MP).sp.C) (K := (mpArgsOfBundle MP).sp.K)
    (decT := (mpArgsOfBundle MP).sp.decT) (encT := (mpArgsOfBundle MP).sp.encT) S
    (onlineClampedBudget b) qStart
  have hpure : ExprOps IsPureE2EOp
      (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := (mpArgsOfBundle MP).P)
        (C := (mpArgsOfBundle MP).sp.C) (K := (mpArgsOfBundle MP).sp.K)
        (decT := (mpArgsOfBundle MP).sp.decT) (encT := (mpArgsOfBundle MP).sp.encT)
        (onlineClampedBudget b) qStart
        (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1) :=
    Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.ExprOps.mono
      (fun _ hf => hf.elim) _ h0
  refine ⟨fun _ => 0, ?_, fun _ => Nat.zero_le _⟩
  change CompXB qcs.A E EC
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst).finish _
  rw [hF]
  change CompXB qcs.A E EC (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.lowerKindC
    S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
    (.ret (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := (mpArgsOfBundle MP).P)
        (C := (mpArgsOfBundle MP).sp.C) (K := (mpArgsOfBundle MP).sp.K)
        (decT := (mpArgsOfBundle MP).sp.decT) (encT := (mpArgsOfBundle MP).sp.encT)
        (onlineClampedBudget b) qStart
        (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1))) _
  rw [lowerKindC_ret, lowerKindE_pure _ _ _ _ _ _ hpure]
  exact .ret _ _ fun ρ => (exprExtra_pureifyExpr_zero ℓ E _ hpure h0 ρ).le

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Conjunct (2)**, in the exact `phases_sim` shape (any `InvN`, `Reach`). -/
theorem kindNatRC_xb_finish {α : Type}
    (InvN : ℕ → α →
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote → Prop)
    (Reach : ℕ →
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote → Prop) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    ∃ XF0, CompXB qcs.A E EC Rk.finish XF0 ∧
      ∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
        XF0 (.cons s (.cons bOut .nil)) ≤ rc.fin.xMax := by
  intro qDR qInst qTot Rk E EC rc
  obtain ⟨XF0, hXB, hle⟩ := kindNatRC_xb_finish_all S ℓ MP qep w n hWin b qStart qs twoOps qcs
  exact ⟨XF0, hXB, fun _ _ _ _ _ _ _ => hle _⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Conjunct (3)**: `compReq ≤ room` for all three phases (definitional for `compNatRC`). -/
theorem kindNatRC_compReq_room :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    compReq E EC Rk.init ≤ rc.init.room ∧
      compReq E EC Rk.handle ≤ rc.step.room ∧
      compReq E EC Rk.finish ≤ rc.fin.room := by
  intro qDR qInst Rk E EC rc
  refine ⟨?_, ?_, ?_⟩ <;>
    dsimp only [rc, kindNatRC, Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.compNatRC,
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.compInitPC,
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.compHandlePC,
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.compFinishPC,
      Computational.Proofs.WordRAM.Native.PqPhaseCodec.natInitPC,
      Computational.Proofs.WordRAM.Native.PqPhaseCodec.natFinishPC] <;>
    exact le_rfl

end S_PhaseSimIF

/-! ### Spec17Wire -/

/-- The `.roQuery` side condition of `HaltedKindSimExpr.xq17_keyInd_roQuery_le`
(`18 * ℓ + 2 ^ 28 ≤ nIO`) holds unconditionally at `nIO := sessionIOBound ℓ qep n`. -/
theorem eighteen_ell_add_28_le_sessionIOBound (ℓ qep n : ℕ) :
    18 * ℓ + 2 ^ 28 ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
  omega

/-- **Spec17 wide master theorem:** reduces `CompiledHaltedKindForNative S ℓ` to
`HaltedKindRedCodeResidualWide` at `compTwoOpsInst` and the tight `2 ^ 17`-cap
`compKindQueryCodecSpec17`. Same conclusion as
`HaltedCompPureKit.compiledHaltedKindForNative_of_wideRedCode`. -/
theorem compiledHaltedKindForNative_of_wideRedCode17 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hRes :
      ∀ (hLaw : LawfulBitCodec Pt)
        (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k),
        SetupFits32 S →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
        CryptoWellFormedPrimitivesδ P →
        SpqrOutBounded P →
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
        (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w),
        modelWireMin ≤ n →
        RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
            modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
          (sessionIOBound ℓ qep n) →
        HaltedKindRedCodeResidualWide S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin
          b qStart qs (compTwoOpsInst ℓ Pt w hWin)
          (compKindQueryCodecSpec17 S ℓ qep w n ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ hWin
            hLaw hPtW)) :
    CompiledHaltedAssembly.CompiledHaltedKindForNative (Pt := Pt) S ℓ :=
  compiledHaltedKindForNative_of_wideRedCodeQ S ℓ
    (fun qep w n MP_args hWin hLaw hPtW =>
      compKindQueryCodecSpec17 S ℓ qep w n MP_args hWin hLaw hPtW) hRes

/-- Spec17 sibling of `HeadlineClose.compiledHaltedKindForNative_of_holes_modelAdvKLink`:
assemble `ModelAdvKLink.CompiledHaltedKindForNative S ℓ` from
`HaltedKindRedCodeResidualWide` at `compKindQueryCodecSpec17`. -/
theorem compiledHaltedKindForNative_of_holes17_modelAdvKLink {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hKindHoles :
      ∀ (hLaw : LawfulBitCodec Pt)
        (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k),
        SetupFits32 S →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
        CryptoWellFormedPrimitivesδ P →
        SpqrOutBounded P →
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
        (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w),
        modelWireMin ≤ n →
        RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
            modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
          (sessionIOBound ℓ qep n) →
        HaltedKindRedCodeResidualWide S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin
          b qStart qs (compTwoOpsInst ℓ Pt w hWin)
          (compKindQueryCodecSpec17 S ℓ qep w n ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ hWin
            hLaw hPtW)) :
    ModelAdvKLink.CompiledHaltedKindForNative (Pt := Pt) S ℓ :=
  compiledHaltedKindForNative_to_modelAdvKLink S ℓ
    (compiledHaltedKindForNative_of_wideRedCode17 S ℓ hKindHoles)

/-! ### SimExprNq -/

/-! ## Copied private helpers (from `HaltedKindSimBase`) -/

private theorem congrArg3 {α β γ δ : Type} (f : α → β → γ → δ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    f a₁ b₁ c₁ = f a₂ b₂ c₂ := by
  subst ha hb hc; rfl

private theorem pureifyComp_eq_of_eq {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t}
    (hc : c₁ = c₂) (h₁ : CompOps IsPureE2EOp c₁) (h₂ : CompOps IsPureE2EOp c₂) :
    pureifyComp c₁ h₁ = pureifyComp c₂ h₂ := by
  subst hc; rfl

private theorem exprUnInl_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (e : Expr (Ops.sum O₁ O₂) Γ t)
      (h : ExprOps PureifyOps.IsInlOp e)
      (h' : ExprOps PureifyOps.IsInlOp (e.renameM ξ)),
      exprUnInl (e.renameM ξ) h' = (exprUnInl e h).renameM ξ := by
  intro Γ Δ t ξ e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _; rfl
  | op o a iha =>
      intro h h'
      rcases o with o₁ | _
      · exact congrArg (Expr.op o₁) (iha ξ h.2 h'.2)
      · exact nomatch h.1
  | mulK k a iha => intro h h'; exact congrArg (Expr.mulK k) (iha ξ h h')
  | divK k a iha => intro h h'; exact congrArg (Expr.divK k) (iha ξ h h')
  | modK k a iha => intro h h'; exact congrArg (Expr.modK k) (iha ξ h h')
  | not a iha => intro h h'; exact congrArg Expr.not (iha ξ h h')
  | fst a iha => intro h h'; exact congrArg Expr.fst (iha ξ h h')
  | snd a iha => intro h h'; exact congrArg Expr.snd (iha ξ h h')
  | inl a iha => intro h h'; exact congrArg Expr.inl (iha ξ h h')
  | inr a iha => intro h h'; exact congrArg Expr.inr (iha ξ h h')
  | some a iha => intro h h'; exact congrArg Expr.some (iha ξ h h')
  | len a iha => intro h h'; exact congrArg Expr.len (iha ξ h h')
  | tconst a iha => intro h h'; exact congrArg Expr.tconst (iha ξ h h')
  | add a b iha ihb => intro h h'; exact congrArg₂ Expr.add (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | sub a b iha ihb => intro h h'; exact congrArg₂ Expr.sub (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | lt a b iha ihb => intro h h'; exact congrArg₂ Expr.lt (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | eqN a b iha ihb => intro h h'; exact congrArg₂ Expr.eqN (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | and a b iha ihb => intro h h'; exact congrArg₂ Expr.and (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | pair a b iha ihb => intro h h'; exact congrArg₂ Expr.pair (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | cons a b iha ihb => intro h h'; exact congrArg₂ Expr.cons (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | take a b iha ihb => intro h h'; exact congrArg₂ Expr.take (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | appendL K a b iha ihb =>
      intro h h'; exact congrArg₂ (Expr.appendL K) (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | tget a b iha ihb => intro h h'; exact congrArg₂ Expr.tget (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | letE a b iha ihb =>
      intro h h'; exact congrArg₂ Expr.letE (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | findB K a b iha ihb =>
      intro h h'; exact congrArg₂ (Expr.findB K) (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | anyB K a b iha ihb =>
      intro h h'; exact congrArg₂ (Expr.anyB K) (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | mapB K a b iha ihb =>
      intro h h'; exact congrArg₂ (Expr.mapB K) (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | ite a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 Expr.ite (iha ξ h.1 h'.1) (ihb ξ h.2.1 h'.2.1) (ihc ξ h.2.2 h'.2.2)
  | tset a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 Expr.tset (iha ξ h.1 h'.1) (ihb ξ h.2.1 h'.2.1) (ihc ξ h.2.2 h'.2.2)
  | caseOpt a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 Expr.caseOpt (iha ξ h.1 h'.1) (ihb ξ h.2.1 h'.2.1)
        (ihc (liftRen ξ) h.2.2 h'.2.2)
  | caseSum a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 Expr.caseSum (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2.1 h'.2.1)
        (ihc (liftRen ξ) h.2.2 h'.2.2)
  | foldrB K a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 (Expr.foldrB K) (iha ξ h.1 h'.1) (ihb ξ h.2.1 h'.2.1)
        (ihc (liftRen (liftRen ξ)) h.2.2 h'.2.2)

private theorem compUnInl_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (c : Comp (Ops.sum O₁ O₂) I Γ t)
      (h : CompOps PureifyOps.IsInlOp c)
      (h' : CompOps PureifyOps.IsInlOp (c.renameM ξ)),
      compUnInl (c.renameM ξ) h' = (compUnInl c h).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret e => intro h h'; exact congrArg Comp.ret (exprUnInl_renameM ξ e h h')
  | sample s e => intro h h'; exact congrArg (Comp.sample s) (exprUnInl_renameM ξ e h h')
  | query g e => intro h h'; exact congrArg (Comp.query g) (exprUnInl_renameM ξ e h h')
  | bind c k ihc ihk =>
      intro h h'; exact congrArg₂ Comp.bind (ihc ξ h.1 h'.1) (ihk (liftRen ξ) h.2 h'.2)
  | ite b c d ihc ihd =>
      intro h h'
      exact congrArg3 Comp.ite (exprUnInl_renameM ξ b h.1 h'.1)
        (ihc ξ h.2.1 h'.2.1) (ihd ξ h.2.2 h'.2.2)
  | caseOpt e n s ihn ihs =>
      intro h h'
      exact congrArg3 Comp.caseOpt (exprUnInl_renameM ξ e h.1 h'.1)
        (ihn ξ h.2.1 h'.2.1) (ihs (liftRen ξ) h.2.2 h'.2.2)
  | caseSum e l r ihl ihr =>
      intro h h'
      exact congrArg3 Comp.caseSum (exprUnInl_renameM ξ e h.1 h'.1)
        (ihl (liftRen ξ) h.2.1 h'.2.1) (ihr (liftRen ξ) h.2.2 h'.2.2)
  | iter n e body ihb =>
      intro h h'
      exact congrArg₂ (Comp.iter n) (exprUnInl_renameM ξ e h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | findM K l p ihp =>
      intro h h'
      exact congrArg₂ (Comp.findM K) (exprUnInl_renameM ξ l h.1 h'.1) (ihp (liftRen ξ) h.2 h'.2)
  | anyM K l p ihp =>
      intro h h'
      exact congrArg₂ (Comp.anyM K) (exprUnInl_renameM ξ l h.1 h'.1) (ihp (liftRen ξ) h.2 h'.2)
  | mapM K l f ihf =>
      intro h h'
      exact congrArg₂ (Comp.mapM K) (exprUnInl_renameM ξ l h.1 h'.1) (ihf (liftRen ξ) h.2 h'.2)
  | consumeFirstM K l p mk ihp =>
      intro h h'
      exact congrArg3 (Comp.consumeFirstM K) (exprUnInl_renameM ξ l h.1 h'.1)
        (ihp (liftRen ξ) h.2.1 h'.2.1) (exprUnInl_renameM (liftRen ξ) mk h.2.2 h'.2.2)
  | foldM K l z f ihf =>
      intro h h'
      exact congrArg3 (Comp.foldM K) (exprUnInl_renameM ξ l h.1 h'.1)
        (exprUnInl_renameM ξ z h.2.1 h'.2.1) (ihf (liftRen (liftRen ξ)) h.2.2 h'.2.2)

private theorem compUnInl_congr {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    {d₁ d₂ : Comp (Ops.sum O₁ O₂) I Γ t} (hd : d₁ = d₂)
    (p₁ : CompOps PureifyOps.IsInlOp d₁) (p₂ : CompOps PureifyOps.IsInlOp d₂) :
    compUnInl d₁ p₁ = compUnInl d₂ p₂ := by
  subst hd; rfl

private theorem pureifyComp_congr_renameM {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {c₁ : Comp (atomicE2EOps ℓ P C K decT encT) I Δ t}
    {c₂ : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t}
    (hc : c₁ = c₂.renameM ξ)
    (h₁ : CompOps IsPureE2EOp c₁) (h₂ : CompOps IsPureE2EOp c₂) :
    pureifyComp c₁ h₁ = (pureifyComp c₂ h₂).renameM ξ := by
  subst hc
  dsimp only [pureifyComp]
  have hInner := compUnInl_renameM ξ c₂ (compOps_isInl_of_pure c₂ h₂).1
    (compOps_isInl_of_pure (c₂.renameM ξ) h₁).1
  have hpMid : CompOps PureifyOps.IsInlOp
      ((compUnInl c₂ (compOps_isInl_of_pure c₂ h₂).1).renameM ξ) :=
    (compOps_renameM (compUnInl c₂ (compOps_isInl_of_pure c₂ h₂).1) ξ).2
      (compOps_compUnInl c₂ (compOps_isInl_of_pure c₂ h₂).1 (compOps_isInl_of_pure c₂ h₂).2)
  exact (compUnInl_congr hInner _ hpMid).trans
    (compUnInl_renameM ξ (compUnInl c₂ (compOps_isInl_of_pure c₂ h₂).1) _ hpMid)

/-! ## Lowering equations -/

/-- Non-pure (`qFree = false`) `anyB` expression lowering. -/
theorem lowerKindE_anyB_nq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (K : ℕ)
    (el : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list a))
    (ep : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) .bool)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.anyB K el ep) = false) :
    lowerKindE S ℓ MP w hw (.anyB K el ep) =
      .bind (lowerKindE S ℓ MP w hw el)
        (.anyM K (.var .zero)
          ((lowerKindE S ℓ MP w hw ep).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.anyB K el ep)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ el))
      (.anyM K (.var .zero)
        ((Comp.inlR _ _ (liftE _ _ _ _ ep)).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
    dsimp only [liftE, guardQ]
    simp only [hq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.inlR]
    rw [inlR_renameM]
  dsimp only [lowerKindE]
  refine (pureifyComp_eq_of_eq heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw el, trivial,
     (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw ep)⟩).trans ?_
  dsimp only [pureifyComp, pureifyExpr, compUnInl, exprUnInl]
  refine congrArg (Comp.bind _) (congrArg (Comp.anyM K (.var .zero)) ?_)
  exact pureifyComp_congr_renameM (liftRen (fun ⦃_⦄ v => .succ v)) rfl
    ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw ep))
    (compOps_isPure_liftE_kind S ℓ MP w hw ep)

/-- `ExprOps IsPureE2EOp` of the one-op tail `.op o (.var 0)` for an untabled op `o`. -/
theorem exprOps_op_var_of_untabled {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : modelRawTbl ℓ Pt (keyIndSpec S) MP o = none) :
    ExprOps IsPureE2EOp
      (Expr.op o (.var .zero) :
        Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o :: Γ)
          ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod o)) :=
  ⟨untabled_isPureE2EOp ℓ Pt (keyIndSpec S) MP o ho, trivial⟩

/-- Non-pure (`qFree = false`) untabled `op` expression lowering. -/
theorem lowerKindE_op_nq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : modelRawTbl ℓ Pt (keyIndSpec S) MP o = none)
    (a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.op o a) = false) :
    lowerKindE S ℓ MP w hw (.op o a) =
      .bind (lowerKindE S ℓ MP w hw a)
        (.ret (pureifyExpr (.op o (.var .zero)) (exprOps_op_var_of_untabled (S := S) o ho))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.op o a)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ a)) (.ret (.op o (.var .zero))) := by
    dsimp only [liftE, guardQ]
    simp only [ho, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
    rfl
  dsimp only [lowerKindE]
  refine (pureifyComp_eq_of_eq heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw a, exprOps_op_var_of_untabled (S := S) o ho⟩).trans ?_
  rfl

/-! ## `KEOK` rules -/

/-- Non-pure (`qFree = false`) `anyB` rule for `KEOK`. -/
theorem KEOK.anyB_nq {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (K M : ℕ)
    {el : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list a)}
    {ep : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) .bool}
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.anyB K el ep) = false)
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ}
    (hK : Fits w K)
    (hl : KEOK S ℓ w cap MP hWin qc Q_dom P el
      (fun ρ l => (l.take K).length ≤ M ∧ ∀ x ∈ l.take K, ElemOK ρ x) Bl)
    (hp : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) ep (fun _ _ => True) Bp) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.anyB K el ep) (fun _ _ => True) (Bl + M * Bp) := by
  unfold KEOK
  rw [lowerKindE_anyB_nq S ℓ MP w (hwPos hWin) K el ep hq]
  have htail : KindOK w (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Q_dom
      (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
      (fun (ρ' : Env (.list a :: Γ)) => P (envTl ρ') ∧
        ((List.take K (envHd ρ')).length ≤ M ∧ ∀ x ∈ List.take K (envHd ρ'), ElemOK (envTl ρ') x))
      (.anyM K (.var .zero)
        ((lowerKindE S ℓ MP w (hwPos hWin) ep).renameM (liftRen (fun ⦃_⦄ v => .succ v))))
      (fun _ _ => True) (0 + M * Bp) :=
    KindOK.anyM (Bl := 0) (Bp := Bp) K M (.var .zero) _
      (ElemOK := fun ρ' x => ElemOK (envTl ρ') x) hK
      (fun ρ' ⟨_, hlen, hel⟩ _ => by
        rcases ρ' with _ | ⟨l, ρ⟩
        exact ⟨trivial, le_rfl, hlen, hel⟩)
      (hp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (fun ρ'' ⟨⟨hP, _⟩, hel⟩ hρ'' => by
        rcases ρ'' with _ | ⟨x, _ | ⟨l, ρ⟩⟩
        exact ⟨.cons x ρ, ⟨hP, hel⟩, ⟨hρ''.1, hρ''.2.2⟩,
          fun _ v => by cases v <;> rfl, fun _ h => h⟩))
  exact (hl.bind htail).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Non-pure (`qFree = false`) untabled pure `op` rule for `KEOK`: the argument `a` is
evaluated first (by `ha`), then the single pure op is applied to the bound value. -/
theorem KEOK.op_nq {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : modelRawTbl ℓ Pt (keyIndSpec S) MP o = none)
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o)}
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.op o a) = false)
    {P : Env Γ → Prop}
    {Qa : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o).denote → Prop}
    {Q : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod o).denote → Prop}
    {Ba Bop : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hop : ∀ ρ x, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Qa ρ x → ValFitsW w (aEnc ℓ Pt) _ x →
      let pe := pureifyExpr (.op o (.var .zero)) (exprOps_op_var_of_untabled (S := S) (Γ := Γ) o ho)
      exprFitsW w (aEnc ℓ Pt) pe (.cons x ρ) ∧
        Q ρ ((Expr.op o (.var .zero) :
          Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o :: Γ)
            _).eval (.cons x ρ)) ∧
        exprWork (rkPureOpW ℓ Pt w) pe (.cons x ρ) ≤ Bop) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op o a) Q (Ba + Bop) := by
  unfold KEOK
  rw [lowerKindE_op_nq S ℓ MP w (hwPos hWin) o ho a hq]
  refine ha.bind (KindOK.ret _ _ _
    (fun ρ' ⟨hP, hqa⟩ hρ' => by
      rcases ρ' with _ | ⟨x, ρ⟩
      exact (hop ρ x hP hρ'.2 hqa hρ'.1).1)
    (fun ρ' ⟨hP, hqa⟩ hρ' => by
      rcases ρ' with _ | ⟨x, ρ⟩
      rw [HaltedKindSimBase.pureifyExpr_eval]
      exact (hop ρ x hP hρ'.2 hqa hρ'.1).2.1)
    (fun ρ' ⟨hP, hqa⟩ hρ' => by
      rcases ρ' with _ | ⟨x, ρ⟩
      exact (hop ρ x hP hρ'.2 hqa hρ'.1).2.2))

section S_SimExprInitiateIk

open CryptoVerification.E2E.Costed (keyIndQT)

variable {S : Setup} {ℓ : ℕ} {Pt : Type}

/-- `pow8` is a tabled op of `modelRawTbl`. -/
theorem pow8_isSome (MP : ModelPrimArgs ℓ Pt) :
    (modelRawTbl ℓ Pt (keyIndSpec S) MP
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr ReductionDsl.AtomicPqxdhOp.pow8))) :
        (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)).isSome = true := rfl

/-- `pbytesEq 32 32` is untabled. -/
theorem pbytesEq_none (MP : ModelPrimArgs ℓ Pt) :
    modelRawTbl ℓ Pt (keyIndSpec S) MP
      (Sum.inl (Sum.inl (ReductionDsl.AtomicPureOp.pbytesEq 32 32)) :
        (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op) = none := rfl

/-- Per-element `pbytesEq` work bound (min-gated on the left operand `a`). -/
theorem pbytesEq_work_le {w : ℕ} (hw : 64 ≤ w) (a b : List UInt8) (ha : a.length ≤ 2 ^ 14) :
    blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length ≤ 29987 := by
  refine (blobEqExtra_le_min w _ _).trans ?_
  rw [bytes_encode_length a]
  have h1 : min (9 * a.length + 1) (BitCodec.encode b).length / w ≤ (9 * 2 ^ 14 + 1) / 64 :=
    Nat.div_le_div (by omega) hw (by norm_num)
  have h2 : (9 * 2 ^ 14 + 1) / 64 = 2304 := by norm_num
  omega

/-- Fits and work of the `pow8` post-op `pbytesTakeK 32 32` on a guard-capped raw answer. -/
theorem takeK_facts {w : ℕ} [BitCodec Pt] (hWin : RAMWordWindow w)
    {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ') (y : List UInt8)
    (hy : 9 * y.length + 1 ≤ 2 ^ 17) :
    exprFitsW w (aEnc ℓ Pt)
        (Expr.op (O := atomicPureOps ℓ Pt) (ReductionDsl.AtomicPureOp.pbytesTakeK 32 32)
          (.var .zero) : Expr (atomicPureOps ℓ Pt) (ReductionDsl.PB 32 :: Γ') (ReductionDsl.PB 32))
        (.cons y ρ) ∧
      exprWork (rkPureOpW ℓ Pt w)
        (Expr.op (O := atomicPureOps ℓ Pt) (ReductionDsl.AtomicPureOp.pbytesTakeK 32 32)
          (.var .zero) : Expr (atomicPureOps ℓ Pt) (ReductionDsl.PB 32 :: Γ') (ReductionDsl.PB 32))
        (.cons y ρ) ≤ 836800 := by
  have hyl : y.length ≤ 14563 := by omega
  have ht : (List.take 32 y).length ≤ 32 := List.length_take_le _ _
  have hio1 : (y.length + 31) / 32 ≤ 456 := by omega
  have hio2 : ((List.take 32 y).length + 31) / 32 ≤ 1 := by omega
  refine ⟨⟨trivial, ?_, ?_⟩, ?_⟩
  · show Fits w (aEnc ℓ Pt (.pbytes 32) (List.take 32 y)).length
    rw [aEnc_pbytes_length]
    exact fits_of_lt64 hWin (by omega)
  · show Fits w (16 * w * (((y.length + 31) / 32 + 1) + (((List.take 32 y).length + 31) / 32 + 1)
      + 1))
    refine fits_of_lt64 hWin (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hWin.2)
      (show _ ≤ 460 by omega)) (by norm_num))
  · show 0 + (1600 * (32 + 32) + 1600 * (((y.length + 31) / 32 + 1) +
      (((List.take 32 y).length + 31) / 32 + 1))) ≤ 836800
    omega

/-- Fits and work of one pure `pbytesEq 32 32` on a bound pair `(a, b)` with `|a| ≤ 2¹⁴`, `|b| ≤ Lb`. -/
theorem eqOp_facts {w : ℕ} [BitCodec Pt] (hWin : RAMWordWindow w)
    {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ') (a b : List UInt8) (Lb : ℕ)
    (ha : a.length ≤ 2 ^ 14) (hb : b.length ≤ Lb)
    (hF : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (Lb + 31) / 32 + 5))) :
    exprFitsW w (aEnc ℓ Pt)
        (Expr.op (O := atomicPureOps ℓ Pt) (ReductionDsl.AtomicPureOp.pbytesEq 32 32)
          (.var .zero) : Expr (atomicPureOps ℓ Pt)
            ((ReductionDsl.PB 32).prod (ReductionDsl.PB 32) :: Γ') .bool)
        (.cons (a, b) ρ) ∧
      exprWork (rkPureOpW ℓ Pt w)
        (Expr.op (O := atomicPureOps ℓ Pt) (ReductionDsl.AtomicPureOp.pbytesEq 32 32)
          (.var .zero) : Expr (atomicPureOps ℓ Pt)
            ((ReductionDsl.PB 32).prod (ReductionDsl.PB 32) :: Γ') .bool)
        (.cons (a, b) ρ) ≤ 29987 := by
  refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
  · refine Nat.lt_of_le_of_lt ?_ hF
    show 16 * w * ((1 + ((a.length + 31) / 32 + 1) + ((b.length + 31) / 32 + 1)) + 1 + 1) ≤ _
    refine Nat.mul_le_mul_left _ ?_
    have h1 := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right ha 31)
    have h2 := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right hb 31)
    omega
  · have h := pbytesEq_work_le hWin.1 a b ha
    simp only [exprWork, Nat.zero_add]
    exact h

/-- The renamed, lifted initiate arm unfolds (definitionally) to a flat
`letE`/`pair`/`pow8`/`not`/`anyB`/`and`/`pbytesEq` expression. -/
theorem initiateIk_shape {P : SignalPqxdh.Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {Γe : List (Ty (e2eSig ℓ))} {Γ : List (Ty (atomicSig ℓ Pt))} {A B : Ty (e2eSig ℓ)}
    (r : ∀ ⦃t⦄, Var (liftCtx (Pt := Pt)
      (A.prod (B.prod bundleT) :: (e2eMirrorBaseTy S ℓ).prod (keyIndQT S) :: Γe)) t → Var Γ t)
    (nPrins : ℕ) :
    Expr.renameM r (liftE2EExpr (Pt := Pt)
        (bhDrvInitiateIkOkE (P := P) (C := C) (K := K) (decT := decT)
          (encT := encT) nPrins (.fst (.var (.succ .zero))) (.snd (.snd (.var .zero))))) =
      (.letE
        (.pair (.fst (.fst (.var (r (.succ .zero)))))
          (.pair (.fst (.snd (.snd (.var (r .zero)))))
            (.op (O := atomicE2EOps ℓ P C K decT encT)
              (.inr (.inr (.inr (.inr ReductionDsl.AtomicPqxdhOp.pow8))))
              (.fst (.snd (.snd (.var (r .zero))))))))
        (.not (.anyB nPrins (.fst (.var .zero))
          (.and
            (.op (O := atomicE2EOps ℓ P C K decT encT)
              (.inl (.inl (ReductionDsl.AtomicPureOp.pbytesEq 32 32)))
              (.pair
                (.op (O := atomicE2EOps ℓ P C K decT encT)
                  (.inr (.inr (.inr (.inr ReductionDsl.AtomicPqxdhOp.pow8))))
                  (.snd (.var .zero)))
                (.snd (.snd (.var (.succ .zero))))))
            (.not (.op (O := atomicE2EOps ℓ P C K decT encT)
              (.inl (.inl (ReductionDsl.AtomicPureOp.pbytesEq 32 32)))
              (.pair (.snd (.var .zero)) (.fst (.snd (.var (.succ .zero))))))))))) := rfl

/-- **`KEOK` for the `kiQueryOk` initiate arm `bhDrvInitiateIkOkE`.**
Preconditions: every mirror principal key has `≤ min 2¹⁴ Lk` bytes, the bundle `ikB` has
`≤ Lb` bytes, the `pow8` query costs `≤ Bk` on `≤ Lk`-byte and `≤ Bb` on `≤ Lb`-byte arguments (with `Q_dom`),
the loop bound fits, and the `pbytesEq` I/O headroom on `(k, ikB)` fits. -/
theorem bhDrvInitiateIkOkE_keok {cap w : ℕ} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γe : List (Ty (e2eSig ℓ))} {Γ : List (Ty (atomicSig ℓ Pt))} {A B : Ty (e2eSig ℓ)}
    (r : ∀ ⦃t⦄, Var (liftCtx (Pt := Pt)
      (A.prod (B.prod bundleT) :: (e2eMirrorBaseTy S ℓ).prod (keyIndQT S) :: Γe)) t → Var Γ t)
    (nPrins Lk Bk Lb Bb : ℕ) {P : Env Γ → Prop}
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (hK : Fits w nPrins)
    (hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (Lb + 31) / 32 + 5)))
    (hqryB : ∀ x : List UInt8, x.length ≤ Lb →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bb ∧
        Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x)
    (hqryK : ∀ x : List UInt8, x.length ≤ Lk →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bk ∧
        Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x)
    (hP : ∀ ρ, P ρ →
      (∀ x ∈ (ρ.get (r (.succ .zero))).1.1,
        List.length (α := UInt8) x.2 ≤ 2 ^ 14 ∧ List.length (α := UInt8) x.2 ≤ Lk) ∧
      List.length (α := UInt8) (ρ.get (r .zero)).2.2.1 ≤ Lb) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (Expr.renameM r (liftE2EExpr (Pt := Pt)
        (bhDrvInitiateIkOkE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
          (encT := MP.sp.encT) nPrins (.fst (.var (.succ .zero))) (.snd (.snd (.var .zero))))))
      (fun _ _ => True) (nPrins * (Bk + 900000) + (Bb + 840000)) := by
  rw [initiateIk_shape r nPrins]
  refine KindOK.conseq (P := P) (Q := fun _ _ => True)
    (B := (0 + (0 + (0 + Bb + 836800))) + (0 + nPrins * (Bk + 900000))) ?_
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine KEOK.letE (hWin := hWin) (Ba := 0 + (0 + (0 + Bb + 836800))) (Bb := 0 + nPrins * (Bk + 900000))
    (KEOK.pair (hWin := hWin) (Ba := 0) (Bb := 0 + (0 + Bb + 836800))
      (Qa := fun ρ l => l = (ρ.get (r (.succ .zero))).1.1) ?pr
      (KEOK.pair (hWin := hWin) (Ba := 0) (Bb := 0 + Bb + 836800)
        (Qa := fun ρ b => b = (ρ.get (r .zero)).2.2.1)
        (Qb := fun _ y => List.length (α := UInt8) y ≤ 32) ?ik ?pw)) ?body
  case pr =>
    exact KEOK.pure _ (by simp [ExprOps]) (fun _ _ _ => by exact trivial) (fun _ _ _ => rfl)
      (fun _ _ _ => le_rfl)
  case ik =>
    exact KEOK.pure _ (by simp [ExprOps]) (fun _ _ _ => by exact trivial) (fun _ _ _ => rfl)
      (fun _ _ _ => le_rfl)
  case pw =>
    refine KEOK.tabledOp hWin hℓ hcap _ (pow8_isSome MP) rfl _
      (Qa := fun ρ b => b = (ρ.get (r .zero)).2.2.1) (Ba := 0)
      (KEOK.pure _ (by simp [ExprOps]) (fun _ _ _ => by exact trivial) (fun _ _ _ => rfl)
        (fun _ _ _ => le_rfl))
      (fun ρ x hp hx => by
        subst hx
        exact hqryB _ (hP ρ hp).2)
      (fun ρ x y _ _ _ _ _ hsat => ?_)
    have hy0 : 9 * List.length (α := UInt8) y + 1 ≤ 2 ^ 17 :=
      (aEnc_pbytes_length ℓ Pt 32 y).symm.trans_le hsat.2
    have hT := takeK_facts (ℓ := ℓ) hWin (.cons x ρ) y hy0
    exact ⟨hT.1, List.length_take_le _ _, hT.2⟩
  case body =>
    refine HaltedKindSimExprNqAnd.KEOK.not (Qa := fun _ _ => True) ?_ (fun _ _ _ _ => trivial)
    refine KindOK.conseq (P := _) (Q := fun _ _ => True)
      (B := 0 + nPrins * (Bk + 900000)) ?_ (fun _ h => h) (fun _ _ _ h => h) le_rfl
    refine KEOK.anyB_nq (hWin := hWin) nPrins nPrins (Bl := 0) (Bp := Bk + 900000)
      (ElemOK := fun ρ' x =>
        x ∈ ((Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl ρ').get (r (.succ .zero))).1.1)
      rfl hK ?hl ?hp
    case hl =>
      refine KEOK.pure _ (by simp [ExprOps]) (fun _ _ _ => by exact trivial) ?_
        (fun _ _ _ => le_rfl)
      intro ρ' hp _
      rcases ρ' with _ | ⟨⟨l, b, c⟩, ρ⟩
      obtain ⟨-, hl, -, -⟩ := hp
      change l = (ρ.get (r (.succ .zero))).1.1 at hl
      subst hl
      exact ⟨List.length_take_le _ _, fun x hx => List.mem_of_mem_take hx⟩
    case hp =>
      refine KindOK.conseq (Q := fun _ _ => True)
        (B := 0 + Bk + 836800 + 0 + 29987 + 29987) ?_
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
      refine HaltedKindSimExprNqAnd.KEOK.and (hWin := hWin) (Qa := fun _ _ => True) (Qb := fun _ _ => True) ?e1 ?e2
        (fun _ _ _ _ _ _ => trivial)
      case e1 =>
        refine KEOK.op_nq _ (pbytesEq_none MP) rfl
          (KEOK.pair (hWin := hWin) (Ba := 0 + Bk + 836800) (Bb := 0)
            (Qa := fun _ y => List.length (α := UInt8) y ≤ 32)
            (Qb := fun _ y => List.length (α := UInt8) y ≤ 32) ?pw2 ?c2) ?op1
        case pw2 =>
          refine KEOK.tabledOp hWin hℓ hcap _ (pow8_isSome MP) rfl (.snd (.var .zero))
            (Qa := fun ρ b => List.length (α := UInt8) b ≤ Lk) (Ba := 0)
            (KEOK.pure _ ?hpu ?hft ?_ ?hdy)
            (fun ρ x hp hx => hqryK _ hx)
            (fun ρ x y _ _ _ _ _ hsat => ?_)
          · simp [ExprOps]
          · intro _ _ _; exact trivial
          · intro ρ' hp _
            rcases ρ' with _ | ⟨e, _ | ⟨⟨l, b, c⟩, ρ⟩⟩
            exact ((hP ρ hp.1.1).1 e hp.2).2
          · intro _ _ _; exact Nat.le_refl _
          · have hy0 : 9 * List.length (α := UInt8) y + 1 ≤ 2 ^ 17 :=
              (aEnc_pbytes_length ℓ Pt 32 y).symm.trans_le hsat.2
            have hT := takeK_facts (ℓ := ℓ) hWin (.cons x ρ) y hy0
            exact ⟨hT.1, List.length_take_le _ _, hT.2⟩
        case c2 =>
          refine KEOK.pure _ (by simp [ExprOps]) (fun _ _ _ => by exact trivial) ?_
            (fun _ _ _ => le_rfl)
          intro ρ' hp _
          rcases ρ' with _ | ⟨e, _ | ⟨⟨l, b, c⟩, ρ⟩⟩
          exact hp.1.2.2.2
        case op1 =>
          intro ρ x _ _ hx _
          obtain ⟨x1, x2⟩ := x
          have hF : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (32 + 31) / 32 + 5)) :=
            fits_of_lt64 hWin (lt_of_le_of_lt (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left 16 hWin.2)) (by norm_num))
          have hE := eqOp_facts (ℓ := ℓ) hWin ρ x1 x2 32 (hx.1.trans (by norm_num)) hx.2 hF
          exact ⟨hE.1, trivial, hE.2⟩
      case e2 =>
        refine HaltedKindSimExprNqAnd.KEOK.not (Qa := fun _ _ => True)
          (KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) ?_ (fun _ _ _ => trivial) ?_)
          (fun _ _ _ _ => trivial)
        · intro ρ' hp _
          rcases ρ' with _ | ⟨e, _ | ⟨⟨l, b, c⟩, ρ⟩⟩
          obtain ⟨⟨hPρ, -, hb, -⟩, he⟩ := hp
          change b = (ρ.get (r .zero)).2.2.1 at hb
          subst hb
          replace he := ((hP ρ hPρ).1 e he).1
          exact ⟨⟨trivial, trivial⟩, (eqOp_facts (ℓ := ℓ) hWin ρ e.2 _ Lb he
            ((hP ρ hPρ).2) hFop).1.2⟩
        · intro ρ' hp _
          rcases ρ' with _ | ⟨e, _ | ⟨⟨l, b, c⟩, ρ⟩⟩
          obtain ⟨⟨hPρ, -, hb, -⟩, he⟩ := hp
          change b = (ρ.get (r .zero)).2.2.1 at hb
          subst hb
          replace he := ((hP ρ hPρ).1 e he).1
          have h := pbytesEq_work_le hWin.1 e.2 (ρ.get (r .zero)).2.2.1 he
          show exprWork (rkPureOpW ℓ Pt w)
            (Expr.op (O := atomicPureOps ℓ Pt) (ReductionDsl.AtomicPureOp.pbytesEq 32 32)
              (.pair (.snd (.var .zero)) (.fst (.snd (.var (.succ .zero)))))) _ ≤ _
          simp only [exprWork, Nat.zero_add]
          exact h

end S_SimExprInitiateIk

/-! ### 66Witness -/

/-- Concrete `ModelPrimArgs`: the canonical CLI-adapter base `adapterBaseMP ℓ`. -/
noncomputable abbrev mp66 (ℓ : ℕ) : ModelPrimArgs ℓ X25519Pt := adapterBaseMP ℓ

/-- Concrete query code: the tight `2 ^ 17`-cap `compKindQueryCode17`. -/
noncomputable abbrev qc66 (S : Setup) (ℓ w : ℕ) (hWin : RAMWordWindow w) :
    QueryCode (compKindIface S ℓ X25519Pt (mp66 ℓ) w (hwPos hWin)) :=
  compKindQueryCode17 S ℓ X25519Pt (mp66 ℓ) w (hwPos hWin) (hwFour hWin)

/-- Concrete query-domain predicate (`True`). -/
abbrev qdom66 (S : Setup) (ℓ w : ℕ) (hWin : RAMWordWindow w) :
    ∀ g : (compKindIface S ℓ X25519Pt (mp66 ℓ) w (hwPos hWin)).Tag,
      ((compKindIface S ℓ X25519Pt (mp66 ℓ) w (hwPos hWin)).dom g).denote → Prop :=
  fun _ _ => True

/-- A `.pow8` query on a byte list `x` encodes in `≤ 9 * |x| + 15` bits. -/
theorem pow8_enc_len {S : Setup} {ℓ : ℕ} {Pt : Type} [MainSecurity.BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (x : List UInt8) :
    (MainSecurity.BitCodec.encode (⟨.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩), x⟩ :
      Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
        ((compKindIface S ℓ Pt MP w hw).dom g').denote)).length ≤ 9 * x.length + 15 := by
  change (false :: false :: (MainSecurity.BitCodec.encode (3 : ℕ) ++ MainSecurity.BitCodec.encode x)).length ≤ _
  have h3 : (MainSecurity.BitCodec.encode (3 : ℕ)).length ≤ 12 :=
    (Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length_le 3).trans (by
      show 2 * ReductionDsl.bits 3 + 2 ≤ 12; decide)
  rw [List.length_cons, List.length_cons, List.length_append,
    Computational.Proofs.WordRAM.Native.PqLay.bytes_encode_length x]
  omega

section S_InitFinDesSer

open _root_.ReductionDsl (keyIndQT)

section H8

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
private theorem e2eFactors_mono_qTotal_local
    {b₁ b₂ : QueryBudget} (hb : b₁.q_total ≤ b₂.q_total) (qInst : ℕ) :
    e2ePerStepWeightedFactor S b₁ qStart qInst qep ℓ ≤
      e2ePerStepWeightedFactor S b₂ qStart qInst qep ℓ ∧
    2 ^ 13 * min qStart (min b₁.q_total S.N_send_tot) * e2eFreshScanInnerFactor S b₁ ≤
      2 ^ 13 * min qStart (min b₂.q_total S.N_send_tot) * e2eFreshScanInnerFactor S b₂ := by
  have hId : min b₁.q_total S.N_id ≤ min b₂.q_total S.N_id :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hb, Nat.min_le_right _ _⟩
  have hSpk : min b₁.q_total S.N_spk_tot ≤ min b₂.q_total S.N_spk_tot :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hb, Nat.min_le_right _ _⟩
  have hOpk : min b₁.q_total S.N_opk_tot ≤ min b₂.q_total S.N_opk_tot :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hb, Nat.min_le_right _ _⟩
  have hSend : min b₁.q_total S.N_send_tot ≤ min b₂.q_total S.N_send_tot :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hb, Nat.min_le_right _ _⟩
  have hRecv : min b₁.q_total S.N_recv_tot ≤ min b₂.q_total S.N_recv_tot :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hb, Nat.min_le_right _ _⟩
  have hInst : min qStart (min b₁.q_total S.N_send_tot) ≤
      min qStart (min b₂.q_total S.N_send_tot) :=
    Nat.le_min.mpr ⟨Nat.min_le_left _ _, (Nat.min_le_right _ _).trans hSend⟩
  refine ⟨?_, Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 13) hInst) ?_⟩
  · dsimp only [e2ePerStepWeightedFactor]; omega
  · dsimp only [e2eFreshScanInnerFactor]; omega

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
private theorem kindRedHalted_step_and_tot1_le
    {TrackInv : ℕ → KemFailSessionTrack MP.sP.C.F Bytes → Prop}
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt MP.P MP.sP.C MP.sP.K MP.sP.decT MP.sP.encT
      TrackInv) :
    let b_on := onlineClampedBudget b
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let R0 := kindRedHalted (mkKindSubprogramsHaltedClamped smStep b_on) b_on qStart qInst qep
    (qTot + 1) * R0.handle.cost ≤ c ∧ R0.totalCost (qTot + 1) ≤ 2 * c := by
  intro b_on qDR qInst qTot c R0
  have hEnd := mkKindSubprogramsHaltedClamped_endpointCost_le smStep b_on qStart qInst qep
  have hStep := mkKindSubprogramsHaltedClamped_stepCost_le smStep b_on qStart qInst qep
  have hHand := kindHandleHalted_cost_le (mkKindSubprogramsHaltedClamped smStep b_on)
    b_on qStart qInst qep
  have hLeaf := kindRedHalted_totalCost_le_leaf (mkKindSubprogramsHaltedClamped smStep b_on)
    b_on qStart qInst qep (qTot + 1)
  set W_on := e2ePerStepWeightedFactor S b_on qStart qInst qep ℓ
  set F_on := 2 ^ 13 * min qStart (min b_on.q_total S.N_send_tot) * e2eFreshScanInnerFactor S b_on
  have hW1_on : 2 ^ 10 * W_on ≤ 2 ^ 10 * (qTot + 1) * W_on := by
    have : 1 * (2 ^ 10 * W_on) ≤ (qTot + 1) * (2 ^ 10 * W_on) := Nat.mul_le_mul_right _ (by omega)
    linarith
  have hStepMul_on : (qTot + 1) *
      haltedKindStepCost (mkKindSubprogramsHaltedClamped smStep b_on)
        b_on qStart qInst qep ≤ 2 ^ 10 * (qTot + 1) * W_on := by
    calc (qTot + 1) * _
        ≤ (qTot + 1) * (2 ^ 10 * W_on) := Nat.mul_le_mul_left (qTot + 1) hStep
      _ = 2 ^ 10 * (qTot + 1) * W_on := by ring
  have hHandMul : (qTot + 1) * R0.handle.cost ≤
      (qTot + 1) * haltedKindStepCost (mkKindSubprogramsHaltedClamped smStep b_on)
        b_on qStart qInst qep :=
    Nat.mul_le_mul_left (qTot + 1) (by dsimp only [R0, kindRedHalted]; omega)
  have hSplit :
      (qTot + 1) * R0.handle.cost ≤ bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ ∧
      R0.totalCost (qTot + 1) ≤ 2 * bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ := by
    have hcEq : bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ =
        2 ^ 11 * (qTot + 1) * W_on + F_on := rfl
    exact ⟨by linarith, by linarith⟩
  have hUnsplit :
      (qTot + 1) * R0.handle.cost ≤ bhE2ECostBudget S b qStart qDR qInst qep ℓ ∧
      R0.totalCost (qTot + 1) ≤ 2 * bhE2ECostBudget S b qStart qDR qInst qep ℓ := by
    obtain ⟨hW, hF⟩ := e2eFactors_mono_qTotal_local S ℓ qep qStart (onlineClampedBudget_q_total_le b) qInst
    set W := e2ePerStepWeightedFactor S b qStart qInst qep ℓ
    set F := 2 ^ 13 * min qStart (min b.q_total S.N_send_tot) * e2eFreshScanInnerFactor S b
    have hF' : F_on ≤ F := hF
    have hcEq : bhE2ECostBudget S b qStart qDR qInst qep ℓ = 2 ^ 10 * (qTot + 1) * W + F := rfl
    have hWmul : 2 ^ 10 * (qTot + 1) * W_on ≤ 2 ^ 10 * (qTot + 1) * W :=
      Nat.mul_le_mul_left _ hW
    exact ⟨by linarith, by linarith⟩
  have hcMin : c = min (bhE2ECostBudget S b qStart qDR qInst qep ℓ)
      (bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ) := rfl
  rw [hcMin]
  exact ⟨Nat.le_min.mpr ⟨hUnsplit.1, hSplit.1⟩, by omega⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- `Rk.init.cost ≤ 60` (`initKindC` + pair wrapper has no parameter-dependent expressions). -/
private theorem rk_init_cost_le :
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).init.cost ≤ 60 := by
  obtain ⟨hI, -, -⟩ := haltedPureKindRedSat_phases_eq_lowerKindC S ℓ (mpArgsOfBundle MP) qep w
    hWin b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
  have hEq : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).init.cost =
      (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.lowerKindC
        S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
        (.bind initKindC (.ret (.pair .unit (.pair (.var .zero) .nil))))).cost :=
    congrArg Comp.cost hI
  rw [hEq, lowerKindC_bind, lowerKindC_ret, initKindC, lowerKindC_bind,
    lowerKindC_sample_pure S ℓ _ w _ _ .unit (by simp [ExprOps]), lowerKindC_ret,
    lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps, emptyDrvStateAtomicE]),
    lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps])]
  simp only [Comp.cost, pureifyExpr, exprUnInl_cost, emptyDrvStateAtomicE, Expr.cost]
  have hsmp : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).smp.sCost
      UniformSamplerTag.bool = 1 := rfl
  rw [hsmp]
  dsimp only [Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl, Expr.cost]
  norm_num

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- `(qTot + 1) * R_orig.handle.cost ≤ c`, `(qTot + 1) * Rk.handle.cost ≤ 244 * c`,
`Rk.finish.cost ≤ 244 * c`, and `R_orig.finish.cost ≤ c` across all `qTot : ℕ`. -/
private theorem rk_and_orig_step_fin_costs_le :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := kindQTot b qStart qs
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst).kindRed
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    (qTot + 1) * R_orig.handle.cost ≤ c ∧
    (qTot + 1) * Rk.handle.cost ≤ 244 * c ∧
    Rk.finish.cost ≤ 244 * c ∧
    R_orig.finish.cost ≤ c := by
  intro qDR qInst qTot c R_orig Rk
  have h01 : (qTot + 1) * R_orig.handle.cost ≤ c ∧ R_orig.totalCost (qTot + 1) ≤ 2 * c :=
    kindRedHalted_step_and_tot1_le S ℓ MP qep b qStart qs _
  have hRkTot1 : Rk.totalCost (qTot + 1) ≤ 122 * (2 * c) := by
    change (CompGameDesSer.withCodecSat w _).totalCost (qTot + 1) ≤ 122 * (2 * c)
    rw [withCodecSat_totalCost]
    exact pureKindRedOf_totalCost_le S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) R_orig h01.2
  have hdsl1 : Rk.init.cost + (qTot + 1) * Rk.handle.cost + Rk.finish.cost ≤ 122 * (2 * c) :=
    (dsl_phase_cost_le_totalCost Rk (qTot + 1)).trans hRkTot1
  have h244 : 122 * (2 * c) = 244 * c := by ring
  rw [h244] at hdsl1
  have hUn : R_orig.init.cost + qTot * R_orig.handle.cost + R_orig.finish.cost ≤ c :=
    (dsl_phase_cost_le_totalCost R_orig qTot).trans
      (redsHalted_kindRed_totalCost_le_min (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep
        MP.sP.decT MP.sP.encT b qStart qs)
  exact ⟨h01.1,
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans hdsl1,
    (Nat.le_add_left _ _).trans hdsl1,
    (Nat.le_add_left _ _).trans hUn⟩

private theorem kind_heap_ceiling_arith
    (w nIO ℓ qTot c iCost hCost fCost origH origF : ℕ)
    (hw192 : w ≤ 192)
    (hn28 : 276824064 ≤ nIO)
    (hℓ28 : 18 * ℓ + 268435456 ≤ nIO)
    (hi : iCost ≤ 60)
    (horigH : (qTot + 1) * origH ≤ c)
    (hh : (qTot + 1) * hCost ≤ 244 * c)
    (hf : fCost ≤ 244 * c)
    (horigF : origF ≤ c) :
    let Δ := (w + 25) + (215 * nIO + w + 2200) + 35 * (iCost + hCost) +
      50000000 + (51000 * origH + 285 * (nIO + 1))
    let finBud := (w + 90) + (35 * fCost + (250 * origF + 50000000))
    let HB := nIO + 756000016
    let tSS := 64 * (18 * ℓ + 67108864) + 38000
    let mr := 65536 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
    HB + (qTot + 2) * Δ + tSS ≤ 2 * mr + nIO + 2 ∧
    HB + 2 * max ((qTot + 1) * Δ) finBud + 23 ≤ 2 * mr + nIO + 2 := by
  intro Δ finBud HB tSS mr
  have hrest : (w + 25) + (215 * nIO + w + 2200) + 35 * iCost + 50000000 + 285 * (nIO + 1) ≤
      501 * (nIO + 1) := by linarith
  have hΔ_le : Δ ≤ 35 * hCost + 51000 * origH + 501 * (nIO + 1) := by
    dsimp only [Δ]; linarith
  have hq1_Δ : (qTot + 1) * Δ ≤ 59540 * c + 501 * ((qTot + 1) * (nIO + 1)) := by
    have hm := Nat.mul_le_mul_left (qTot + 1) hΔ_le
    have e1 : (qTot + 1) * (35 * hCost + 51000 * origH + 501 * (nIO + 1)) =
        35 * ((qTot + 1) * hCost) + 51000 * ((qTot + 1) * origH) +
          501 * ((qTot + 1) * (nIO + 1)) := by ring
    rw [e1] at hm
    linarith
  have hq2_le : (qTot + 2) * Δ ≤ 2 * ((qTot + 1) * Δ) := by
    have hq2 : qTot + 2 ≤ 2 * (qTot + 1) := by linarith
    calc (qTot + 2) * Δ ≤ (2 * (qTot + 1)) * Δ := Nat.mul_le_mul_right Δ hq2
      _ = 2 * ((qTot + 1) * Δ) := by ring
  have hfin_le : finBud ≤ 8790 * c + (nIO + 1) := by
    dsimp only [finBud]; linarith
  have hmax_le : max ((qTot + 1) * Δ) finBud ≤
      59540 * c + 501 * ((qTot + 1) * (nIO + 1)) := by
    have hn1 : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact max_le hq1_Δ (by linarith)
  have htSS_le : HB + tSS ≤ 69 * ((qTot + 1) * (nIO + 1)) := by
    have hn1 : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only [HB, tSS]; linarith
  have hHB : HB ≤ 4 * ((qTot + 1) * (nIO + 1)) := by
    have hn1 : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only [HB]; linarith
  dsimp only [mr]
  exact ⟨by linarith, by linarith⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- Combined heap-address ceiling `≤ S_R` for `init`/`step` (`Hmax + compNatTSS`) and `finish`
(`compNatHB + 2 * max ((qTot + 1) * kindΔ) (tDF + tBF) + compNatTSF`). -/
theorem kind_heap_ceilings_le_sR :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := kindQTot b qStart qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let Δ := kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
    Hmax (compNatHB nIO) Δ qTot + compNatTSS ℓ ≤ S_R ∧
    compNatHB nIO + 2 * max ((qTot + 1) * Δ)
        (compNatTDF w + (35 * Rk.finish.cost + rc.fin.xMax)) + compNatTSF ≤ S_R := by
  intro nIO qDR qInst qTot Rk rc Δ S_R
  have hn28 : 276824064 ≤ nIO := by
    have h := two_pow_28_le_sessionIOBound ℓ qep n
    have h28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
    change 2 ^ 28 + 2 ^ 23 ≤ nIO at h
    omega
  have hℓ28 : 18 * ℓ + 268435456 ≤ nIO := by
    have h := eighteen_ell_add_28_le_sessionIOBound ℓ qep n
    have h28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
    change 18 * ℓ + 2 ^ 28 ≤ nIO at h
    omega
  have hi := rk_init_cost_le S ℓ MP qep w hWin b qStart qs
  obtain ⟨horigH, hh, hf, horigF⟩ := rk_and_orig_step_fin_costs_le S ℓ MP qep w hWin b qStart qs
  obtain ⟨h1, h2⟩ := kind_heap_ceiling_arith w nIO ℓ qTot
    (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)
    Rk.init.cost Rk.handle.cost Rk.finish.cost
    (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst).kindRed.handle.cost
    (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst).kindRed.finish.cost
    hWin.2 hn28 hℓ28 hi horigH hh hf horigF
  have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  have hmrEq : modelRAMTime S ℓ qep b qStart qs nIO =
      65536 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ +
        1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
    dsimp only [modelRAMTime, ramTime, ramTimeK, ramQueryIOK, ramTime0, qTot, kindQTot, qDR]
  have hΔEq : Δ = (w + 25) + (215 * nIO + w + 2200) + 35 * (Rk.init.cost + Rk.handle.cost) +
      50000000 + (51000 * (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
        b qStart qDR qInst).kindRed.handle.cost + 285 * (nIO + 1)) := rfl
  have hfinEq : rc.fin.xMax = 250 * (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep
      MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed.finish.cost + 50000000 := rfl
  have hmrLe : 2 * (65536 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ +
        1024 * ((qTot + 1) * (nIO + 1)) + 1024) + nIO + 2 ≤ S_R := by
    rw [← hmrEq]
    exact Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) _) _
  refine ⟨?_, ?_⟩
  · change (nIO + 756000016) + (qTot + 2) * Δ + (64 * (18 * ℓ + 2 ^ 26) + 38000) ≤ S_R
    rw [h26, hΔEq]
    exact h1.trans hmrLe
  · change (nIO + 756000016) + 2 * max ((qTot + 1) * Δ)
        ((w + 90) + (35 * Rk.finish.cost + rc.fin.xMax)) + 23 ≤ S_R
    rw [hΔEq, hfinEq]
    exact h2.trans hmrLe

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- `NatWidthOK` for the `step` phase at `Δ := kindΔ`, `qFuel := kindQTot`, `tS := compNatTSS ℓ`. -/
theorem kindNatWidthOK_step
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    NatWidthOK w (compNatHB (sessionIOBound ℓ qep n))
      (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs)
      (kindQTot b qStart qs) (compNatTSS ℓ) := by
  obtain ⟨-, hFitsSR, -⟩ := compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW
  exact ⟨hwPos hWin,
    fits_mono (kind_heap_ceilings_le_sR S ℓ MP qep w n hWin b qStart qs twoOps qcs).1 hFitsSR⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- `NatWidthOK` for the `init` phase at `Δ := kindΔ`, `qFuel := kindQTot`, `tS := compNatTSI`. -/
theorem kindNatWidthOK_init
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    NatWidthOK w (compNatHB (sessionIOBound ℓ qep n))
      (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs)
      (kindQTot b qStart qs) compNatTSI := by
  obtain ⟨hw0, hFitsStep⟩ := kindNatWidthOK_step S ℓ MP qep w n hWin b qStart qs twoOps qcs hW
  have htS : compNatTSI ≤ compNatTSS ℓ := by
    dsimp only [compNatTSI, compNatTSS]; omega
  exact ⟨hw0, fits_mono (Nat.add_le_add_left htS _) hFitsStep⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- Flexible-`Δ` `Fits w` bound for `compFinish_dsFin_flex` at `Δ_loop := kindΔ`. -/
theorem kindFin_fits_w
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    Fits w (compNatHB nIO +
      2 * max ((kindQTot b qStart qs + 1) * kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs)
        (compNatTDF w + (35 * Rk.finish.cost + rc.fin.xMax)) + compNatTSF) := by
  intro nIO qDR qInst Rk rc
  obtain ⟨-, hFitsSR, -⟩ := compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW
  exact fits_mono (kind_heap_ceilings_le_sR S ℓ MP qep w n hWin b qStart qs twoOps qcs).2 hFitsSR

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- Compiled body-length equalities `(compileComp w E EC Rk.{init,finish} ...).length = compLen ...`
at `E := compFullEMF …`, `EC := concreteExtCodeC (compKindSampCode …) qcs.qc`. -/
theorem kind_init_fin_body_lengths
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    (∀ offs dst o, (compileComp w E EC Rk.init offs dst o).length = compLen E EC Rk.init) ∧
    (∀ offs dst o, (compileComp w E EC Rk.finish offs dst o).length = compLen E EC Rk.finish) := by
  intro qDR qInst Rk E EC
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have extraTbl_ok := extraTblOfTwoOps_ok twoOps
  have hExtOn := compFullEMF_extOKOn_cap ℓ Pt w 35 hWin.1 (by decide) RAMMacros.none
    (extraTblOfTwoOps twoOps) extraTbl_ok.1 extraTbl_ok.2
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt)
    (I := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcs.A hWin.1 rfl
  have hOps := haltedPureKindRedSat_opSize_le_cap S ℓ (mpArgsOfBundle MP) qep w
    (sessionIOBound ℓ qep n) hWin b qStart qs hW
  have hU := haltedPureKindRedSat_queriesIn_active S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
    qDR qInst
  have hGen := gen_of_concreteOn_ops E (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    qcs.qc e2eActiveTag Rk hExtOn hSampOK qcs.qc_ok hOps hU (le_refl 35) hwB
  obtain ⟨XI, hXI, -⟩ := kindNatRC_xb_init S ℓ MP qep w n hWin b qStart qs twoOps qcs
  obtain ⟨XF0, hXF0, -⟩ := kindNatRC_xb_finish_all S ℓ MP qep w n hWin b qStart qs twoOps qcs
  exact ⟨(hGen.init hXI).1, (hGen.finish hXF0).1⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **H8a (`KindInitDesSerOK`)**: `phases_sim` init `DesSerOK` conjunct at `rc := kindNatRC`,
generic in `qcs`. -/
theorem kindInit_desSerOK
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    KindInitDesSerOK S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  unfold KindInitDesSerOK kindInvN
  dsimp only
  rw [sEnc_eq_aEnc ℓ Pt]
  have hLay := (compNat_layoutOK_kind S ℓ (mpArgsOfBundle MP) qep w n hWin b qStart qs hW
    twoOps qcs).1
  have hlBI := (kind_init_fin_body_lengths S ℓ MP qep w n hWin b qStart qs twoOps qcs hW).1
  exact compInit_dsInit
    (I := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    (hwPos hWin) RAMMacros.none
    (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n)) 3
    (compReq (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).init)
    (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (kindQTot b qStart qs) kindXI
    (compLen (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).init)
    (35 * (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).init.cost +
      (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).init.xMax)
    (compNatTDI w) compNatTSI _ (hlBI _ _ _)
    (kindWire S ℓ Pt).cIn (kindWire S ℓ Pt).cAIn rfl rfl
    (kindNatWidthOK_init S ℓ MP qep w n hWin b qStart qs twoOps qcs hW)
    hLay
    (kindΔ_init_le S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    le_rfl le_rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **H8b (`KindFinDesSerOKG`)**: `phases_sim` finish `DesSerOKG` conjunct at `rc := kindNatRC`,
generic in `qcs`. -/
theorem kindFin_desSerOKG
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    KindFinDesSerOKG S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  unfold KindFinDesSerOKG
  dsimp only
  intro m snap s bOut hm hinv _hR
  unfold kindInvN at hinv
  rw [sEnc_eq_aEnc ℓ Pt] at hinv ⊢
  obtain ⟨hFitsIO, -, -⟩ := compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW
  have hLay := (compNat_layoutOK_kind S ℓ (mpArgsOfBundle MP) qep w n hWin b qStart qs hW
    twoOps qcs).2.2
  have hlBF := (kind_init_fin_body_lengths S ℓ MP qep w n hWin b qStart qs twoOps qcs hW).2
  have hlen1 : ((nativeWire false).encode bOut).length ≤ sessionIOBound ℓ qep n := by
    have hb1 : ((nativeWire false).encode bOut).length ≤ 1 := by cases bOut <;> rfl
    exact hb1.trans ((by decide : 1 ≤ 512).trans (five12_le_sessionIOBound ℓ qep n))
  exact compFinish_dsFin_flex
    (I := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    (hwPos hWin) RAMMacros.none qcs.A
    (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n)) 3
    (compReq (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).finish)
    (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (kindQTot b qStart qs)
    (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).fin.xMax
    (compLen (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).finish)
    (35 * (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).finish.cost +
      (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).fin.xMax)
    (compNatTDF w) compNatTSF _ (hlBF _ _ _)
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).finish
    hm
    (kindFin_fits_w S ℓ MP qep w n hWin b qStart qs twoOps qcs hW)
    hLay (by dsimp only [compNatTDF]; omega) le_rfl hinv
    (compNat_inOK (hwPos hWin) hFitsIO hlen1)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
/-- **`hQki` for `HaltedKindArmShp.kindHandleShpNF`** at P6's
`Qh := fun q => ∃ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO ∧ (e2eTargetGameCodecSat S ℓ Pt w).qenc t = q`
(matches `kindHandleShpNF`'s `hQki` parameter verbatim). -/
theorem hQki_e2eTargetGameCodecSat (nIO : ℕ) :
    ∀ kq : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote,
      (∃ t : (BhG S ℓ).Domain,
        (BitCodec.encode t).length ≤ nIO ∧
        (e2eTargetGameCodecSat S ℓ Pt w).qenc t = Sum.inl (Sum.inl kq)) →
      (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) kq)).length ≤ nIO := by
  rintro kq ⟨t, htLen, htEq⟩
  rcases t with (kq₀ | ctl₀) | ⟨idx₀, sq₀⟩
  · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec,
      _root_.ReductionDsl.e2eGameCodec] at htEq
    injection htEq with h1
    injection h1 with h2
    subst h2
    rw [Computational.Proofs.E2E.Dsl.KindRedHalted.keyIndQdec_keyIndQenc]
    change (false :: false :: BitCodec.encode kq₀).length ≤ nIO at htLen
    simp only [List.length_cons] at htLen
    omega
  · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec,
      _root_.ReductionDsl.e2eGameCodec] at htEq
    injection htEq with h1
    cases h1
  · dsimp only [e2eTargetGameCodecSat] at htEq
    cases htEq

end H8

end S_InitFinDesSer

section S_HandleBridge

variable {Pt : Type} [BitCodec Pt]

/-- `Rk.handle` is the lowered source handle. -/
theorem haltedPureKindRedSat_handle_eq (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w : ℕ) (hWin : RAMWordWindow w) (b : QueryBudget) (qStart qDR qInst : ℕ) :
    (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).handle =
      lowerKindC S ℓ MP w (hwPos hWin)
        (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).kindRed.handle :=
  (haltedPureKindRedSat_phases_eq_lowerKindC S ℓ MP qep w hWin b qStart qDR qInst).2.1

/-- **Bridge (NF)**: a `KSuppNF` triple on the source `kindRed` handle gives the
`gsupp`/`wireEval` form on `Rk.handle`. -/
theorem haltedPureKindRedSat_handle_gsupp_of_KSuppNF (S : Setup) (ℓ : ℕ)
    (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w) (b : QueryBudget)
    (qStart qDR qInst : ℕ) {A : AnsPred (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {P : Env _ → Prop} {R : Env _ → _ → Prop}
    (h : KSuppNF S ℓ MP w (hwPos hWin) A P
      (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b qStart qDR qInst).kindRed.handle R) :
    ∀ ρ, P ρ → ∀ v ∈ gsupp (compKindIface S ℓ Pt MP w (hwPos hWin)) A
      (wireEval (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).handle ρ), R ρ v :=
  h

end S_HandleBridge

section S_StepShpPre

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}

private theorem get_cons_zero' {S0 : _root_.ReductionDsl.Sig} {Γ : List (Ty S0)} {t : Ty S0}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem get_cons_succ' {S0 : _root_.ReductionDsl.Sig} {Γ : List (Ty S0)} {t u : Ty S0}
    (x : u.denote) (ρ : Env Γ) (v : _root_.ReductionDsl.Var Γ t) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

/-- The step-bound side condition for `k = qTot - (m + 1)`. -/
theorem stepK_succ_le {qTot : ℕ} (m : ℕ) (hq : qTot ≤ 2 ^ 144) : qTot - (m + 1) + 1 ≤ 2 ^ 144 := by
  omega

/-- The tracker post at step bound `k` (`HaltedKindStepShpGlue.trackE_armShp`). -/
@[expose] def shpRT (k : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))} :
    Env (trkCtx S ℓ Pt Γ') → (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt).denote →
      Prop :=
  fun _ sh => Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k) sh ∧ ShTrackWF ℓ sh

/-- **(S1)** The arm pre `ArmShpIn k` of the active `gs` and the tracker `sh`, from `StepArmPre`
(the `gs` half from `hGs`, the `sh` half from the tracker post `RT`). -/
theorem stepShp_armIn {Γ' : List (Ty (atomicSig ℓ Pt))} (k : ℕ) (b : QueryBudget) (qSt : ℕ)
    (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (hGs : ∀ ρ4 : Env (armCtx S ℓ Pt Γ'), StepArmPre (MP := MP) P (shpRT k) b qSt ρ4 →
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl ρ4)).1 ∧ GsWFW k (envHd (envTl ρ4)).1) :
    ∀ ρ4 : Env (armCtx S ℓ Pt Γ'), StepArmPre (MP := MP) P (shpRT k) b qSt ρ4 →
      ArmShpIn ℓ k (envHd (envTl ρ4)).1 (envHd ρ4) :=
  fun ρ4 h => ⟨hGs ρ4 h, h.2⟩

section Arms

variable (hWin : RAMWordWindow w)

/-- **(S2)** The `hTr` argument of `stepGenC_KSuppNF_of_arms` from `TrArmShp`. -/
theorem stepShp_hTr {Γ' : List (Ty (atomicSig ℓ Pt))} (k : ℕ) (hk : k + 1 ≤ 2 ^ 144)
    (b : QueryBudget) (qSt qI qep : ℕ) (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (hT : TrArmShp S ℓ Pt MP w hWin (2 ^ 17))
    (RT : Env (trkCtx S ℓ Pt Γ') →
      (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt).denote → Prop)
    (hIn : ∀ ρ4 : Env (armCtx S ℓ Pt Γ'), StepArmPre (MP := MP) P RT b qSt ρ4 →
      ArmShpIn ℓ k (envHd (envTl ρ4)).1 (envHd ρ4)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
      (fun ρ5 => StepArmPre (MP := MP) P RT b qSt (envTl ρ5) ∧
        (tagE (MP := MP) Γ').eval (envTl ρ5) = .inl (envHd ρ5))
      ((stOps ℓ MP).trArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qI (min qep (qI + 4))
        (.fst .v2) .v1 .v0)
      (fun _ y => ArmShpPost ℓ k y) :=
  hT k qI (min qep (qI + 4)) le_rfl hk _ _ _ _ _ (KESuppNF.of_qFree rfl fun ρ h => by
    match ρ, h with
    | .cons _ (.cons sh (.cons act ρ)), ⟨h4, _⟩ =>
      have h := hIn (.cons sh (.cons act ρ)) h4
      dsimp only [envHd_cons, envTl_cons] at h
      dsimp only [Expr.eval, Expr.v1, Expr.v2, get_cons_zero', get_cons_succ']
      exact h)

/-- **(S3)** The `hCh` argument of `stepGenC_KSuppNF_of_arms` from `ChArmShp`. -/
theorem stepShp_hCh {Γ' : List (Ty (atomicSig ℓ Pt))} (k : ℕ) (hk : k + 1 ≤ 2 ^ 144)
    (b : QueryBudget) (qSt qI qep : ℕ) (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (hC : ChArmShp S ℓ Pt MP w hWin (2 ^ 17))
    (RT : Env (trkCtx S ℓ Pt Γ') →
      (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt).denote → Prop)
    (hIn : ∀ ρ4 : Env (armCtx S ℓ Pt Γ'), StepArmPre (MP := MP) P RT b qSt ρ4 →
      ArmShpIn ℓ k (envHd (envTl ρ4)).1 (envHd ρ4)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
      (fun ρ6 => (StepArmPre (MP := MP) P RT b qSt (envTl (envTl ρ6)) ∧
          (tagE (MP := MP) Γ').eval (envTl (envTl ρ6)) = .inr (envHd (envTl ρ6))) ∧
        envHd (envTl ρ6) = .inl (envHd ρ6))
      ((stOps ℓ MP).chArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qI (min qep (qI + 4))
        (.fst .v3) .v2 .v0)
      (fun _ y => ArmShpPost ℓ k y) :=
  hC k qI (min qep (qI + 4)) le_rfl hk _ _ _ _ _ (KESuppNF.of_qFree rfl fun ρ h => by
    match ρ, h with
    | .cons _ (.cons _ (.cons sh (.cons act ρ))), ⟨⟨h4, _⟩, _⟩ =>
      have h := hIn (.cons sh (.cons act ρ)) h4
      dsimp only [envHd_cons, envTl_cons] at h
      dsimp only [Expr.eval, Expr.v2, Expr.v3, get_cons_zero', get_cons_succ']
      exact h)

/-- **(S4)** The `hTail` argument of `stepGenC_KSuppNF_of_arms` from `RecvTailShp`. -/
theorem stepShp_hTail {Γ' : List (Ty (atomicSig ℓ Pt))} (k : ℕ) (hk : k + 1 ≤ 2 ^ 144)
    (b : QueryBudget) (qSt qI qep : ℕ) (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (hR : RecvTailShp S ℓ Pt MP w hWin (2 ^ 17))
    (RT : Env (trkCtx S ℓ Pt Γ') →
      (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt).denote → Prop)
    (hIn : ∀ ρ4 : Env (armCtx S ℓ Pt Γ'), StepArmPre (MP := MP) P RT b qSt ρ4 →
      ArmShpIn ℓ k (envHd (envTl ρ4)).1 (envHd ρ4)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
      (fun ρ6 => (StepArmPre (MP := MP) P RT b qSt (envTl (envTl ρ6)) ∧
          (tagE (MP := MP) Γ').eval (envTl (envTl ρ6)) = .inr (envHd (envTl ρ6))) ∧
        envHd (envTl ρ6) = .inr (envHd ρ6))
      ((stOps ℓ MP).recvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl qI (min qep (qI + 4))
        (.fst .v3) .v2 .v0)
      (fun _ y => ArmShpPost ℓ k y) :=
  hR k qI (min qep (qI + 4)) le_rfl hk _ _ _ _ _ (KESuppNF.of_qFree rfl fun ρ h => by
    match ρ, h with
    | .cons _ (.cons _ (.cons sh (.cons act ρ))), ⟨⟨h4, _⟩, _⟩ =>
      have h := hIn (.cons sh (.cons act ρ)) h4
      dsimp only [envHd_cons, envTl_cons] at h
      dsimp only [Expr.eval, Expr.v2, Expr.v3, get_cons_zero', get_cons_succ']
      exact h)

/-- Shape check: S2–S4 plug into `stepGenC_KSuppNF_of_arms` at `RT := shpRT k`,
`QA := ArmShpPost ℓ k`. -/
example {Γ' : List (Ty (atomicSig ℓ Pt))} (k : ℕ) (hk : k + 1 ≤ 2 ^ 144) (b : QueryBudget)
    (qSt qI qep : ℕ) (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (R : Env (stepCtx S ℓ Pt Γ') → (HaltedKindStepWalk.outT S ℓ Pt).denote → Prop)
    (hT : TrArmShp S ℓ Pt MP w hWin (2 ^ 17)) (hC : ChArmShp S ℓ Pt MP w hWin (2 ^ 17))
    (hR : RecvTailShp S ℓ Pt MP w hWin (2 ^ 17))
    (hGs : ∀ ρ4 : Env (armCtx S ℓ Pt Γ'), StepArmPre (MP := MP) P (shpRT k) b qSt ρ4 →
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl ρ4)).1 ∧ GsWFW k (envHd (envTl ρ4)).1)
    (hInl : ∀ ans po top (ρ : Env (stepCtx S ℓ Pt Γ')), P ρ →
      top = (HaltedKindStepWalk.topE (MP := MP) Γ').eval ρ →
      po = (HaltedKindStepWalk.prepE (MP := MP) Γ' b qSt).eval (.cons top ρ) → po = .inl ans →
      R ρ ((HaltedKindStepWalk.inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))))
    (hTrack : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
      (fun ρ3 => ((P (envTl (envTl (envTl ρ3))) ∧
          envHd (envTl (envTl ρ3)) =
            (HaltedKindStepWalk.topE (MP := MP) Γ').eval (envTl (envTl (envTl ρ3)))) ∧
        envHd (envTl ρ3) =
          (HaltedKindStepWalk.prepE (MP := MP) Γ' b qSt).eval (envTl (envTl ρ3))) ∧
        envHd (envTl ρ3) = .inr (envHd ρ3))
      (HaltedKindStepWalk.trackE (MP := MP) Γ' b qSt) (shpRT k))
    (hFin : ∀ y (ρ4 : Env (armCtx S ℓ Pt Γ')), StepArmPre (MP := MP) P (shpRT k) b qSt ρ4 →
      ArmShpPost ℓ k y →
      R (envTl (envTl (envTl (envTl ρ4))))
        ((HaltedKindStepWalk.finRetE (MP := MP) Γ' b qSt).eval (.cons y ρ4))) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)) P
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC (stOps ℓ MP)
        (e2eKeyIndTargetIface S ℓ Pt) rfl b qSt qI qep
        (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0))
      R :=
  HaltedKindStepWalk.stepGenC_KSuppNF_of_arms b qSt qI qep P R (shpRT k)
    (fun _ y => ArmShpPost ℓ k y) hInl hTrack
    (stepShp_hTr hWin k hk b qSt qI qep P hT (shpRT k) (stepShp_armIn k b qSt P hGs))
    (stepShp_hCh hWin k hk b qSt qI qep P hC (shpRT k) (stepShp_armIn k b qSt P hGs))
    (stepShp_hTail hWin k hk b qSt qI qep P hR (shpRT k) (stepShp_armIn k b qSt P hGs))
    hFin

end Arms

end S_StepShpPre

section S_StepShpAsm

/-! ## List-set facts (no length premise) -/

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}

/-! ## The walk with the implication post -/

/-- The implication-form step post at step `m`: if the result satisfies the semantic part
`KindReachSem m`, it satisfies the shape part `kindReachShp (qTot - m)`. -/
@[expose] def shpImpR (S : Setup) (ℓ nIO : ℕ) (Pt : Type) [BitCodec Pt] (bR : QueryBudget)
    (qStart qTot m : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))} :
    Env (stepCtx S ℓ Pt Γ') → (outT S ℓ Pt).denote → Prop :=
  fun _ y => KindReachSem S ℓ bR qStart qTot m y.2 →
    Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2

section Walk

variable (hWin : RAMWordWindow w)

/-- **`stepGenC_shpImp`**: the halted DR step `haltedStepLocalSmGenC` with the implication post
`shpImpR m`, from the three arm shape statements (arm post `ArmShpPost k`, `k = qTot - (m + 1)`),
the tracker post `RT` with its arm-pre adapter `hIn`, the early-return fact `hInl` and the final
`ret` fact `hFinS` (`finRetE_shp`). The input shape at `k` comes from the step pre via `hPσ`. -/
theorem stepGenC_shpImp {Γ' : List (Ty (atomicSig ℓ Pt))} (nIO : ℕ) (bR : QueryBudget)
    (qStart qTot m : ℕ) (hq : qTot ≤ 2 ^ 144) (b : QueryBudget) (qSt qI qep : ℕ)
    (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (hT : TrArmShp S ℓ Pt MP w hWin (2 ^ 17)) (hC : ChArmShp S ℓ Pt MP w hWin (2 ^ 17))
    (hR : RecvTailShp S ℓ Pt MP w hWin (2 ^ 17))
    (RT : Env (trkCtx S ℓ Pt Γ') →
      (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt).denote → Prop)
    (hTrack : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
      (fun ρ3 => ((P (envTl (envTl (envTl ρ3))) ∧
          envHd (envTl (envTl ρ3)) = (topE (MP := MP) Γ').eval (envTl (envTl (envTl ρ3)))) ∧
        envHd (envTl ρ3) = (prepE (MP := MP) Γ' b qSt).eval (envTl (envTl ρ3))) ∧
        envHd (envTl ρ3) = .inr (envHd ρ3))
      (trackE (MP := MP) Γ' b qSt) RT)
    (hIn : ∀ ρ4 : Env (armCtx S ℓ Pt Γ'), StepArmPre (MP := MP) P RT b qSt ρ4 →
      HaltedKindStepShp.ArmShpIn ℓ (qTot - (m + 1)) (envHd (envTl ρ4)).1 (envHd ρ4))
    (hInl : ∀ ans po top (ρ : Env (stepCtx S ℓ Pt Γ')), P ρ → top = (topE (MP := MP) Γ').eval ρ →
      po = (prepE (MP := MP) Γ' b qSt).eval (.cons top ρ) → po = .inl ans →
      shpImpR S ℓ nIO Pt bR qStart qTot m ρ
        ((inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))))
    (hPσ : ∀ ρ : Env (stepCtx S ℓ Pt Γ'), P ρ →
      Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - (m + 1))) (ρ.get (.succ .zero)))
    (hFinS : ∀ (y : (stepOutT ℓ Pt).denote) (ρ4 : Env (armCtx S ℓ Pt Γ')),
      P (envTl (envTl (envTl (envTl ρ4)))) →
      Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - (m + 1)))
        (envHd (envTl (envTl (envTl ρ4)))).1 →
      envHd (envTl (envTl ρ4)) = (prepE (MP := MP) Γ' b qSt).eval (envTl (envTl (envTl ρ4))) →
      envHd (envTl (envTl ρ4)) = .inr (envHd (envTl ρ4)) →
      ArmShpPost ℓ (qTot - (m + 1)) y →
      KindReachSem S ℓ bR qStart qTot m ((finRetE (MP := MP) Γ' b qSt).eval (.cons y ρ4)).2 →
      Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m))
        ((finRetE (MP := MP) Γ' b qSt).eval (.cons y ρ4)).2) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)) P
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl b qSt qI qep
        (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0))
      (shpImpR S ℓ nIO Pt bR qStart qTot m) := by
  have hk := stepK_succ_le (qTot := qTot) m hq
  refine stepGenC_KSuppNF_of_arms b qSt qI qep P _ RT
    (fun _ y => ArmShpPost ℓ (qTot - (m + 1)) y) hInl hTrack
    (stepShp_hTr hWin _ hk b qSt qI qep P hT RT hIn)
    (stepShp_hCh hWin _ hk b qSt qI qep P hC RT hIn)
    (stepShp_hTail hWin _ hk b qSt qI qep P hR RT hIn) ?_
  intro y ρ4 hpre hpost
  obtain ⟨⟨⟨⟨hP, htop⟩, hpo⟩, hinr⟩, _⟩ := hpre
  refine hFinS y ρ4 hP ?_ hpo hinr hpost
  rw [htop]
  exact hPσ _ hP

end Walk

/-! ## The post trick -/

/-- **Post trick**: the implication post `shpImpR m` together with the semantic post
`KindReachSem m` gives the shape post `kindReachShp (qTot - m)`. Generic in the computation. -/
theorem kSuppNF_shp_of_imp_sem {Γ' : List (Ty (atomicSig ℓ Pt))} {hw : 0 < w}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred
      (Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt MP w hw)}
    (nIO : ℕ) (bR : QueryBudget) (qStart qTot m : ℕ) {P : Env (stepCtx S ℓ Pt Γ') → Prop}
    {c : _root_.ReductionDsl.Comp (HaltedKindStepWalk.KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt)
      (stepCtx S ℓ Pt Γ') (outT S ℓ Pt)}
    (hImp : KSuppNF S ℓ MP w hw A P c (shpImpR S ℓ nIO Pt bR qStart qTot m))
    (hSem : KSuppNF S ℓ MP w hw A P c (fun _ y => KindReachSem S ℓ bR qStart qTot m y.2)) :
    KSuppNF S ℓ MP w hw A P c
      (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2) :=
  (hImp.and hSem).conseq (fun _ h => h) (fun _ _ _ h => h.1 h.2)

end S_StepShpAsm

section S_StepShpFinal

/-! ## The P6 instance -/

section P6

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **`KindStepShp` from its parts.** -/
theorem kindStepShp_of_parts (hq : kindQTot b qStart qs ≤ 2 ^ 144)
    (hSem : KindStepSem S ℓ MP qep w n hWin b qStart qs) :
    KindStepShp S ℓ MP qep w n hWin b qStart qs := by
  intro m Γ'
  rw [p6SmStep_stepC_eq]
  refine kSuppNF_shp_of_imp_sem _ b qStart _ m ?_ ?_
  · refine stepGenC_shpImp hWin _ b qStart _ m hq _ _ _ _ _ trArmShp chArmShp
      recvTailShp_full _
      (trackE_shp_step hWin (onlineClampedBudget b) qStart (kindQTot b qStart qs - (m + 1))
        (fun ρ => m < kindQTot b qStart qs ∧
          HaltedKindSimExpr.KindReach S ℓ (CryptoVerification.E2E.Abstract.sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) (m + 1)
            (ρ.get (.succ .zero)) ∧
          HaltedKindP6Obligations.kindQh S ℓ qep w n (.inr (ρ.get .zero))) ?_) (armShpIn_of_stepArmPre _ _ _ _ ?_)
      (fun ans po top ρ hP ht hp hi _ => inlRetE_sat (MP := mpArgsOfBundle MP) _ _ _ _ _
        (Nat.sub_le_sub_left (Nat.le_succ m) _) ans po top ρ
        ((kindReach_iff _ _ _ _ _ _ _ _).1 hP.2.1).1 ht hp hi)
      (fun _ hP => ((kindReach_iff _ _ _ _ _ _ _ _).1 hP.2.1).1) ?_
    · intro ρ hP
      rcases ρ with _ | ⟨x, _ | ⟨s, ρ'⟩⟩
      obtain ⟨-, hr, -⟩ := hP
      obtain ⟨hS, hRs⟩ := (kindReach_iff _ _ _ _ _ _ _ _).1 hr
      exact stepShpPre_of_reach hS hRs
    · intro ρ hP
      rcases ρ with _ | ⟨x, _ | ⟨s, ρ'⟩⟩
      obtain ⟨-, hr, -⟩ := hP
      obtain ⟨hS, hRs⟩ := (kindReach_iff _ _ _ _ _ _ _ _).1 hr
      exact stepShpPre_of_reach hS hRs
    · intro y ρ4 hP hσ hpo hinr hpost hsem
      have hk : kindQTot b qStart qs - m = kindQTot b qStart qs - (m + 1) + 1 := by
        have := hP.1
        omega
      rw [hk]
      exact finRetE_shp (MP := mpArgsOfBundle MP) _ _ _ _ b qStart _ m hk y ρ4 hσ hpo hinr hpost
        hsem
  · exact (hSem m Γ').conseq
      (fun _ hP => ⟨hP.1, ((kindReach_iff _ _ _ _ _ _ _ _).1 hP.2.1).2, hP.2.2⟩)
      (fun _ _ _ h => h)

end P6

/-! ## Witnesses: Regime A / Regime B instances at the headline point type -/

end S_StepShpFinal

section S_NatRCCaps

/-- The phase-code size cap used for `kindNatRC` (`≤ 2 ^ 20`). -/
@[expose] def kindNatCP : ℕ := 16000

theorem kindNatCP_le : kindNatCP ≤ 2 ^ 20 := by decide

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **`rc_caps` + `rc_dst` at `rc := kindNatRC`, `cP := kindNatCP`** (the fields of
`HaltedKindRedCodeResidualWide`), from `RAMWidthOK w (2 * (modelRAMTime + modelRAMTimeByKind)) nIO`. -/
theorem kindNatRC_caps_dst
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    (PCCaps (2 ^ 193) kindNatCP rc.init ∧
      PCCaps (2 ^ 193) kindNatCP rc.step ∧
      PCCaps (2 ^ 193) kindNatCP rc.fin) ∧
    (rc.init.dst ≤ 2 ^ 192 ∧ rc.step.dst ≤ 2 ^ 192 ∧ rc.fin.dst ≤ 2 ^ 192) :=
  compNatRC_pccaps_193 S ℓ (mpArgsOfBundle MP) qep w n hWin b qStart qs hW twoOps qcs _ _ _ _ _ _ _ _
    _

end S_NatRCCaps

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base
