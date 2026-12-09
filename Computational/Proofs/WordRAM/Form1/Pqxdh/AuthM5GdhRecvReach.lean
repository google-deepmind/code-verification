/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvReachCerts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidNq  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhFitsSide  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhCompQFitRestrict
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhN0Bound
meta import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhN0Bound
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespSound
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost

/-!
# Dynamic Reachability, `compFitsW`, Query Shortness, Response Length, `costAtS`, & `nq` for Audit-M5 `Auth.gdhRecv`

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Provides the `canonAuTGdhRecvR` counterparts of `AuthGdhDynXArms`, `AuthGdhDynXStep`,
`AuthGdhDynXShort`, `AuthGdhFitsSide`, `AuthGdhRespSound`, `AuthGdhReach2`, `AuthGdhHonNoDh`,
`AuthGdhSimMidCost`, and `AuthGdhSimMidNq`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvReach

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWidthOK)
open _root_.ReductionDsl (Comp Env Expr PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup SetupFits32 authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec authRT authRdec pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (authChalIfaceDdhQueryWeight authChalIfacePrimQueryWeight
  authChalIfaceSigQueryWeight authKindCounts authQueryKind samplerZeroQueryWeight
  stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename compRename_queries embedTy
  mapComp_queries_le tlAuthSigDdh tlAuthSigDdh_primW)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRespAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy
  a1gArm_corrupt a1gArm_genOPK a1gArm_initPrin a1gArm_registerKey a1gArm_revealDh a1gArm_roQuery
  liftGdh1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindHandleH
  a1g2KindProgH a1gArm_genSPKH a1gArm_roRootQueryH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv
  (a1g2RecvInitDsl a1g2RecvKindFinish a1g2RecvKindInit a1g2RecvShadowStTy a1gRecvLiftA1gArm
  fgExtractM5RecvK fgInitRecv2Dsl initSendRecDh1CandK m5RecvExtraTy sampleRoleRecv2C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH
  (a1g2RecvKindHandleH a1g2RecvKindProgH a1gRecvArm_recvH a1gRecvArm_sendH
  checkBundleProvExactGdhCH checkBundleSpkHonIdealGdhCH clampBundleB5E fgM5RecvSendShadowCH
  fgM5RecvSendShadowLegCH fgM5RecvShadowBH fgM5RecvShadowCH koskSenderOkPowsHC
  matchIdealAuthHandshakePreC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5GdhRecv (a1g2RecvH_inRange
  a1g2RecvKindProgH_splitCert canonAuTGdhRecvR gdhRecvFuels gdhRecvSplitNums)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (EnvAvoidsDh avoidsDhSecrets_of_not_contains
  compNoDhB_sound)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (AuthGdhSideNoWireMax auGdhInShp
  auGdh_capSend auTGdhAns auTGdhD auTGdhSetupSum auTGdhShortAns canonKiTruncQuery_gsupp_leafG
  checkPostGen_truncArgLen compFitsW_canonKiTruncReSamp_authG exists_bigW
  gsupp_canonKiTruncReSamp_authG pqBaseSampFn_support_subsetG valLev_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXShort (auGdhLowCapG auGdhLowCapG_canon
  auGdhLowCapG_le auGdhLowCapG_of_shortAns auGdhLowCapG_send compQFit_canonKiTruncQuery_shortDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXStep (compQFit_canonKiTruncQuery_domShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhFitsSide (auTGdhD_eq auTGdh_timeMin_lb)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit (auGdh_envLevCapOk_init
  auGdh_envLev_init wireEval_clampPhase1_clamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhN0Bound (compDelta_compRename n0_handle_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev (auTGdh_qencLN auTGdh_qencLev)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespEnc (auGdhRespShpK
  authRdec_encode_le_of_valLev)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespSound (wireEval_dispatchAuthQ_ro
  wireEval_dispatchAuthQ_roRoot)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore (a1gArm_genSPKH_prim_le
  clampPhase1_queries_unit containsDh_authQT containsDh_pqAuthSigDdh_cod containsDh_pqAuthSigDdh_smp
  liftGdh1_queries_eq pqAuthSigDdh_queries_unit_le reSampC_queries_unit wireEval_isQueryBoundP_nq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost (canonKiTruncC_ro_costAtS_le
  compRoTagB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvReachCerts
  (auGdhRecvHdlPostShp auGdhRecvRespShpK0 auGdhRecvRoHdlPostShp auGdhRecvStShp
  auGdhRecvTightHdlPostShp auGdhRecvTightStShp auGdhRecv_cert_finish auGdhRecv_cert_init_st
  auGdhRecv_cert_init_tight auGdhRecv_checkPostGenR_handle auGdhRecv_checkPostGenRo_arm10
  auGdhRecv_checkPostGenRo_arm9 auGdhRecv_checkPostGenT_handle auGdhRecv_checkPostGen_handle
  auGdhRecv_compLNOk_finish auGdhRecv_compLNOk_handle auGdhRecv_compLNOk_init
  auGdhRecv_envLevCapOk_finish auGdhRecv_envLevCapOk_handle auGdhRecv_envLevCapOk_tightHandle
  auGdhRecv_noDh_handle containsDh_a1g2RecvShadowStTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (AuSigQArgInv AuSigShortDom BLen
  CheckPostGen NatLN TyLev ValLev auAuthSigDdhCapG_canon_eq auSigQShp compDelta compLNOk
  envLevCapOk exprDelta isNatLit? sampIdxCap sumCapsComp sumCapsExpr)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuKiTruncC_costAtS_le
  canonAuKiTruncC_cost_le canonAuTruncC canonAuTruncQuery canonAuTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange ansBridgeReSamp
  mapQueryComp mapQueryRed tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (WidenRoom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedVal_bounded clampIn1
  clampPhase1 cost_clampPhase1_le redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n costAtS_reSampC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canon1_hp_le_hm_offOn
  pqCanon1HpOffOn pqCanonHm)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG auAuthSigDdhCapG_le
  nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest authNIO)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth noDhSecretsAuth_of_avoidsDh)

/-! ## §1. Reachability Predicates & Raw `gsupp` Transfers -/

/-- Per-`handle` growth of the `.nat` / list-length level for `a1g2RecvKindProgH`. -/
@[expose] def auTGdhRecvD (S : Setup) (b : QueryBudget) : ℕ :=
  compDelta (clampIn1 (a1g2RecvKindProgH S b)).handle

/-- Base `.nat` / list-length level for `a1g2RecvKindProgH`. -/
@[expose] def auTGdhRecvN0 (S : Setup) (b : QueryBudget) (q_cap : ℕ) : ℕ :=
  9000000000 + 10 * (q_cap / 9) + q_cap + auTGdhSetupSum S +
    sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).init +
    compDelta (clampIn1 (a1g2RecvKindProgH S b)).init +
    sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).handle +
    sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).finish

/-- Indexed reachable-state invariant for `a1g2RecvKindProgH`. -/
@[expose] def AuTGdhRecvStOK (q_cap N : ℕ)
    (s : a1g2RecvShadowStTy.denote) : Prop :=
  ValLev 0 0 0 (q_cap / 9) a1g2RecvShadowStTy auGdhRecvStShp s ∧
    NatLN N a1g2RecvShadowStTy s

/-- `AuTGdhRecvStOK` after `k` handle steps. -/
@[expose] def AuTGdhRecvStOKAt (S : Setup) (b : QueryBudget) (q_cap k : ℕ)
    (s : a1g2RecvShadowStTy.denote) : Prop :=
  AuTGdhRecvStOK q_cap (auTGdhRecvN0 S b q_cap + k * auTGdhRecvD S b) s

/-- Tight state shape at wire level `q_cap / 9`. -/
@[expose] def AuTGdhRecvTightSt (q_cap : ℕ) (s : a1g2RecvShadowStTy.denote) : Prop :=
  ValLev 0 0 0 (q_cap / 9) a1g2RecvShadowStTy auGdhRecvTightStShp s

/-- 2-kind reachable-state invariant (`StOKAt ∧ TightSt`) for `canonAuTGdhRecvR`. -/
@[expose] def AuTGdhRecvReach2 (S : Setup) (b : QueryBudget) (q_cap c0 c1 : ℕ)
    (s : a1g2RecvShadowStTy.denote) : Prop :=
  AuTGdhRecvStOKAt S b q_cap (c0 + c1) s ∧ AuTGdhRecvTightSt q_cap s

theorem qcap_setup_le_recvN0 (S : Setup) (b : QueryBudget) (q_cap : ℕ) :
    q_cap + auTGdhSetupSum S ≤ auTGdhRecvN0 S b q_cap := by
  unfold auTGdhRecvN0; omega

theorem auTGdhRecv_init_gsupp_raw (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) :
    gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (canonAuTGdhRecvR S b w hw0).init (.cons uv .nil)) ⊆
      gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (wireEval (clampIn1 (a1g2RecvKindProgH S b)).init (.cons uv .nil)) :=
  gsupp_canonKiTruncReSamp_authG tightWidths _ (pqBaseSampFn w hw0)
    (pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le) _
    (redQueriesIn_clampIn1 _ _ (a1g2RecvH_inRange S b)).init _

theorem auTGdhRecv_handle_gsupp_raw (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : a1g2RecvShadowStTy.denote) (x : authQueryAtomicTy.denote) :
    gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (canonAuTGdhRecvR S b w hw0).handle (.cons s (.cons x .nil))) ⊆
      gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (wireEval (clampIn1 (a1g2RecvKindProgH S b)).handle (.cons s (.cons x .nil))) :=
  gsupp_canonKiTruncReSamp_authG tightWidths _ (pqBaseSampFn w hw0)
    (pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le) _
    (redQueriesIn_clampIn1 _ _ (a1g2RecvH_inRange S b)).handle _

theorem auTGdhRecv_finish_gsupp_raw (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : a1g2RecvShadowStTy.denote) (bv : Bool) :
    gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (canonAuTGdhRecvR S b w hw0).finish (.cons s (.cons bv .nil))) ⊆
      gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (wireEval (clampIn1 (a1g2RecvKindProgH S b)).finish (.cons s (.cons bv .nil))) :=
  gsupp_canonKiTruncReSamp_authG tightWidths _ (pqBaseSampFn w hw0)
    (pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le) _
    (redQueriesIn_clampIn1 _ _ (a1g2RecvH_inRange S b)).finish _

/-! ## §2. Linear Bounds on `auTGdhRecvD` & `auTGdhRecvN0`, and `auTGdhRecv_fits_of_side` -/

private theorem isNatLit?_exprRename' {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t) :
    isNatLit? (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) = isNatLit? e := by
  cases e <;> rfl

private theorem exprDelta_exprRename' {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t) :
    exprDelta (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) = exprDelta e := by
  induction e generalizing Δ <;>
    simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, exprDelta,
      isNatLit?_exprRename', *]

private theorem sumCapsExpr_exprRename' {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t) :
    sumCapsExpr (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) = sumCapsExpr e := by
  induction e generalizing Δ <;>
    simp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename, sumCapsExpr, *]

private theorem sumCapsComp_compRename' {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    sumCapsComp (compRename ξ c) = sumCapsComp c := by
  induction c generalizing Δ <;>
    simp only [compRename, sumCapsComp, sumCapsExpr_exprRename', *]

private theorem compDelta_a1gRecvLiftA1gArm {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)) :
    compDelta (a1gRecvLiftA1gArm arm) = compDelta arm := by
  simp only [a1gRecvLiftA1gArm, compDelta, exprDelta, compDelta_compRename,
    _root_.ReductionDsl.Expr.v0, _root_.ReductionDsl.Expr.v1]
  omega

private theorem sumCapsComp_a1gRecvLiftA1gArm {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy)) :
    sumCapsComp (a1gRecvLiftA1gArm arm) = sumCapsComp arm := by
  simp only [a1gRecvLiftA1gArm, sumCapsComp, sumCapsExpr, sumCapsComp_compRename',
    _root_.ReductionDsl.Expr.v0, _root_.ReductionDsl.Expr.v1]
  omega

private theorem cd_dispatch_gen {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 :
    compDelta (dispatchAuthQ (out := out) qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) =
      exprDelta qE + (compDelta a1 + compDelta a2 + compDelta a3 + compDelta a4 + compDelta a5 +
        compDelta a6 + compDelta a7 + compDelta a8 + compDelta a9 + compDelta a10 + compDelta a11 +
        compDelta a12) := by
  simp only [dispatchAuthQ, compDelta, compDelta_compRename, _root_.ReductionDsl.Expr.v0, exprDelta]
  ring

private theorem sc_dispatch_gen {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 :
    sumCapsComp (dispatchAuthQ (out := out) qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) =
      sumCapsExpr qE + (sumCapsComp a1 + sumCapsComp a2 + sumCapsComp a3 + sumCapsComp a4 +
        sumCapsComp a5 + sumCapsComp a6 + sumCapsComp a7 + sumCapsComp a8 + sumCapsComp a9 +
        sumCapsComp a10 + sumCapsComp a11 + sumCapsComp a12) := by
  simp only [dispatchAuthQ, sumCapsComp, sumCapsComp_compRename', sumCapsExpr,
    _root_.ReductionDsl.Expr.v0]
  ring

set_option maxHeartbeats 600000 in
private theorem cd_recvArm_sendH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compDelta (a1gRecvArm_sendH S F opk) ≤ 25 := by
  cases opk <;> (
    pq_gdh_unfold [a1gRecvArm_sendH, fgM5RecvSendShadowLegCH, fgM5RecvSendShadowCH,
      clampBundleB5E, checkBundleProvExactGdhCH, checkBundleSpkHonIdealGdhCH,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.sampleMsgKeys80GdhC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMk,
      compDelta, exprDelta, isNatLit?, Nat.mul_zero]
    omega)

set_option maxHeartbeats 600000 in
private theorem cd_recvArm_recvH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compDelta (a1gRecvArm_recvH S F opk) ≤ 25 := by
  cases opk <;> (
    pq_gdh_unfold [a1gRecvArm_recvH, fgM5RecvShadowBH, fgM5RecvShadowCH,
      koskSenderOkPowsHC, matchIdealAuthHandshakePreC,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.iasAdG,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.iasAeadCtG,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.iasMsgPlainWireG,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.iasMsgPlainG,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasIkAPk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerIkPk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerSpkPk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerOpkPk?,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasEkAPk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerPqspkPk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasKemCt,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasEphAPk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasSpqrSalt?,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasDrKey,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasRk1,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasCk1_1,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sameSaltKeyE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.saltBytesE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.takeKB,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.boolOr,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
      exprDelta_exprRename', compDelta, exprDelta, isNatLit?, Nat.mul_zero]
    omega)

theorem auTGdhRecvD_le (S : Setup) (b : QueryBudget) :
    auTGdhRecvD S b ≤
      323 + 162 * Nat.log 2 (authKindCounts b 1 + 2 * authKindCounts b 0 + 1) := by
  have hBase := auTGdhD_eq S b
  have h1 : compDelta (clampIn1 (a1g2RecvKindProgH S b)).handle =
      compDelta (a1g2RecvKindHandleH S b) := rfl
  have h2 : auTGdhD S b = compDelta (a1g2KindHandleH S b) := rfl
  unfold auTGdhRecvD
  rw [h1]
  dsimp only [a1g2RecvKindHandleH]
  rw [cd_dispatch_gen]
  simp only [compDelta_a1gRecvLiftA1gArm, exprDelta, _root_.ReductionDsl.Expr.v1]
  have hBase' : compDelta (a1g2KindHandleH S b) =
      223 + 162 * Nat.log 2 (authKindCounts b 1 + 2 * authKindCounts b 0 + 1) := h2 ▸ hBase
  dsimp only [a1g2KindHandleH] at hBase'
  rw [cd_dispatch_gen] at hBase'
  simp only [exprDelta, _root_.ReductionDsl.Expr.v1] at hBase'
  have s1 := cd_recvArm_sendH S (AuthKindFuels.ofBudget S b) true
  have s2 := cd_recvArm_sendH S (AuthKindFuels.ofBudget S b) false
  have r1 := cd_recvArm_recvH S (AuthKindFuels.ofBudget S b) true
  have r2 := cd_recvArm_recvH S (AuthKindFuels.ofBudget S b) false
  omega

set_option maxHeartbeats 600000 in
private theorem sc_recvArm_sendH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    sumCapsComp (a1gRecvArm_sendH S F opk) ≤
      1000 * (F.M_on + F.M_off + F.M_dh + F.M_sess + F.K_on + F.K_on1 + F.K_ro + F.K_cap) +
        2000000 := by
  cases opk <;> (
    pq_gdh_unfold [a1gRecvArm_sendH, fgM5RecvSendShadowLegCH, fgM5RecvSendShadowCH,
      clampBundleB5E, checkBundleProvExactGdhCH, checkBundleSpkHonIdealGdhCH,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.sampleMsgKeys80GdhC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMk,
      sumCapsComp, sumCapsExpr, sampIdxCap, avlHeightCap]
    omega)

set_option maxHeartbeats 600000 in
private theorem sc_recvArm_recvH (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    sumCapsComp (a1gRecvArm_recvH S F opk) ≤
      1000 * (F.M_on + F.M_off + F.M_dh + F.M_sess + F.K_on + F.K_on1 + F.K_ro + F.K_cap) +
        2000000 := by
  cases opk <;> (
    pq_gdh_unfold [a1gRecvArm_recvH, fgM5RecvShadowBH, fgM5RecvShadowCH,
      koskSenderOkPowsHC, matchIdealAuthHandshakePreC,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.iasAdG,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.iasAeadCtG,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.iasMsgPlainWireG,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.iasMsgPlainG,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasIkAPk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerIkPk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerSpkPk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerOpkPk?,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasEkAPk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasPeerPqspkPk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasKemCt,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasEphAPk,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasSpqrSalt?,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasDrKey,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasRk1,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.iasCk1_1,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sameSaltKeyE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.saltBytesE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.takeKB,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.catB,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.boolOr,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
      sumCapsExpr_exprRename', sumCapsComp, sumCapsExpr, sampIdxCap, avlHeightCap]
    omega)

private theorem n0_mapComp_ite' {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (p : Prop) [Decidable p]
    (a b : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t) :
    Computational.Proofs.SignalPqxdh.AtomicLift.mapComp tlAuthSigDdh (if p then a else b) =
      if p then Computational.Proofs.SignalPqxdh.AtomicLift.mapComp tlAuthSigDdh a
      else Computational.Proofs.SignalPqxdh.AtomicLift.mapComp tlAuthSigDdh b := by
  split <;> rfl

private theorem n0_clamp_recvInit_sumCaps (S : Setup) (b : QueryBudget) :
    sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).init = sumCapsComp (a1g2RecvKindInit S b) := by
  change sumCapsComp (.bind (.ret (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampFixedE _ (.var .zero)))
    (compRename Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.renClamp1 (a1g2RecvKindInit S b))) = _
  rw [sumCapsComp, sumCapsComp_compRename']
  simp only [sumCapsComp, Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampFixedE,
    sumCapsExpr, Nat.zero_add]

private theorem n0_clamp_recvInit_compDelta (S : Setup) (b : QueryBudget) :
    compDelta (clampIn1 (a1g2RecvKindProgH S b)).init = compDelta (a1g2RecvKindInit S b) := by
  change compDelta (.bind (.ret (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampFixedE _ (.var .zero)))
    (compRename Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.renClamp1 (a1g2RecvKindInit S b))) = _
  rw [compDelta, compDelta_compRename]
  simp only [compDelta, Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampFixedE,
    exprDelta, Nat.zero_add]

private theorem sc_recvInit_le (S : Setup) (b : QueryBudget) :
    sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).init ≤ 5 * auTGdhSetupSum S + 10000 ∧
    compDelta (clampIn1 (a1g2RecvKindProgH S b)).init ≤ 1000 := by
  rw [n0_clamp_recvInit_sumCaps, n0_clamp_recvInit_compDelta]
  constructor
  · unfold auTGdhSetupSum
    simp only [a1g2RecvKindInit, a1g2RecvInitDsl, fgInitRecv2Dsl, sampleRoleRecv2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
    split_ifs <;> (
      pq_gdh_unfold [sumCapsComp, sumCapsExpr, sampIdxCap, avlHeightCap]
      omega)
  · simp only [a1g2RecvKindInit, a1g2RecvInitDsl, fgInitRecv2Dsl, sampleRoleRecv2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
    split_ifs <;> (
      pq_gdh_unfold [compDelta, exprDelta, isNatLit?, Nat.mul_zero]
      omega)

private theorem sc_recvFinish_le (S : Setup) (b : QueryBudget) :
    sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).finish ≤ 200 * (b.q_total + 1) + 2000 := by
  change sumCapsComp (a1g2RecvKindFinish S b) ≤ _
  have hF : (AuthKindFuels.ofBudget S b).M_on ≤ b.q_total ∧
      (AuthKindFuels.ofBudget S b).M_off ≤ b.q_total ∧
      (AuthKindFuels.ofBudget S b).M_dh ≤ b.q_total ∧
      (AuthKindFuels.ofBudget S b).M_sess ≤ b.q_total ∧
      (AuthKindFuels.ofBudget S b).K_on ≤ b.q_total := by
    simp only [AuthKindFuels.ofBudget]; omega
  pq_gdh_unfold [a1g2RecvKindFinish, fgExtractM5RecvK, initSendRecDh1CandK,
    sumCapsComp, sumCapsExpr, sampIdxCap, avlHeightCap]
  omega

theorem auGdhRecv_compDelta_finish (S : Setup) (b : QueryBudget) :
    compDelta (clampIn1 (a1g2RecvKindProgH S b)).finish = 0 := by
  kernel_rfl

theorem auTGdhRecvN0_le (S : Setup) (b : QueryBudget) (q_cap : ℕ) :
    auTGdhRecvN0 S b q_cap ≤ 9000000000 + q_cap + 10 * (q_cap / 9) + 6 * auTGdhSetupSum S +
      200000 * (b.q_total + 1) + 40000000 := by
  obtain ⟨hi1, hi2⟩ := sc_recvInit_le S b
  have hf := sc_recvFinish_le S b
  have hBase : sumCapsComp (a1g2KindHandleH S b) ≤ 120000 * (b.q_total + 1) + 25000000 :=
    n0_handle_le S b
  have hH : sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).handle ≤
      sumCapsComp (a1g2KindHandleH S b) +
        (sumCapsComp (a1gRecvArm_sendH S (AuthKindFuels.ofBudget S b) true) +
         sumCapsComp (a1gRecvArm_sendH S (AuthKindFuels.ofBudget S b) false) +
         sumCapsComp (a1gRecvArm_recvH S (AuthKindFuels.ofBudget S b) true) +
         sumCapsComp (a1gRecvArm_recvH S (AuthKindFuels.ofBudget S b) false)) := by
    change sumCapsComp (a1g2RecvKindHandleH S b) ≤ _
    dsimp only [a1g2RecvKindHandleH, a1g2KindHandleH]
    rw [sc_dispatch_gen, sc_dispatch_gen]
    simp only [sumCapsComp_a1gRecvLiftA1gArm, sumCapsExpr, _root_.ReductionDsl.Expr.v1]
    omega
  have hF : (AuthKindFuels.ofBudget S b).M_on ≤ b.q_total ∧
      (AuthKindFuels.ofBudget S b).M_off ≤ b.q_total ∧
      (AuthKindFuels.ofBudget S b).M_dh ≤ b.q_total ∧
      (AuthKindFuels.ofBudget S b).M_sess ≤ b.q_total ∧
      (AuthKindFuels.ofBudget S b).K_on ≤ b.q_total ∧
      (AuthKindFuels.ofBudget S b).K_on1 ≤ b.q_total ∧
      (AuthKindFuels.ofBudget S b).K_ro ≤ b.q_total ∧
      (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
    simp only [AuthKindFuels.ofBudget]; omega
  have s1 := sc_recvArm_sendH S (AuthKindFuels.ofBudget S b) true
  have s2 := sc_recvArm_sendH S (AuthKindFuels.ofBudget S b) false
  have r1 := sc_recvArm_recvH S (AuthKindFuels.ofBudget S b) true
  have r2 := sc_recvArm_recvH S (AuthKindFuels.ofBudget S b) false
  unfold auTGdhRecvN0
  omega

private theorem arith_hY_r {w qc nIO T R : ℕ} (hw : w ≤ 192) (hq : qc ≤ nIO)
    (hT : 4294967296 + 1024 * R ≤ T) (hR : nIO + 1 ≤ R) :
    16 * (16 * (w + 4000000 + 10 * (qc / 9) + 16) + 1) ≤ 2 * T + nIO + 1 := by
  have h9 : 9 * (qc / 9) ≤ qc := Nat.mul_div_le qc 9
  linarith

private theorem arith_b_r {qc nIO T R : ℕ} (hq : qc ≤ nIO)
    (hT : 4294967296 + 1024 * R ≤ T) (hR : nIO + 1 ≤ R) :
    9 * (4000000 + 10 * (qc / 9)) + 512 ≤ 72 * T := by
  have h9 : 9 * (qc / 9) ≤ qc := Nat.mul_div_le qc 9
  linarith

private theorem arith_N_r {N0 kD qc nIO T R qt AS Bq C M L P : ℕ}
    (hN0 : N0 ≤ 9000000000 + qc + 10 * (qc / 9) + AS + Bq + C)
    (hAS : AS ≤ 206158430208) (hBq : Bq ≤ 1048576 * (qt + 1)) (hC : C ≤ 10000000000)
    (hkD : kD ≤ 323 * M + 323 + 162 * P + 162 * L) (hLM : L ≤ 2 * M)
    (hT : 4294967296 + 1024 * R ≤ T) (hR1 : nIO + 1 ≤ R) (hR2 : 1048576 * (qt + 1) ≤ R)
    (hq : qc ≤ nIO) (hT2 : 536870912 * (P + 5 * M) ≤ T) :
    N0 + kD + 1 ≤ 72 * T := by
  have h9 : 9 * (qc / 9) ≤ qc := Nat.mul_div_le qc 9
  linarith

/-- Fits premises for `canonAuTGdhRecvR` from `AuthGdhSideNoWireMax`. -/
theorem auTGdhRecv_fits_of_side {S : Setup} {b : QueryBudget} {w n q_cap k : ℕ}
    (hs : AuthGdhSideNoWireMax S b w n) (hq : q_cap ≤ authNIO n)
    (hk : k ≤ authKindCounts b 0 + authKindCounts b 1) :
    q_cap / 9 ≤ 2 ^ 192 ∧
    Fits w (9 * (4000000 + 10 * (q_cap / 9)) + 512) ∧
    Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)) ∧
    Fits w (auTGdhRecvN0 S b q_cap + k * auTGdhRecvD S b + auTGdhRecvD S b + 1) := by
  obtain ⟨⟨hw1, hw2⟩, -, hS32, hok⟩ := hs
  obtain ⟨hT1, hT2⟩ := auTGdh_timeMin_lb S b (authNIO n)
  have hnIO : 2 ^ 20 ≤ authNIO n := le_max_right _ _
  have hSS : auTGdhSetupSum S ≤ 6 * 2 ^ 32 := by
    unfold auTGdhSetupSum; unfold SetupFits32 at hS32; omega
  have hAS : 6 * auTGdhSetupSum S ≤ 206158430208 :=
    (Nat.mul_le_mul (by decide : 6 ≤ 8) hSS).trans (by norm_num)
  have hBq : 200000 * (b.q_total + 1) ≤ 1048576 * (b.q_total + 1) :=
    Nat.mul_le_mul_right _ (by norm_num)
  have hR1 : authNIO n + 1 ≤ (b.q_total + 1) * (authNIO n + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hR2 : 1048576 * (b.q_total + 1) ≤ (b.q_total + 1) * (authNIO n + 1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ ((show (1048576 : ℕ) ≤ 2 ^ 20 by norm_num).trans
      (hnIO.trans (Nat.le_succ _)))
  set M := authKindCounts b 0 + authKindCounts b 1
  set L := Nat.log 2 (authKindCounts b 1 + 2 * authKindCounts b 0 + 1)
  have hLM : L ≤ 2 * M := by
    have hlog : L ≤ authKindCounts b 1 + 2 * authKindCounts b 0 := by
      rcases Nat.eq_zero_or_pos (authKindCounts b 1 + 2 * authKindCounts b 0) with h | h
      · change Nat.log 2 (authKindCounts b 1 + 2 * authKindCounts b 0 + 1) ≤ _
        rw [h]; decide
      · exact Nat.log_lt_of_lt_pow (by omega)
          (by have := Nat.lt_two_pow_self (n := authKindCounts b 1 + 2 * authKindCounts b 0)
              omega) |> Nat.lt_succ_iff.mp
    omega
  have hD : auTGdhRecvD S b ≤ 323 + 162 * L := auTGdhRecvD_le S b
  have hkD : k * auTGdhRecvD S b + auTGdhRecvD S b ≤ 323 * M + 323 + 162 * (M * L) + 162 * L := by
    have hm1 : k * auTGdhRecvD S b ≤ M * (323 + 162 * L) := Nat.mul_le_mul hk hD
    have hmul : M * (323 + 162 * L) = 323 * M + 162 * (M * L) := by ring
    omega
  have hX : (2 * Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.pqxdhRAMTimeMin S b
      (b.q_ro + b.q_roRoot) (authNIO n) + authNIO n + 1) * (w + 1) < 2 ^ w := by
    have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num)
      ((2 * Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.pqxdhRAMTimeMin S b
        (b.q_ro + b.q_roRoot) (authNIO n) + authNIO n + 1) * (w + 1))
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hok)
  set T := Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.pqxdhRAMTimeMin S b
    (b.q_ro + b.q_roRoot) (authNIO n)
  have hok_lt : w * (2 * T + authNIO n + 1) < 2 ^ w := by
    have hle : w * (2 * T + authNIO n + 1) ≤ (2 * T + authNIO n + 1) * (w + 1) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ w)
    exact lt_of_le_of_lt hle hX
  have hT1' : 4294967296 + 1024 * ((b.q_total + 1) * (authNIO n + 1)) ≤ T := by
    simpa only [show (2 : ℕ) ^ 32 = 4294967296 by norm_num] using hT1
  have hT2' : 536870912 * (M * L + 5 * M) ≤ T := by
    have heq : 536870912 * (M * L + 5 * M) = 2 ^ 29 * (M * (L + 5)) := by ring
    rw [heq]; exact hT2
  have h72 : 72 * T < 2 ^ w := by
    have h1 : 64 * (2 * T) ≤ w * (2 * T + authNIO n + 1) :=
      Nat.mul_le_mul hw1 (by omega)
    exact lt_of_le_of_lt (by omega) hok_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h2w : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw2
    have hq_le1 : authNIO n ≤ 2 * T + authNIO n + 1 := by omega
    have hq_le2 : 2 * T + authNIO n + 1 ≤ w * (2 * T + authNIO n + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hq_lt : authNIO n < 2 ^ w := lt_of_le_of_lt (hq_le1.trans hq_le2) hok_lt
    omega
  · exact lt_of_le_of_lt (arith_b_r hq hT1' hR1) h72
  · have hY := arith_hY_r hw2 hq hT1' hR1
    have : opFitsK * w * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1) =
        w * (16 * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)) := by
      unfold opFitsK; ring
    rw [this]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left w hY) hok_lt
  · have hN := arith_N_r (auTGdhRecvN0_le S b q_cap) hAS hBq (by norm_num) hkD hLM hT1' hR1 hR2 hq hT2'
    exact lt_of_le_of_lt (by omega) h72

/-! ## §3. `init` / `handle` / `finish` Soundness, `Reach2`, and `compFitsW` -/

theorem auGdhRecv_handle_sound (S : Setup) (b : QueryBudget) {L1 L2 L3 q_cap N w : ℕ}
    (hsum : L1 + L2 + L3 ≤ q_cap / 9) (hL : q_cap / 9 ≤ 2 ^ 192)
    {s : a1g2RecvShadowStTy.denote} {x : authQueryAtomicTy.denote}
    (hsV : ValLev 0 0 0 (q_cap / 9) a1g2RecvShadowStTy auGdhRecvStShp s)
    (hxV : ValLev L1 L2 L3 (q_cap / 9) authQueryAtomicTy auSigQShp x)
    (hN : 9000000000 + 10 * (q_cap / 9) + sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).handle ≤ N)
    (hsN : NatLN N a1g2RecvShadowStTy s) (hxN : NatLN N authQueryAtomicTy x)
    (hbFits : Fits w (9 * (4000000 + 10 * (q_cap / 9)) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)))
    (hNF : Fits w (N + auTGdhRecvD S b + 1)) :
    (∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (wireEval (clampIn1 (a1g2RecvKindProgH S b)).handle (.cons s (.cons x .nil))),
        ValLev 0 0 0 (q_cap / 9) _ auGdhRecvHdlPostShp v ∧ NatLN (N + auTGdhRecvD S b) _ v) ∧
      compQFit (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (AuSigQArgInv (q_cap / 9) false) (clampIn1 (a1g2RecvKindProgH S b)).handle
        (.cons s (.cons x .nil)) ∧
      compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (clampIn1 (a1g2RecvKindProgH S b)).handle (.cons s (.cons x .nil)) :=
  CheckPostGen.sound (L := q_cap / 9) (L4 := q_cap / 9) (by norm_num) hL (by omega) (by omega)
    (by omega) le_rfl hsum hbFits hioFits false auGdh_capSend (fun _ => le_rfl)
    (auGdhRecv_checkPostGen_handle S b) _ N hN hNF auGdhRecv_envLevCapOk_handle
    ⟨valLev_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl _ _ hsV, hxV, trivial⟩
    ⟨hsN, hxN, trivial⟩ (auGdhRecv_compLNOk_handle S b)

theorem auGdhRecv_handle_truncArgLen (S : Setup) (b : QueryBudget) {L1 L2 L3 q_cap : ℕ}
    (hsum : L1 + L2 + L3 ≤ q_cap / 9) (hL : q_cap / 9 ≤ 2 ^ 192)
    {s : a1g2RecvShadowStTy.denote} {x : authQueryAtomicTy.denote}
    (hsV : ValLev 0 0 0 (q_cap / 9) a1g2RecvShadowStTy auGdhRecvStShp s)
    (hxV : ValLev L1 L2 L3 (q_cap / 9) authQueryAtomicTy auSigQShp x) :
    compQFit (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms.AuTruncArgLen
        (4000000 + 10 * (q_cap / 9)))
      (clampIn1 (a1g2RecvKindProgH S b)).handle (.cons s (.cons x .nil)) :=
  (checkPostGen_truncArgLen (L := q_cap / 9) (L4 := q_cap / 9) (by norm_num) hL (by omega)
    (by omega) (by omega) le_rfl hsum false auGdh_capSend (fun _ => le_rfl)
    (auGdhRecv_checkPostGen_handle S b) (.cons s (.cons x .nil)) auGdhRecv_envLevCapOk_handle
    ⟨valLev_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl _ _ hsV, hxV, trivial⟩).2

theorem auGdhRecv_handle_post (S : Setup) (b : QueryBudget) {L1 L2 L3 q_cap N : ℕ}
    (hsum : L1 + L2 + L3 ≤ q_cap / 9) (hL : q_cap / 9 ≤ 2 ^ 192)
    {s : a1g2RecvShadowStTy.denote} {x : authQueryAtomicTy.denote}
    (hsV : ValLev 0 0 0 (q_cap / 9) a1g2RecvShadowStTy auGdhRecvStShp s)
    (hxV : ValLev L1 L2 L3 (q_cap / 9) authQueryAtomicTy auSigQShp x)
    (hN : 9000000000 + 10 * (q_cap / 9) + sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).handle ≤ N)
    (hsN : NatLN N a1g2RecvShadowStTy s) (hxN : NatLN N authQueryAtomicTy x) :
    (∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (wireEval (clampIn1 (a1g2RecvKindProgH S b)).handle (.cons s (.cons x .nil))),
        ValLev 0 0 0 (q_cap / 9) _ auGdhRecvHdlPostShp v ∧ NatLN (N + auTGdhRecvD S b) _ v) ∧
      compQFit (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (AuSigQArgInv (q_cap / 9) false) (clampIn1 (a1g2RecvKindProgH S b)).handle
        (.cons s (.cons x .nil)) := by
  obtain ⟨w, hM, hio⟩ := exists_bigW
    (9 * (4000000 + 10 * (q_cap / 9)) + 512 + (N + auTGdhRecvD S b + 1) +
      (4000000 + 10 * (q_cap / 9) + 16))
  have hio' : opFitsK * w * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hio
  have H := auGdhRecv_handle_sound S b (w := w) hsum hL hsV hxV hN hsN hxN
    (show _ < 2 ^ w by omega) hio' (show _ < 2 ^ w by omega)
  exact ⟨H.1, H.2.1⟩

theorem auGdhRecv_init_post_gen (S : Setup) (b : QueryBudget)
    (sh : TyLev a1g2RecvShadowStTy)
    (hcert : CheckPostGen 932068 false auGdhInShp (clampIn1 (a1g2RecvKindProgH S b)).init ((), sh))
    (uv : Bytes × Bytes) (L : ℕ) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (wireEval (clampIn1 (a1g2RecvKindProgH S b)).init (.cons uv .nil)),
      ValLev 0 0 0 L a1g2RecvShadowStTy sh v.2 ∧
        NatLN (9000000000 + sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).init +
          compDelta (clampIn1 (a1g2RecvKindProgH S b)).init) a1g2RecvShadowStTy v.2 := by
  have hcl : wireEval (clampIn1 (a1g2RecvKindProgH S b)).init (.cons uv .nil) =
      wireEval (clampIn1 (a1g2RecvKindProgH S b)).init
        (.cons (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampFixedVal
          (.prod (PB 32) (PB 32)) uv) .nil) :=
    wireEval_clampPhase1_clamp (a1g2RecvKindProgH S b).init uv
  intro v hv
  rw [hcl] at hv
  set uv' := Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampFixedVal
    (.prod (PB 32) (PB 32)) uv
  have huv' : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampFixedBounded
      (.prod (PB 32) (PB 32)) uv' :=
    clampFixedVal_bounded (.prod (PB 32) (PB 32)) uv
  set N0 := 9000000000 + sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).init
  obtain ⟨w, hM, hio⟩ := exists_bigW
    (9 * 4000000 + 512 + (N0 + compDelta (clampIn1 (a1g2RecvKindProgH S b)).init + 1) +
      (4000000 + 16))
  have hio' : opFitsK * w * (16 * (w + 4000000 + 10 * 0 + 16) + 1) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hio
  have hbF : Fits w (9 * (4000000 + 10 * 0) + 512) := lt_of_le_of_lt (by omega) hM
  have hNF : Fits w (N0 + compDelta (clampIn1 (a1g2RecvKindProgH S b)).init + 1) :=
    lt_of_le_of_lt (by omega) hM
  obtain ⟨H1, -, -⟩ := CheckPostGen.sound (w := w) (L1 := 0) (L2 := 0) (L3 := 0) (L4 := 0) (L := 0)
    (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl (by omega)
    hbF hio' false auGdh_capSend (fun _ => le_rfl) hcert
    (.cons uv' .nil) N0 (by omega) hNF auGdh_envLevCapOk_init
    (auGdh_envLev_init 0 huv') ⟨⟨trivial, trivial⟩, trivial⟩
    (auGdhRecv_compLNOk_init S b)
  obtain ⟨hv0, hvn⟩ := H1 v hv
  exact ⟨valLev_mono le_rfl le_rfl le_rfl (Nat.zero_le L) _ _ hv0.2, hvn.2⟩

private theorem recvInit_N_le (S : Setup) (b : QueryBudget) (q_cap : ℕ) :
    9000000000 + sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).init +
        compDelta (clampIn1 (a1g2RecvKindProgH S b)).init ≤
      auTGdhRecvN0 S b q_cap + (0 + 0) * auTGdhRecvD S b := by
  unfold auTGdhRecvN0; omega

private theorem auTGdhRecv_reachInit_st (S : Setup) (b : QueryBudget) {w q_cap : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhRecvR S b w hw0).init (.cons uv .nil)),
      AuTGdhRecvStOK q_cap (auTGdhRecvN0 S b q_cap + (0 + 0) * auTGdhRecvD S b) v.2 := by
  intro v hv
  obtain ⟨h1V, h1N⟩ := auGdhRecv_init_post_gen S b auGdhRecvStShp (.leaf (auGdhRecv_cert_init_st S b))
    uv (q_cap / 9) v (auTGdhRecv_init_gsupp_raw S b hw0 uv hv)
  exact ⟨h1V, NatLN.mono (recvInit_N_le S b q_cap) _ h1N⟩

private theorem auTGdhRecv_reachInit_tight (S : Setup) (b : QueryBudget) {w q_cap : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhRecvR S b w hw0).init (.cons uv .nil)),
      AuTGdhRecvTightSt q_cap v.2 := by
  intro v hv
  obtain ⟨h2V, -⟩ := auGdhRecv_init_post_gen S b auGdhRecvTightStShp
    (.leaf (auGdhRecv_cert_init_tight S b)) uv (q_cap / 9) v (auTGdhRecv_init_gsupp_raw S b hw0 uv hv)
  exact h2V

theorem auTGdhRecv_reachInit (S : Setup) (b : QueryBudget) {w q_cap : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhRecvR S b w hw0).init (.cons uv .nil)),
      AuTGdhRecvReach2 S b q_cap 0 0 v.2 :=
  Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhReach2.forall_and_of
    (auTGdhRecv_reachInit_st S b hw0 uv) (auTGdhRecv_reachInit_tight S b hw0 uv)

theorem auTGdhRecv_tightHdl (S : Setup) (b : QueryBudget) {w q_cap N : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    {s : a1g2RecvShadowStTy.denote}
    (hN0 : auTGdhRecvN0 S b q_cap ≤ N) (hs : AuTGdhRecvStOK q_cap N s)
    (hsT : AuTGdhRecvTightSt q_cap s) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhRecvR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      ValLev 0 0 0 (q_cap / 9) _ auGdhRecvTightHdlPostShp v := by
  intro v hv
  obtain ⟨L1, L2, L3, hsum, hxV⟩ := auTGdh_qencLev S t ht
  have hxN := NatLN.mono ((qcap_setup_le_recvN0 S b q_cap).trans hN0) _ (auTGdh_qencLN S t ht)
  have hN : 9000000000 + 10 * (q_cap / 9) +
      sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).handle ≤ N := by
    unfold auTGdhRecvN0 at hN0; omega
  obtain ⟨w', hM, hio⟩ := exists_bigW
    (9 * (4000000 + 10 * (q_cap / 9)) + 512 + (N + auTGdhRecvD S b + 1) +
      (4000000 + 10 * (q_cap / 9) + 16))
  have hio' : opFitsK * w' * (16 * (w' + 4000000 + 10 * (q_cap / 9) + 16) + 1) < 2 ^ w' :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hio
  have hNF : Fits w' (N + compDelta (clampIn1 (a1g2RecvKindProgH S b)).handle + 1) := by
    change N + auTGdhRecvD S b + 1 < 2 ^ w'; omega
  have H := CheckPostGen.sound (w := w') (L := q_cap / 9) (L4 := q_cap / 9) (by norm_num) hL
    (by omega) (by omega) (by omega) le_rfl hsum (show _ < 2 ^ w' by omega) hio' false
    auGdh_capSend (fun _ => le_rfl) (auGdhRecv_checkPostGenR_handle S b)
    (.cons s (.cons ((authCodec S).qenc t) .nil)) N hN hNF
    auGdhRecv_envLevCapOk_tightHandle
    ⟨valLev_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl _ _ hsT, hxV, trivial⟩
    ⟨hs.2, hxN, trivial⟩ (auGdhRecv_compLNOk_handle S b)
  exact (H.1 v (auTGdhRecv_handle_gsupp_raw S b hw0 s _ hv)).1

theorem auTGdhRecv_reachStep (S : Setup) (b : QueryBudget) {w q_cap k : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    {s : a1g2RecvShadowStTy.denote}
    (hs : AuTGdhRecvStOKAt S b q_cap k s) (hT : AuTGdhRecvTightSt q_cap s) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhRecvR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      AuTGdhRecvStOKAt S b q_cap (k + 1) v.2 ∧ AuTGdhRecvTightSt q_cap v.2 := by
  intro v hv
  have hN0 : auTGdhRecvN0 S b q_cap ≤ auTGdhRecvN0 S b q_cap + k * auTGdhRecvD S b :=
    Nat.le_add_right _ _
  obtain ⟨L1, L2, L3, hsum, hxV⟩ := auTGdh_qencLev S t ht
  have hxN := NatLN.mono ((qcap_setup_le_recvN0 S b q_cap).trans hN0) _ (auTGdh_qencLN S t ht)
  have hN : 9000000000 + 10 * (q_cap / 9) +
      sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).handle ≤
      auTGdhRecvN0 S b q_cap + k * auTGdhRecvD S b := by
    unfold auTGdhRecvN0; omega
  have H1 := (auGdhRecv_handle_post S b hsum hL hs.1 hxV hN hs.2 hxN).1 v
    (auTGdhRecv_handle_gsupp_raw S b hw0 s _ hv)
  have H2 := (auTGdhRecv_tightHdl S b hw0 hL t ht hN0 hs hT v hv).2
  refine ⟨?_, H2⟩
  show AuTGdhRecvStOK q_cap (auTGdhRecvN0 S b q_cap + (k + 1) * auTGdhRecvD S b) v.2
  rw [Nat.succ_mul, ← Nat.add_assoc]
  exact ⟨H1.1.2, H1.2.2⟩

theorem auTGdhRecv_reachStep0 (S : Setup) (b : QueryBudget) {w q_cap c0 c1 : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    {s : a1g2RecvShadowStTy.denote} (hR : AuTGdhRecvReach2 S b q_cap c0 c1 s) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhRecvR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      AuTGdhRecvReach2 S b q_cap (c0 + 1) c1 v.2 := by
  intro v hv
  have H := auTGdhRecv_reachStep S b hw0 hL t ht hR.1 hR.2 v hv
  refine ⟨?_, H.2⟩
  rw [show c0 + 1 + c1 = c0 + c1 + 1 by omega]
  exact H.1

theorem auTGdhRecv_reachStep1 (S : Setup) (b : QueryBudget) {w q_cap c0 c1 : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    {s : a1g2RecvShadowStTy.denote} (hR : AuTGdhRecvReach2 S b q_cap c0 c1 s) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhRecvR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      AuTGdhRecvReach2 S b q_cap c0 (c1 + 1) v.2 :=
  auTGdhRecv_reachStep S b hw0 hL t ht hR.1 hR.2

private theorem compFitsW_of_raw_recv {w q_cap : ℕ} (hw0 : 0 < w)
    (hbFits : Fits w (9 * (4000000 + 10 * (q_cap / 9)) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (hIn : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
      (AuthSigDdhTagInRange tightWidths) c)
    (ρ : Env Γ)
    (hQ : compQFit (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms.AuTruncArgLen
        (4000000 + 10 * (q_cap / 9))) c ρ)
    (hF : compFitsW w sEnc (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap)) c ρ) :
    compFitsW w sEnc (auTGdhAns w hw0) (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c)) ρ := by
  have hwr : WidenRoom w (4000000 + 10 * (q_cap / 9)) := by
    refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hioFits, lt_of_le_of_lt ?_ hbFits⟩ <;> omega
  have hcap : ∀ g, auAuthSigDdhCapG authAnsCap g ≤ 2 ^ 23 := fun g =>
    auAuthSigDdhCapG_le (by norm_num [authAnsCap]) g
  have hcapW : ∀ g, WidenRoom w (auAuthSigDdhCapG authAnsCap g / 9) := fun g => by
    have hg := hcap g
    refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hioFits, lt_of_le_of_lt ?_ hbFits⟩ <;> omega
  have hcapF : ∀ g, Fits w (auAuthSigDdhCapG authAnsCap g) := fun g => by
    have hg := hcap g; exact lt_of_le_of_lt (by omega) hbFits
  exact compFitsW_canonKiTruncReSamp_authG tightWidths (auAuthSigDdhCapG authAnsCap)
    (pqBaseSampFn w hw0) (pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le) (by omega) hwr
    (fun _ => hcapW _) (fun g _ => hcapF g) (fun g _ => hcapW g) c hIn ρ hQ hF

theorem auTGdhRecv_fitsInit_of (S : Setup) (b : QueryBudget) {w q_cap : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (uv : Bytes × Bytes) (huv : GdhInHonest uv)
    (hbFits : Fits w (9 * (4000000 + 10 * (q_cap / 9)) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)))
    (hNF : Fits w (auTGdhRecvN0 S b q_cap + 1)) :
    compFitsW w sEnc (auTGdhAns w hw0) (canonAuTGdhRecvR S b w hw0).init (.cons uv .nil) := by
  have huvB : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampFixedBounded
      (.prod (PB 32) (PB 32)) uv := ⟨huv.1, huv.2⟩
  set N := 9000000000 + 10 * (q_cap / 9) + sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).init
  have hNF' : Fits w (N + compDelta (clampIn1 (a1g2RecvKindProgH S b)).init + 1) :=
    fits_mono (by unfold N auTGdhRecvN0; omega) hNF
  have H := CheckPostGen.sound (L1 := 0) (L2 := 0) (L3 := 0) (L := q_cap / 9) (L4 := q_cap / 9)
    (by norm_num) hL (by omega) (by omega) (by omega) le_rfl (by omega) hbFits hioFits false
    auGdh_capSend (fun _ => le_rfl) (.leaf (auGdhRecv_cert_init_st S b)) (.cons uv .nil) N le_rfl
    hNF' auGdh_envLevCapOk_init (auGdh_envLev_init (q_cap / 9) huvB)
    ⟨⟨trivial, trivial⟩, trivial⟩ (auGdhRecv_compLNOk_init S b)
  have hQ := (checkPostGen_truncArgLen (L1 := 0) (L2 := 0) (L3 := 0) (L := q_cap / 9)
    (L4 := q_cap / 9) (by norm_num) hL (by omega) (by omega) (by omega) le_rfl (by omega) false
    auGdh_capSend (fun _ => le_rfl) (.leaf (auGdhRecv_cert_init_st S b)) (.cons uv .nil)
    auGdh_envLevCapOk_init (auGdh_envLev_init (q_cap / 9) huvB)).2
  exact compFitsW_of_raw_recv hw0 hbFits hioFits _
    (redQueriesIn_clampIn1 _ _ (a1g2RecvH_inRange S b)).init _ hQ H.2.2

theorem auTGdhRecv_fitsStep_of (S : Setup) (b : QueryBudget) {w q_cap N : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ q_cap) {s : a1g2RecvShadowStTy.denote}
    (hN0 : auTGdhRecvN0 S b q_cap ≤ N) (hs : AuTGdhRecvStOK q_cap N s)
    (hbFits : Fits w (9 * (4000000 + 10 * (q_cap / 9)) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)))
    (hNF : Fits w (N + auTGdhRecvD S b + 1)) :
    compFitsW w sEnc (auTGdhAns w hw0) (canonAuTGdhRecvR S b w hw0).handle
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  obtain ⟨L1, L2, L3, hsum, hxV⟩ := auTGdh_qencLev S t ht
  have hxN := NatLN.mono ((qcap_setup_le_recvN0 S b q_cap).trans hN0) _ (auTGdh_qencLN S t ht)
  have hN : 9000000000 + 10 * (q_cap / 9) +
      sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).handle ≤ N := by
    unfold auTGdhRecvN0 at hN0; omega
  have H := auGdhRecv_handle_sound S b hsum hL hs.1 hxV hN hs.2 hxN hbFits hioFits hNF
  have hQ := auGdhRecv_handle_truncArgLen S b hsum hL hs.1 hxV
  exact compFitsW_of_raw_recv hw0 hbFits hioFits _
    (redQueriesIn_clampIn1 _ _ (a1g2RecvH_inRange S b)).handle _ hQ H.2.2

theorem auTGdhRecv_fitsFin_of (S : Setup) (b : QueryBudget) {w q_cap N : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) {s : a1g2RecvShadowStTy.denote} (bv : Bool)
    (hN0 : auTGdhRecvN0 S b q_cap ≤ N) (hs : AuTGdhRecvStOK q_cap N s)
    (hbFits : Fits w (9 * (4000000 + 10 * (q_cap / 9)) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)))
    (hNF : Fits w (N + auTGdhRecvD S b + 1)) :
    compFitsW w sEnc (auTGdhAns w hw0) (canonAuTGdhRecvR S b w hw0).finish (.cons s (.cons bv .nil)) := by
  have hqF : 9000000000 + 10 * (q_cap / 9) +
      sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).finish ≤ N := by
    unfold auTGdhRecvN0 at hN0; omega
  have hNF' : Fits w (N + compDelta (clampIn1 (a1g2RecvKindProgH S b)).finish + 1) := by
    rw [auGdhRecv_compDelta_finish]; exact fits_mono (by omega) hNF
  have H := CheckPostGen.sound (L1 := 0) (L2 := 0) (L3 := 0) (L := q_cap / 9) (L4 := q_cap / 9)
    (by norm_num) hL (by omega) (by omega) (by omega) le_rfl (by omega) hbFits hioFits false
    auGdh_capSend (fun _ => le_rfl) (.leaf (auGdhRecv_cert_finish S b)) (.cons s (.cons bv .nil))
    N hqF hNF' auGdhRecv_envLevCapOk_finish ⟨hs.1, trivial, trivial⟩ ⟨hs.2, trivial, trivial⟩
    (auGdhRecv_compLNOk_finish S b)
  have hQ := (checkPostGen_truncArgLen (L1 := 0) (L2 := 0) (L3 := 0) (L := q_cap / 9)
    (L4 := q_cap / 9) (by norm_num) hL (by omega) (by omega) (by omega) le_rfl (by omega) false
    auGdh_capSend (fun _ => le_rfl) (.leaf (auGdhRecv_cert_finish S b)) (.cons s (.cons bv .nil))
    auGdhRecv_envLevCapOk_finish ⟨hs.1, trivial, trivial⟩).2
  exact compFitsW_of_raw_recv hw0 hbFits hioFits _
    (redQueriesIn_clampIn1 _ _ (a1g2RecvH_inRange S b)).finish _ hQ H.2.2

/-! ## §4. Query Shortness (`qShortStepOn` & `qShortStepOn_shortDom`) -/

theorem auTGdhRecv_qShortStep (S : Setup) (b : QueryBudget) {w q_cap N : ℕ} (hw0 : 0 < w)
    (hq17 : q_cap / 9 ≤ 2 ^ 17) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ q_cap) {s : a1g2RecvShadowStTy.denote}
    (hN0 : auTGdhRecvN0 S b q_cap ≤ N) (hs : AuTGdhRecvStOK q_cap N s) :
    compQFit (auTGdhAns w hw0) (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuTGdhRecvR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  obtain ⟨L1, L2, L3, hsum, hxV⟩ := auTGdh_qencLev S t ht
  have hxN := NatLN.mono ((qcap_setup_le_recvN0 S b q_cap).trans hN0) _ (auTGdh_qencLN S t ht)
  have hN : 9000000000 + 10 * (q_cap / 9) +
      sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).handle ≤ N := by
    unfold auTGdhRecvN0 at hN0; omega
  have hq := (auGdhRecv_handle_post S b hsum (hq17.trans (by norm_num)) hs.1 hxV hN hs.2 hxN).2
  exact (RoBothAvlReach.compQFit_reSampC_iff (pqBaseSampFn w hw0)
    (fun s x => support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)) _ _ _ _).mpr
    (AuthCanonDomShort.compQFit_mapQueryComp_in
      (fun g e => canonAuTruncQuery tightWidths g e) (AuthSigDdhTagInRange tightWidths)
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (AuSigQArgInv (q_cap / 9) false) (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (fun g hg e ρ' => canonKiTruncQuery_gsupp_leafG tightWidths _
        (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le) g hg e ρ')
      (fun g hg e ρ' h => compQFit_canonKiTruncQuery_domShort tightWidths _ _ _ _ g hg e ρ'
        (h.2.2.1 hq17))
      _ (redQueriesIn_clampIn1 _ _ (a1g2RecvH_inRange S b)).handle _ hq)

theorem auTGdhRecv_qShortStep_shortDom (S : Setup) (b : QueryBudget) {w q_cap N : ℕ} (hw0 : 0 < w)
    (hq17 : q_cap / 9 ≤ 2 ^ 17) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ q_cap) {s : a1g2RecvShadowStTy.denote}
    (hN0 : auTGdhRecvN0 S b q_cap ≤ N) (hs : AuTGdhRecvStOK q_cap N s) :
    compQFit (auTGdhShortAns w hw0) AuSigShortDom
      (canonAuTGdhRecvR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  obtain ⟨L1, L2, L3, hsum, hxV⟩ := auTGdh_qencLev S t ht
  have hxN := NatLN.mono ((qcap_setup_le_recvN0 S b q_cap).trans hN0) _ (auTGdh_qencLN S t ht)
  have hN : 9000000000 + 10 * (q_cap / 9) +
      sumCapsComp (clampIn1 (a1g2RecvKindProgH S b)).handle ≤ N := by
    unfold auTGdhRecvN0 at hN0; omega
  obtain ⟨w', hM, hio⟩ := exists_bigW
    (9 * (4000000 + 10 * (q_cap / 9)) + 512 + (N + auTGdhRecvD S b + 1) +
      (4000000 + 10 * (q_cap / 9) + 16))
  have hio' : opFitsK * w' * (16 * (w' + 4000000 + 10 * (q_cap / 9) + 16) + 1) < 2 ^ w' :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hio
  have hNF : Fits w' (N + compDelta (clampIn1 (a1g2RecvKindProgH S b)).handle + 1) := by
    change N + auTGdhRecvD S b + 1 < 2 ^ w'; omega
  have hq := (CheckPostGen.sound (w := w') (L := q_cap / 9) (L4 := q_cap / 9) (by norm_num)
    (hq17.trans (by norm_num)) (by omega) (by omega) (by omega) le_rfl hsum
    (show _ < 2 ^ w' by omega) hio' true auGdhLowCapG_send auGdhLowCapG_le
    (auGdhRecv_checkPostGenT_handle S b) (.cons s (.cons ((authCodec S).qenc t) .nil))
    N hN hNF auGdhRecv_envLevCapOk_handle
    ⟨valLev_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl _ _ hs.1, hxV, trivial⟩
    ⟨hs.2, hxN, trivial⟩ (auGdhRecv_compLNOk_handle S b)).2.1
  refine AuthGdhCompQFitRestrict.compQFit_restrict_ans
    (A := nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)) auGdhLowCapG)
    (fun g x y hx hy => auGdhLowCapG_of_shortAns hw0 g x y hx hy) _ _ ?_
  exact (RoBothAvlReach.compQFit_reSampC_iff (pqBaseSampFn w hw0)
    (fun s x => support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)) _ _ _ _).mpr
    (AuthCanonDomShort.compQFit_mapQueryComp_in
      (fun g e => canonAuTruncQuery tightWidths g e) (AuthSigDdhTagInRange tightWidths)
      (nativeAnsAG pqAuthSigDdhAnsBridge auGdhLowCapG)
      (nativeAnsAG pqAuthSigDdhAnsBridge auGdhLowCapG)
      (AuSigQArgInv (q_cap / 9) true) AuSigShortDom
      (fun g hg e ρ' => canonKiTruncQuery_gsupp_leafG tightWidths _
        (auGdhLowCapG_canon tightWidths) g hg e ρ')
      (fun g hg e ρ' h => compQFit_canonKiTruncQuery_shortDom tightWidths _ g hg e ρ'
        (h.2.2.2 rfl hq17))
      _ (redQueriesIn_clampIn1 _ _ (a1g2RecvH_inRange S b)).handle _ hq)

/-! ## §5. Unconditional `NoDhSecretsAuth` and Per-Kind `respStep` -/

theorem auGdhRecv_handle_noDh_raw (S : Setup) (b : QueryBudget) (A : AnsPred pqAuthSigAndDdhIface)
    (s : a1g2RecvShadowStTy.denote) (x : authQueryAtomicTy.denote) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A
      (wireEval (clampIn1 (a1g2RecvKindProgH S b)).handle (.cons s (.cons x .nil))),
      NoDhSecretsAuth v.1 := by
  have hEnv : EnvAvoidsDh (.cons s (.cons x .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ containsDh_a1g2RecvShadowStTy s,
     avoidsDhSecrets_of_not_contains _ (containsDh_authQT S) x, trivial⟩
  intro v hv
  have hav := compNoDhB_sound containsDh_pqAuthSigDdh_smp containsDh_pqAuthSigDdh_cod
    A (a1g2RecvKindProgH S b).handle (.cons s (.cons x .nil)) hEnv (auGdhRecv_noDh_handle S b) v hv
  exact noDhSecretsAuth_of_avoidsDh v.1 hav.2.1

theorem auTGdhRecv_handle_noDh (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : a1g2RecvShadowStTy.denote) (x : authQueryAtomicTy.denote) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhRecvR S b w hw0).handle (.cons s (.cons x .nil))),
      NoDhSecretsAuth v.1 := fun v hv =>
  auGdhRecv_handle_noDh_raw S b _ s x v (auTGdhRecv_handle_gsupp_raw S b hw0 s x hv)

private theorem eB_r {L4 k : ℕ} (x : Bytes)
    (h : x.length ≤ BLen.eval 0 0 0 L4 (BLen.const k)) :
    (BitCodec.encode x).length ≤ 9 * k + 1 := by
  rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len]
  simp only [BLen.eval, BLen.const] at h; omega

private theorem eN_r (k : ℕ) (hk : k ≤ 11) : (BitCodec.encode k).length ≤ 12 := by
  have h1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le k
  have h2 : Nat.log 2 (k + 1) < 4 :=
    Nat.log_lt_of_lt_pow (by positivity) (by omega : k + 1 < 2 ^ 4)
  omega

private theorem eU_r (u : UInt32) : (BitCodec.encode u).length ≤ 32 := by
  rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_uint32_pqxdh_len]

private theorem eOU_r (o : Option UInt32) : (BitCodec.encode o).length ≤ 33 := by
  rcases o with _ | u
  · simp [BitCodec.encode]
  · change (true :: BitCodec.encode u).length ≤ 33
    have := eU_r u; simp only [List.length_cons]; omega

/-- Encoded length of `authRdec r` under `auGdhRecvRespShpK0` (`pt ≤ 932068 + L4`):
at most `9 * L4 + 54 * 30000 + 18 * 932068 + 1500` bits. -/
theorem authRdec_encode_le_of_valLev_recv {L4 : ℕ} (r : authRT.denote)
    (hno : NoDhSecretsAuth r)
    (hv : ValLev 0 0 0 L4 authRespAtomicTy auGdhRecvRespShpK0 r) :
    (BitCodec.encode (authRdec r)).length ≤ 9 * L4 + 54 * 30000 + 18 * 932068 + 1500 := by
  rcases r with u0 | ⟨a, b⟩ | pk | ⟨a, b⟩ | bnd | msg | ⟨dk, rk, ck, msg⟩ | u7 |
      ⟨dk, rk, ck, pt⟩ | dk | ⟨rk, ck⟩ | dh
  · cases u0
    change (BitCodec.encode (0 : Nat)).length ≤ _
    have := eN_r 0 (by decide); omega
  · obtain ⟨ha, hb⟩ := hv
    have e1 := eB_r (L4 := L4) (k := 30000) a ha
    have e2 := eB_r (L4 := L4) (k := 30000) b hb
    change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (a : Bytes) ++
      BitCodec.encode (b : Bytes)).length ≤ _
    have ht := eN_r 1 (by decide)
    simp only [List.length_append]; omega
  · have e1 := eB_r (L4 := L4) (k := 30000) pk hv
    change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (pk : Bytes)).length ≤ _
    have ht := eN_r 2 (by decide)
    simp only [List.length_append]; omega
  · obtain ⟨ha, hb⟩ := hv
    have e1 := eB_r (L4 := L4) (k := 30000) a ha
    have e2 := eB_r (L4 := L4) (k := 30000) b hb
    change (BitCodec.encode (3 : Nat) ++ BitCodec.encode (a : Bytes) ++
      BitCodec.encode (b : Bytes)).length ≤ _
    have ht := eN_r 3 (by decide)
    simp only [List.length_append]; omega
  · obtain ⟨ik, spkId, spk, sig, opk, pqId, pqspk, pqsig⟩ := bnd
    obtain ⟨h1, -, h3, h4, h5, -, h7, h8⟩ := hv
    have e1 := eB_r (L4 := L4) (k := 30000) ik h1
    have e3 := eB_r (L4 := L4) (k := 30000) spk h3
    have e4 := eB_r (L4 := L4) (k := 30000) sig h4
    have e7 := eB_r (L4 := L4) (k := 30000) pqspk h7
    have e8 := eB_r (L4 := L4) (k := 30000) pqsig h8
    have u2 := eU_r spkId
    have u6 := eU_r pqId
    have hopkB : (BitCodec.encode (opk : Option (UInt32 × Bytes))).length ≤ 33 + 9 * 30000 + 1 := by
      rcases opk with _ | ⟨uid, o⟩
      · simp [BitCodec.encode]
      · have ho := eB_r (L4 := L4) (k := 30000) o h5.2
        have hu := eU_r uid
        change (true :: (BitCodec.encode (uid : UInt32) ++ BitCodec.encode (o : Bytes))).length ≤ _
        simp only [List.length_cons, List.length_append]; omega
    change (BitCodec.encode (4 : Nat) ++ (BitCodec.encode (ik : Bytes) ++
      BitCodec.encode (spkId : UInt32) ++ BitCodec.encode (spk : Bytes) ++
      BitCodec.encode (sig : Bytes) ++ BitCodec.encode (opk : Option (UInt32 × Bytes)) ++
      BitCodec.encode (pqId : UInt32) ++ BitCodec.encode (pqspk : Bytes) ++
      BitCodec.encode (pqsig : Bytes))).length ≤ _
    have ht := eN_r 4 (by decide)
    simp only [List.length_append]; omega
  · obtain ⟨⟨ikA, ekA, spkId, opkId, pqId, kem⟩, eph, pq, ae⟩ := msg
    obtain ⟨⟨h1, h2, -, -, -, h6⟩, h7, h8, h9⟩ := hv
    have e1 := eB_r (L4 := L4) (k := 30000) ikA h1
    have e2 := eB_r (L4 := L4) (k := 30000) ekA h2
    have e6 := eB_r (L4 := L4) (k := 30000) kem h6
    have e7 := eB_r (L4 := L4) (k := 30000) eph h7
    have e8 := eB_r (L4 := L4) (k := 932068) pq h8
    have e9 := eB_r (L4 := L4) (k := 932068) ae h9
    have u3 := eU_r spkId
    have u5 := eU_r pqId
    have ho := eOU_r opkId
    change (BitCodec.encode (5 : Nat) ++ ((BitCodec.encode (ikA : Bytes) ++
      BitCodec.encode (ekA : Bytes) ++ BitCodec.encode (spkId : UInt32) ++
      BitCodec.encode (opkId : Option UInt32) ++ BitCodec.encode (pqId : UInt32) ++
      BitCodec.encode (kem : Bytes)) ++ BitCodec.encode (eph : Bytes) ++
      BitCodec.encode (pq : Bytes) ++ BitCodec.encode (ae : Bytes))).length ≤ _
    have ht := eN_r 5 (by decide)
    simp only [List.length_append]; omega
  · obtain ⟨rk0, ck0, pq0⟩ := dk
    obtain ⟨⟨ikA, ekA, spkId, opkId, pqId, kem⟩, eph, pq, ae⟩ := msg
    obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, ⟨h1, h2, -, -, -, h6⟩, h7, h8, h9⟩ := hv
    have d1 := eB_r (L4 := L4) (k := 32) rk0 hd1
    have d2 := eB_r (L4 := L4) (k := 32) ck0 hd2
    have d3 := eB_r (L4 := L4) (k := 32) pq0 hd3
    have dr := eB_r (L4 := L4) (k := 32) rk hrk
    have dc := eB_r (L4 := L4) (k := 30000) ck hck
    have e1 := eB_r (L4 := L4) (k := 30000) ikA h1
    have e2 := eB_r (L4 := L4) (k := 30000) ekA h2
    have e6 := eB_r (L4 := L4) (k := 30000) kem h6
    have e7 := eB_r (L4 := L4) (k := 30000) eph h7
    have e8 := eB_r (L4 := L4) (k := 932068) pq h8
    have e9 := eB_r (L4 := L4) (k := 932068) ae h9
    have u3 := eU_r spkId
    have u5 := eU_r pqId
    have ho := eOU_r opkId
    change (BitCodec.encode (6 : Nat) ++ (BitCodec.encode (rk0 : Bytes) ++
      BitCodec.encode (ck0 : Bytes) ++ BitCodec.encode (pq0 : Bytes)) ++
      BitCodec.encode (rk : Bytes) ++ BitCodec.encode (ck : Bytes) ++
      ((BitCodec.encode (ikA : Bytes) ++ BitCodec.encode (ekA : Bytes) ++
      BitCodec.encode (spkId : UInt32) ++ BitCodec.encode (opkId : Option UInt32) ++
      BitCodec.encode (pqId : UInt32) ++ BitCodec.encode (kem : Bytes)) ++
      BitCodec.encode (eph : Bytes) ++ BitCodec.encode (pq : Bytes) ++
      BitCodec.encode (ae : Bytes))).length ≤ _
    have ht := eN_r 6 (by decide)
    simp only [List.length_append]; omega
  · cases u7
    change (BitCodec.encode (7 : Nat)).length ≤ _
    have := eN_r 7 (by decide); omega
  · obtain ⟨rk0, ck0, pq0⟩ := dk
    obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, hpt⟩ := hv
    have d1 := eB_r (L4 := L4) (k := 32) rk0 hd1
    have d2 := eB_r (L4 := L4) (k := 32) ck0 hd2
    have d3 := eB_r (L4 := L4) (k := 32) pq0 hd3
    have dr := eB_r (L4 := L4) (k := 30000) rk hrk
    have dc := eB_r (L4 := L4) (k := 30000) ck hck
    have dp : (BitCodec.encode (pt : Bytes)).length ≤ 9 * (932068 + L4) + 1 := by
      rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len]
      simp only [ValLev, auGdhRecvRespShpK0, BLen.eval] at hpt; omega
    change (BitCodec.encode (8 : Nat) ++ (BitCodec.encode (rk0 : Bytes) ++
      BitCodec.encode (ck0 : Bytes) ++ BitCodec.encode (pq0 : Bytes)) ++
      BitCodec.encode (rk : Bytes) ++ BitCodec.encode (ck : Bytes) ++
      BitCodec.encode (pt : Bytes)).length ≤ _
    have ht := eN_r 8 (by decide)
    simp only [List.length_append]; omega
  · obtain ⟨rk0, ck0, pq0⟩ := dk
    obtain ⟨hd1, hd2, hd3⟩ := hv
    have d1 := eB_r (L4 := L4) (k := 32) rk0 hd1
    have d2 := eB_r (L4 := L4) (k := 32) ck0 hd2
    have d3 := eB_r (L4 := L4) (k := 32) pq0 hd3
    change (BitCodec.encode (9 : Nat) ++ (BitCodec.encode (rk0 : Bytes) ++
      BitCodec.encode (ck0 : Bytes) ++ BitCodec.encode (pq0 : Bytes))).length ≤ _
    have ht := eN_r 9 (by decide)
    simp only [List.length_append]; omega
  · obtain ⟨hrk, hck⟩ := hv
    have dr := eB_r (L4 := L4) (k := 32) rk hrk
    have dc := eB_r (L4 := L4) (k := 32) ck hck
    change (BitCodec.encode (10 : Nat) ++ BitCodec.encode (rk : Bytes) ++
      BitCodec.encode (ck : Bytes)).length ≤ _
    have ht := eN_r 10 (by decide)
    simp only [List.length_append]; omega
  · exact hno.elim

private theorem envLevCapOk_recvRo9 :
    envLevCapOk (.cons (t := PB 192) auSigQShp.2.2.2.2.2.2.2.2.1
      (.cons auGdhRecvTightStShp (.cons auSigQShp .nil))) = true := by kernel_rfl

private theorem envLevCapOk_recvRo10 :
    envLevCapOk (.cons (t := .prod (PB 32) (PB 32)) auSigQShp.2.2.2.2.2.2.2.2.2.1
      (.cons auGdhRecvTightStShp (.cons auSigQShp .nil))) = true := by kernel_rfl

private theorem compLNOk_recvRo9 (S : Setup) (b : QueryBudget) :
    compLNOk (a1gRecvLiftA1gArm (a1gArm_roQuery (AuthKindFuels.ofBudget S b))) = true := by
  kernel_rfl

private theorem compLNOk_recvRo10 (S : Setup) (b : QueryBudget) :
    compLNOk (a1gRecvLiftA1gArm (a1gArm_roRootQueryH (AuthKindFuels.ofBudget S b))) = true := by
  kernel_rfl

set_option maxHeartbeats 400000 in
theorem auTGdhRecv_respStep (S : Setup) (b : QueryBudget) {w q_cap c0 c1 n : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (hqn : q_cap ≤ n) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ q_cap)
    {s : a1g2RecvShadowStTy.denote} (hR : AuTGdhRecvReach2 S b q_cap c0 c1 s) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhRecvR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
        if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000 := by
  intro v hv
  have hno := auTGdhRecv_handle_noDh S b hw0 s _ v hv
  have hN0 : auTGdhRecvN0 S b q_cap ≤ auTGdhRecvN0 S b q_cap + (c0 + c1) * auTGdhRecvD S b :=
    Nat.le_add_right _ _
  split_ifs with h0
  · have htV := (auTGdhRecv_tightHdl S b hw0 hL t ht hN0 hR.1 hR.2 v hv).1
    have hlen := authRdec_encode_le_of_valLev_recv v.1 hno htV
    change (BitCodec.encode (authRdec v.1)).length ≤ _
    have h9 : 9 * (q_cap / 9) ≤ q_cap := Nat.mul_div_le q_cap 9
    omega
  · have hraw := auTGdhRecv_handle_gsupp_raw S b hw0 s _ hv
    obtain ⟨L1, L2, L3, hsum, hxV⟩ := auTGdh_qencLev S t ht
    have hxN := NatLN.mono ((qcap_setup_le_recvN0 S b q_cap).trans hN0) _ (auTGdh_qencLN S t ht)
    have armSound : ∀ {u : Ty pqAtomicSig}
        (qs : Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.TyLev u)
        (a : Comp pqAtomicOps pqAuthSigAndDdhIface (u :: [a1g2RecvShadowStTy, authQueryAtomicTy])
          (.prod authRespAtomicTy a1g2RecvShadowStTy)) (y : u.denote),
        CheckPostGen 932068 false (.cons qs (.cons auGdhRecvTightStShp (.cons auSigQShp .nil))) a
          auGdhRecvRoHdlPostShp →
        envLevCapOk (.cons qs (.cons auGdhRecvTightStShp (.cons (t := authQueryAtomicTy) auSigQShp .nil))) = true →
        compLNOk a = true →
        ValLev L1 L2 L3 (q_cap / 9) u qs y →
        NatLN (auTGdhRecvN0 S b q_cap + (c0 + c1) * auTGdhRecvD S b) u y →
        wireEval (clampIn1 (a1g2RecvKindProgH S b)).handle
            (.cons s (.cons ((authCodec S).qenc t) .nil)) =
          wireEval a (.cons y (.cons s (.cons ((authCodec S).qenc t) .nil))) →
        ∀ v' ∈ gsupp pqAuthSigAndDdhIface
            (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
            (wireEval (clampIn1 (a1g2RecvKindProgH S b)).handle
              (.cons s (.cons ((authCodec S).qenc t) .nil))),
          ValLev 0 0 0 (q_cap / 9) authRespAtomicTy (auGdhRespShpK 0 0) v'.1 := by
      intro u qs a y hchk hcap hln hyV hyN heq v' hv'
      rw [heq] at hv'
      let N' := (auTGdhRecvN0 S b q_cap + (c0 + c1) * auTGdhRecvD S b) + 9000000000 +
        10 * (q_cap / 9) + sumCapsComp a
      obtain ⟨w', hM, hio⟩ := exists_bigW
        (9 * (4000000 + 10 * (q_cap / 9)) + 512 + (N' + compDelta a + 1) +
          (4000000 + 10 * (q_cap / 9) + 16))
      have hio' : opFitsK * w' * (16 * (w' + 4000000 + 10 * (q_cap / 9) + 16) + 1) < 2 ^ w' :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hio
      have hb' : Fits w' (9 * (4000000 + 10 * (q_cap / 9)) + 512) := lt_of_le_of_lt (by omega) hM
      have hNF' : Fits w' (N' + compDelta a + 1) := lt_of_le_of_lt (by omega) hM
      have hNN : auTGdhRecvN0 S b q_cap + (c0 + c1) * auTGdhRecvD S b ≤ N' := by omega
      obtain ⟨H1, -, -⟩ := CheckPostGen.sound (w := w') (L := q_cap / 9) (L4 := q_cap / 9)
        (by norm_num) hL (by omega) (by omega) (by omega) le_rfl hsum hb' hio' false
        auGdh_capSend (fun _ => le_rfl) hchk
        (.cons y (.cons s (.cons ((authCodec S).qenc t) .nil))) N' (by omega) hNF' hcap
        ⟨hyV, valLev_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl _ _ hR.2, hxV, trivial⟩
        ⟨NatLN.mono hNN _ hyN, NatLN.mono hNN _ hR.1.2, NatLN.mono hNN _ hxN, trivial⟩ hln
      exact (H1 v' hv').1.1
    have hro : ValLev 0 0 0 (q_cap / 9) authRespAtomicTy (auGdhRespShpK 0 0) v.1 := by
      cases t with
      | roQuery sec =>
          have hyV : ValLev L1 L2 L3 (q_cap / 9) (PB 192) auSigQShp.2.2.2.2.2.2.2.2.1 sec := hxV
          have hyN : NatLN (auTGdhRecvN0 S b q_cap + (c0 + c1) * auTGdhRecvD S b) (PB 192) sec := hxN
          exact armSound (u := PB 192) _ _ sec (auGdhRecv_checkPostGenRo_arm9 S b) envLevCapOk_recvRo9
            (compLNOk_recvRo9 S b) hyV hyN (wireEval_dispatchAuthQ_ro (qE := .v1) rfl) v hraw
      | roRootQuery rk dh =>
          have hyV : ValLev L1 L2 L3 (q_cap / 9) (.prod (PB 32) (PB 32))
              auSigQShp.2.2.2.2.2.2.2.2.2.1 (rk, dh) := hxV
          have hyN : NatLN (auTGdhRecvN0 S b q_cap + (c0 + c1) * auTGdhRecvD S b)
              (.prod (PB 32) (PB 32)) (rk, dh) := hxN
          exact armSound (u := .prod (PB 32) (PB 32)) _ _ (rk, dh) (auGdhRecv_checkPostGenRo_arm10 S b)
            envLevCapOk_recvRo10 (compLNOk_recvRo10 S b) hyV hyN
            (wireEval_dispatchAuthQ_roRoot (qE := .v1) rfl) v hraw
      | _ => dsimp only [authGame, authQueryKind] at h0; exact absurd rfl h0
    have hlen := authRdec_encode_le_of_valLev (k30 := 0) (kMax := 0) (L4 := q_cap / 9) v.1 hno hro
    change (BitCodec.encode (authRdec v.1)).length ≤ _
    omega

/-! ## §6. Tight `costAtS`, `hp ≤ hm`, and Per-Phase `nq_le` -/

private theorem compRoTagB_compRename' {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compRoTagB (compRename ξ c) = compRoTagB c := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compRename, compRoTagB]; rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [compRename, compRoTagB]; exact ih _

private theorem queriesIn_of_compRoTagB' {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (h : compRoTagB c = true) :
    Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost.TightRoAuthSigDdhTag c := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query g _ =>
      rcases g with (pt | fm) | (m | ⟨⟩)
      · cases pt with
        | sigSign m | sigVerify m =>
            change m.val ≤ tightWidths.sig.val; exact of_decide_eq_true h
        | hkdfDerive96 m =>
            change m.val ≤ tightWidths.hkdf.val; exact of_decide_eq_true h
        | _ => trivial
      · cases fm
        case rootCreateChain => trivial
        all_goals exact absurd h Bool.false_ne_true
      · change m.val ≤ tightWidths.sig.val; exact of_decide_eq_true h
      · trivial
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compRoTagB, Bool.and_eq_true] at h; exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

private theorem costAtS_canonKiTruncC_caseSum_inl' {Γ : List (Ty pqAtomicSig)}
    {a b t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.sum a b))
    (l : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: Γ) t)
    (r : Comp pqAtomicOps pqAuthSigAndDdhIface (b :: Γ) t)
    (ρ : Env Γ) (x : a.denote) (hx : e.eval ρ = .inl x)
    (hl : costAtS (canonAuTruncC tightWidths l) (.cons x ρ) ≤ 58 * costAtS l (.cons x ρ)) :
    costAtS (canonAuTruncC tightWidths (.caseSum e l r)) ρ ≤
      58 * costAtS (.caseSum e l r) ρ := by
  dsimp only [canonAuTruncC, mapQueryComp, costAtS] at hl ⊢
  rw [hx]; dsimp only; omega

private theorem costAtS_canonKiTruncC_caseSum_inr' {Γ : List (Ty pqAtomicSig)}
    {a b t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.sum a b))
    (l : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: Γ) t)
    (r : Comp pqAtomicOps pqAuthSigAndDdhIface (b :: Γ) t)
    (ρ : Env Γ) (y : b.denote) (hy : e.eval ρ = .inr y)
    (hr : costAtS (canonAuTruncC tightWidths r) (.cons y ρ) ≤ 58 * costAtS r (.cons y ρ)) :
    costAtS (canonAuTruncC tightWidths (.caseSum e l r)) ρ ≤
      58 * costAtS (.caseSum e l r) ρ := by
  dsimp only [canonAuTruncC, mapQueryComp, costAtS] at hr ⊢
  rw [hy]; dsimp only; omega

private theorem compRoTagB_liftA1gArm {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy))
    (h : compRoTagB arm = true) :
    compRoTagB (a1gRecvLiftA1gArm arm) = true := by
  simp only [a1gRecvLiftA1gArm, compRoTagB, compRoTagB_compRename', h, Bool.and_self]

/-- Tight per-kind `35 * costAtS` bounds for `canonAuTGdhRecvR`:
kind 0 `≤ 10850 * cOn`, kind 1 `≤ 2030 * cOff`. -/
theorem auTGdhRecv_costAtS_le_tight (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : a1g2RecvShadowStTy.denote) (t : AuthQuery S) :
    (authQueryKind t = 0 →
      35 * costAtS (canonAuTGdhRecvR S b w hw).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      10850 * (gdhRecvSplitNums S b).gdh.cOn) ∧
    (authQueryKind t = 1 →
      35 * costAtS (canonAuTGdhRecvR S b w hw).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      2030 * (gdhRecvSplitNums S b).gdh.cOff) := by
  let cert := a1g2RecvKindProgH_splitCert S b
  have hT := (a1g2RecvH_inRange S b).handle
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have hmul : costAtS (canonAuTGdhRecvR S b w hw).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
        310 * costAtS (a1g2RecvKindProgH S b).handle
          (.cons st (.cons ((authCodec S).qenc t) .nil)) := by
      dsimp only [canonAuTGdhRecvR, reSampR]
      rw [costAtS_reSampC]
      exact canonAuKiTruncC_costAtS_le _ hT _
    have hc := cert.on_le st t h0
    change 35 * _ ≤ 10850 * cert.cOn
    omega
  · have hmul : costAtS (canonAuTGdhRecvR S b w hw).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
        58 * costAtS (a1g2RecvKindProgH S b).handle
          (.cons st (.cons ((authCodec S).qenc t) .nil)) := by
      dsimp only [canonAuTGdhRecvR, reSampR, canonAuTruncR, mapQueryRed, clampIn1]
      rw [costAtS_reSampC]
      dsimp only [a1g2RecvKindProgH, a1g2RecvKindHandleH, dispatchAuthQ, authCodec]
      cases t with
      | roQuery sec =>
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inl' _ _ _ _ _ rfl ?_
          exact canonKiTruncC_ro_costAtS_le _
            (queriesIn_of_compRoTagB' _
              (by rw [compRoTagB_compRename']; exact compRoTagB_liftA1gArm _ rfl)) _
      | roRootQuery rk dh =>
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr' _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inl' _ _ _ _ _ rfl ?_
          exact canonKiTruncC_ro_costAtS_le _
            (queriesIn_of_compRoTagB' _
              (by rw [compRoTagB_compRename']; exact compRoTagB_liftA1gArm _ rfl)) _
      | _ => simp [authQueryKind] at h1
    have hc := cert.off_le st t h1
    change 35 * _ ≤ 2030 * cert.cOff
    omega

/-- Closed `pqCanon1HpOffOn ≤ pqCanonHm` for `canonAuTGdhRecvR`. -/
theorem auTGdhRecv_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    pqCanon1HpOffOn w (authNIO n) (canonAuTGdhRecvR S b w hw0).init.cost
      (canonAuTGdhRecvR S b w hw0).finish.cost
      (gdhRecvFuels S b n).gdhXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (gdhRecvSplitNums S b).gdh c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  have hT := a1g2RecvH_inRange S b
  let hSp := a1g2RecvKindProgH_splitCert S b
  have hTc := redQueriesIn_clampIn1 _ _ hT
  have hi0 := cost_clampPhase1_le (a1g2RecvKindProgH S b).init
  have hct : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampTypeCost
      (.prod (PB 32) (PB 32)) ≤ 10000 := by
    dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampTypeCost,
      Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampExprCost, PB]
    decide
  refine canon1_hp_le_hm_offOn S b hw0 (authNIO_ge_n n) hq192
    (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide)
    (by dsimp only [gdhRecvFuels,
          Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels.canonAuthNatFuels]; omega)
    (gdhRecvSplitNums S b).gdh ?_ hSp.split_le
  dsimp only [canonAuTGdhRecvR, reSampR]
  rw [cost_reSampC, cost_reSampC]
  have hi := canonAuKiTruncC_cost_le _ hTc.init
  have hf := canonAuKiTruncC_cost_le _ hT.finish
  have hf0 := hSp.fix_le
  dsimp only [canonAuTruncR, mapQueryRed, canonAuTruncC, clampIn1] at hi hf ⊢
  change 35 * (_ + _) ≤ 10850 * hSp.cFix + 200000000
  omega

private theorem canonKiTruncC_queries_unit'
    (W : Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.CanonWidths) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t),
      (canonAuTruncC W c).queries (fun _ => 1) (fun _ => 0) =
        c.queries (fun _ => 1) (fun _ => 0)
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query g e => by
      rcases g with (pt | fm) | (m | ⟨⟩)
      · cases pt
        case isCanonical => rfl
        all_goals
          exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc.canonKiTruncC_queries
            W (wt := fun _ => 1) (ws := fun _ => 0) (fun _ => rfl) (fun _ => rfl)
            (.query (Sum.inl (Sum.inl _)) e)
      · exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc.canonKiTruncC_queries
          W (wt := fun _ => 1) (ws := fun _ => 0) (fun _ => rfl) (fun _ => rfl)
          (.query (Sum.inl (Sum.inr fm)) e)
      · exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc.canonKiTruncC_queries
          W (wt := fun _ => 1) (ws := fun _ => 0) (fun _ => rfl) (fun _ => rfl)
          (.query (Sum.inr (Sum.inl m)) e)
      · rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      have ih1 := canonKiTruncC_queries_unit' W c; have ih2 := canonKiTruncC_queries_unit' W k
      dsimp only [canonAuTruncC] at ih1 ih2 ⊢; simp [mapQueryComp, Comp.queries, ih1, ih2]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      have ih := canonKiTruncC_queries_unit' W b
      dsimp only [canonAuTruncC] at ih ⊢; simp [mapQueryComp, Comp.queries, ih]

private theorem queries_a1gRecvLiftA1gArm_eq {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy))
    (wQ : pqAuthSigAndDdhIface.Tag → ℕ) :
    (a1gRecvLiftA1gArm arm).queries wQ samplerZeroQueryWeight =
      arm.queries wQ samplerZeroQueryWeight :=
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost.a1gRecvLiftA1gArm_queries
    arm wQ

theorem auTGdhRecv_init_nq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (uv : Bytes × Bytes) :
    IsQueryBoundP
      (wireEval (canonAuTGdhRecvR S b w hw).init (.cons uv .nil))
      (fun q => q.isRight = true)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) := by
  have h0 : (a1g2RecvKindInit S b).queries (fun _ => 1) (fun _ => 0) = 0 := by
    have hp := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost.a1g2RecvKindInit_queries_zero
      S b authChalIfacePrimQueryWeight _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
      tlAuthSigDdh_primW
    have hs := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost.a1g2RecvKindInit_queries_zero
      S b authChalIfaceSigQueryWeight _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
      Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh_sigW
    have hd := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost.a1g2RecvKindInit_queries_zero
      S b authChalIfaceDdhQueryWeight _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
      Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh_ddhW
    have hu := pqAuthSigDdh_queries_unit_le (a1g2RecvKindInit S b)
    omega
  refine (wireEval_isQueryBoundP_nq _ _).mono ?_
  change (reSampC (pqBaseSampFn w hw)
    (canonAuTruncC tightWidths (clampIn1 (a1g2RecvKindProgH S b)).init)).queries (fun _ => 1) (fun _ => 0) ≤ _
  rw [reSampC_queries_unit, canonKiTruncC_queries_unit']
  change (clampPhase1 (a1g2RecvKindInit S b)).queries (fun _ => 1) (fun _ => 0) ≤ _
  rw [clampPhase1_queries_unit, h0]
  exact Nat.zero_le _

set_option linter.unusedSimpArgs false in
theorem auTGdhRecv_finish_nq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (s : a1g2RecvShadowStTy.denote) (bv : Bool) :
    IsQueryBoundP
      (wireEval (canonAuTGdhRecvR S b w hw).finish (.cons s (.cons bv .nil)))
      (fun q => q.isRight = true)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) := by
  let F := AuthKindFuels.ofBudget S b
  have hSig := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost.a1g2RecvKindFinish_sig_eq S b
  have hDdh : (a1g2RecvKindFinish S b).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      F.M_off + F.M_dh + F.M_sess := by
    have hLift := liftGdh1_queries_eq (fgExtractM5RecvK S F)
      (.pair (.fst (.fst (.fst (.v0 : Expr pqAtomicOps [a1g2RecvShadowStTy, .bool] _)))) (.snd (.snd .v0)))
      authChalIfaceDdhQueryWeight
    change (liftGdh1 (fgExtractM5RecvK S F) _).queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ _
    rw [hLift]
    refine (mapComp_queries_le tlAuthSigDdh
      _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight (fun _ => 0)
      authChalIfaceDdhQueryWeight Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthSigDdh_ddhW _).trans ?_
    simp only [fgExtractM5RecvK, initSendRecDh1CandK,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp, Comp.liftChal,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMap2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.logScan2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.respCand2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mapMV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.foldMV,
      Comp.iteC, Comp.letC, Comp.caseOptC, Comp.findBoundedM, Comp.mapBoundedM, Comp.foldBoundedM,
      Comp.queryPrimC, Comp.queryChal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
      _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight, Comp.queries,
      Nat.add_zero, Nat.zero_add, Nat.zero_max, Nat.max_zero]
    omega
  have hPrim : (a1g2RecvKindFinish S b).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      4 * F.M_dh + 2 * F.M_sess + 2 := by
    have hLift := liftGdh1_queries_eq (fgExtractM5RecvK S F)
      (.pair (.fst (.fst (.fst (.v0 : Expr pqAtomicOps [a1g2RecvShadowStTy, .bool] _)))) (.snd (.snd .v0)))
      authChalIfacePrimQueryWeight
    change (liftGdh1 (fgExtractM5RecvK S F) _).queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ _
    rw [hLift]
    refine (mapComp_queries_le tlAuthSigDdh
      _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (fun _ => 0)
      authChalIfacePrimQueryWeight tlAuthSigDdh_primW _).trans ?_
    simp [fgExtractM5RecvK, initSendRecDh1CandK,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp, Comp.liftChal,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMap2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.logScan2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.respCand2C,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mapMV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.foldMV,
      Comp.iteC, Comp.letC, Comp.caseOptC, Comp.findBoundedM, Comp.mapBoundedM, Comp.foldBoundedM,
      Comp.queryPrimC, Comp.queryChal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
      _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight, Comp.queries]
    repeat' first
      | simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
      | simp (discharger := clear *- ; omega) only [Nat.max_eq_left]
    omega
  have hu := pqAuthSigDdh_queries_unit_le (a1g2RecvKindFinish S b)
  refine (wireEval_isQueryBoundP_nq _ _).mono ?_
  change (reSampC (pqBaseSampFn w hw)
    (canonAuTruncC tightWidths (a1g2RecvKindFinish S b))).queries (fun _ => 1) (fun _ => 0) ≤
    min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot))
  rw [reSampC_queries_unit, canonKiTruncC_queries_unit']
  have hfin1 : (a1g2RecvKindFinish S b).queries (fun _ => 1) (fun _ => 0) ≤
      F.M_off + 5 * F.M_dh + 3 * F.M_sess + 2 := le_trans hu (by omega)
  refine hfin1.trans (le_min ?_ ?_)
  · have hOff : F.M_off ≤ b.q_total := Nat.min_le_right _ _
    have hDh : F.M_dh ≤ min b.q_total S.N_dh :=
      le_min (le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)) (Nat.min_le_right _ _)
    have hSess : F.M_sess ≤ min b.q_total S.N_sess_tot :=
      le_min (le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)) (Nat.min_le_right _ _)
    have hTerm1 : F.M_off + 2 ≤
        (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (b.q_total + 1) * (b.q_total + 1) := by
      have h1 : F.M_off + 2 ≤ 2 * (b.q_total + 1) := by omega
      have h2 : 2 * (b.q_total + 1) ≤ (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (b.q_total + 1) :=
        Nat.mul_le_mul_right _ (by decide)
      have h3 : (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (b.q_total + 1) ≤
          (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (b.q_total + 1) * (b.q_total + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      exact h1.trans (h2.trans h3)
    have hTerm2 : 5 * F.M_dh + 3 * F.M_sess ≤
        2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) := by
      have hsum : 5 * F.M_dh + 3 * F.M_sess ≤
          5 * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) := by omega
      exact hsum.trans (Nat.mul_le_mul_right _ (by omega))
    unfold stepCostBudgetRAM; dsimp only; rw [Nat.add_assoc]
    have := Nat.add_le_add hTerm1 hTerm2
    omega
  · unfold stepCostBudgetSplitRAM; dsimp only [F, AuthKindFuels.ofBudget]
    set mOn := min b.q_on b.q_total
    set mOff := min (b.q_ro + b.q_roRoot) b.q_total
    have h1 : 2 ≤ (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (mOn + 1) * (mOn + 1) := by
      have hc : 2 ≤ (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) := by decide
      have hm1 : 2 ≤ (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (mOn + 1) :=
        hc.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos mOn))
      exact hm1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos mOn))
    have h3 : mOff ≤ 2 ^ 13 * (mOff + mOn) * ((Nat.log 2 (mOff + 2 * mOn + 1) + 1) + 4) := by
      have ha : mOff ≤ mOff + mOn := Nat.le_add_right _ _
      have hb : 1 ≤ (Nat.log 2 (mOff + 2 * mOn + 1) + 1) + 4 := by omega
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 13) ha) hb
      omega
    have h4 : 5 * min mOn S.N_dh + 3 * min mOn S.N_sess_tot ≤
        2 ^ 15 * (mOn + 1) * (min mOn S.N_dh + min mOn S.N_sess_tot) := by
      have hm : 5 * (min mOn S.N_dh + min mOn S.N_sess_tot) ≤
          2 ^ 15 * (mOn + 1) * (min mOn S.N_dh + min mOn S.N_sess_tot) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    omega

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem a1gRecvArm_sendH_prim_le_M (S : Setup) (b : QueryBudget) (opk : Bool) :
    (a1gRecvArm_sendH S (AuthKindFuels.ofBudget S b) opk).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      45 + 24 * (AuthKindFuels.ofBudget S b).M_dh := by
  let F := AuthKindFuels.ofBudget S b
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hLiftQp := liftGdh1_queries_eq (fgM5RecvSendShadowLegCH S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps
      [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authSendQAtomicTy,
       a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxSessSliceE (.snd (.fst .v1)))
        (.pair (.snd .v1) .v0))) authChalIfacePrimQueryWeight
  have hprim0 : (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
      (fgM5RecvSendShadowLegCH S F opk)).queries
      _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (fun _ => 0) ≤
      45 + 18 * min F.K_on S.N_dh + 6 * F.M_dh := by
    cases opk <;> (
      simp [fgM5RecvSendShadowLegCH, fgM5RecvSendShadowCH,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp, Comp.liftChal,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.patchWithShadowC,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.rootPatchWithShadowC,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.sampleRootPair64LegC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.entryMatchesC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqOptC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideOptC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkHC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkHC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.koskBundleOkPowsHC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.resolveSigPkHC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.lookupSpkSkC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameSpkC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isGameOpkC,
        checkBundleProvExactGdhCH, checkBundleSpkHonIdealGdhCH,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv.sampleMsgKeys80GdhC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseSumV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.anyMV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mapMV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.foldMV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
        Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM,
        Comp.mapBoundedM, Comp.foldBoundedM, Comp.sampleBytes32C, Comp.sampleDrKey96C,
        Comp.queryPrim, Comp.queryPrimC, Comp.queryChal,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
        _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight, Comp.queries]
      omega)
  have hmap := mapComp_queries_le tlAuthSigDdh
    _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (fun _ => 0)
    authChalIfacePrimQueryWeight tlAuthSigDdh_primW
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
      (fgM5RecvSendShadowLegCH S F opk))
  dsimp only [a1gRecvArm_sendH, Comp.queries]
  rw [hLiftQp, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]
  rw [hMdh] at hprim0
  change _ ≤ 45 + 24 * F.M_dh
  exact hmap.trans (by omega)

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem a1gRecvArm_recvH_prim_le_M (S : Setup) (b : QueryBudget) (opk : Bool) :
    (a1gRecvArm_recvH S (AuthKindFuels.ofBudget S b) opk).queries
      authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      45 + 6 * (AuthKindFuels.ofBudget S b).M_dh + 10 * (AuthKindFuels.ofBudget S b).M_sess := by
  let F := AuthKindFuels.ofBudget S b
  have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hSendLe : min F.K_on S.N_send_tot ≤ F.M_sess := by
    have hK : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
    have hS : S.N_send_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
    change min F.K_on S.N_send_tot ≤ min F.M_on S.N_sess_tot; omega
  have hLiftQp := liftGdh1_queries_eq (fgM5RecvShadowBH S F opk)
    (.pair (.snd (.fst (.fst (.fst (.v1 : Expr pqAtomicOps
      [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy,
       a1g2RecvShadowStTy, authQueryAtomicTy] _)))))
      (.pair (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.auxSessSliceE (.snd (.fst .v1)))
        (.pair (.snd .v1) .v0))) authChalIfacePrimQueryWeight
  have hprim0 : (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
      (fgM5RecvShadowBH S F opk)).queries
      _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (fun _ => 0) ≤
      45 + 6 * min F.K_on S.N_dh + 10 * min F.K_on S.N_send_tot := by
    cases opk <;> (
      simp [fgM5RecvShadowBH, fgM5RecvShadowCH,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp, Comp.liftChal,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.patchWithShadowC,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.rootPatchWithShadowC,
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.sampleRootPair64LegC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.entryMatchesC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqOptC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.ddhEqC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.twoSideOptC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkSecretPosC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mkPairPosC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isAdvPowsC,
        koskSenderOkPowsHC, matchIdealAuthHandshakePreC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseSumV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findMV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.anyMV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.mapMV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.foldMV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
        Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM,
        Comp.mapBoundedM, Comp.foldBoundedM, Comp.sampleBytes32C, Comp.sampleDrKey96C,
        Comp.queryPrim, Comp.queryPrimC, Comp.queryChal,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Comp.queryDdh,
        _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight, Comp.queries]
      omega)
  have hmap := mapComp_queries_le tlAuthSigDdh
    _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (fun _ => 0)
    authChalIfacePrimQueryWeight tlAuthSigDdh_primW
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
      (fgM5RecvShadowBH S F opk))
  dsimp only [a1gRecvArm_recvH, Comp.queries]
  rw [hLiftQp, Nat.add_zero, Nat.max_eq_right (Nat.zero_le _)]
  rw [hMdh] at hprim0
  change _ ≤ 45 + 6 * F.M_dh + 10 * F.M_sess
  exact hmap.trans (by omega)

set_option maxHeartbeats 400000 in
/-- Per-kind `.isRight` query-count bound (`≤ pqCanonQKind`) on `canonAuTGdhRecvR.handle`. -/
theorem auTGdhRecv_handle_nq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (s : a1g2RecvShadowStTy.denote) (t : AuthQuery S) (kk : Fin 2)
    (hkk : authQueryKind t = kk.val) :
    IsQueryBoundP
      (wireEval (canonAuTGdhRecvR S b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
      (fun q => q.isRight = true)
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk) := by
  let f : SampFn pqAuthSigAndDdhIface := pqBaseSampFn w hw
  let F := AuthKindFuels.ofBudget S b
  have hKOn : F.K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  have hMdh : min F.K_on S.N_dh = min (min b.q_on b.q_total) S.N_dh :=
    AuthKindFuels.min_K_on_N_dh S b
  have hMdh' : F.M_dh = min F.K_on S.N_dh := (AuthKindFuels.min_K_on_N_dh S b).symm
  have hMsess : F.M_sess = min (min b.q_on b.q_total) S.N_sess_tot := rfl
  have hKRo : F.K_ro ≤ min (b.q_ro + b.q_roRoot) b.q_total + min b.q_on b.q_total :=
    Nat.min_le_right _ _
  have hArm0 : ∀ {Γ : List (Ty pqAtomicSig)}
      (arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ (.prod (authCodec S).R a1g2RecvShadowStTy)),
      arm.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤
        174 + 30 * min F.K_on S.N_dh + 10 * F.M_sess →
      arm.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 →
      arm.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 5 * F.K_ro + 20 →
      Comp.queries (I := pqAuthSigAndDdhIface) (fun _ => 1) (fun _ => 0) arm ≤
        pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 := by
    intro _ arm hp hs hd
    refine (pqAuthSigDdh_queries_unit_le arm).trans ?_
    dsimp only [pqCanonQKind, Matrix.cons_val_zero]; omega
  have hArm1 : ∀ {Γ : List (Ty pqAtomicSig)}
      (arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ (.prod (authCodec S).R a1g2RecvShadowStTy)),
      arm.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 →
      arm.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight = 0 →
      arm.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * F.K_on →
      Comp.queries (I := pqAuthSigAndDdhIface) (fun _ => 1) (fun _ => 0) arm ≤
        pqCanonQKind S b (b.q_ro + b.q_roRoot) 1 := by
    intro _ arm hp hs hd
    refine (pqAuthSigDdh_queries_unit_le arm).trans ?_
    dsimp only [pqCanonQKind, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]; omega
  change IsQueryBoundP
    (wireEval (reSampC f (canonAuTruncC tightWidths (a1g2RecvKindHandleH S b)))
      (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (fun q => q.isRight = true)
    (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk)
  have hPre : ∀ {Γ : List (Ty pqAtomicSig)}
      (arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ (.prod (authCodec S).R a1g2RecvShadowStTy))
      (ρ : Env Γ) (B : ℕ), arm.queries (fun _ => 1) (fun _ => 0) ≤ B →
      IsQueryBoundP (wireEval (reSampC f (canonAuTruncC tightWidths arm)) ρ)
        (fun q => q.isRight = true) B := by
    intro _ arm ρ B hB
    exact (wireEval_isQueryBoundP_nq _ _).mono (by rw [reSampC_queries_unit, canonKiTruncC_queries_unit']; exact hB)
  have hPreR : ∀ {Γ Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a)
      (arm : Comp pqAtomicOps pqAuthSigAndDdhIface Γ (.prod (authCodec S).R a1g2RecvShadowStTy))
      (ρ : Env Δ) (B : ℕ), arm.queries (fun _ => 1) (fun _ => 0) ≤ B →
      IsQueryBoundP (wireEval (reSampC f (canonAuTruncC tightWidths (compRename ξ arm))) ρ)
        (fun q => q.isRight = true) B := by
    intro _ _ ξ arm ρ B hB
    exact hPre _ ρ B (by rw [compRename_queries]; exact hB)
  cases t with
  | initPrin u =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      refine hPre (a1gRecvLiftA1gArm (a1gArm_initPrin F)) _ _ (hArm0 _ ?_ ?_ ?_)
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfacePrimQueryWeight).le.trans
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_initPrin_prim_le S F).trans (by omega))
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfaceSigQueryWeight).le.trans
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_initPrin_sig_le F)
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfaceDdhQueryWeight).le.trans
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_initPrin_ddh_le F).trans (by omega))
  | corruptIK u =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      refine hPreR _ (a1gRecvLiftA1gArm (a1gArm_corrupt F)) _ _ (hArm0 _ ?_ ?_ ?_)
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfacePrimQueryWeight).le.trans
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_corrupt_prim_le S F).trans (by omega))
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfaceSigQueryWeight).le.trans
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_corrupt_sig_le F)
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfaceDdhQueryWeight).le.trans
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_corrupt_ddh_le F).trans (by omega))
  | genSPK u j =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      refine hPreR _ (a1gRecvLiftA1gArm (a1gArm_genSPKH F)) _ _ (hArm0 _ ?_ ?_ ?_)
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfacePrimQueryWeight).le.trans
          ((a1gArm_genSPKH_prim_le F).trans (by omega))
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfaceSigQueryWeight).le.trans
          (Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH.a1gArm_genSPKH_sig_le F)
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfaceDdhQueryWeight).le.trans
          ((Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH.a1gArm_genSPKH_ddh_le F).trans (by omega))
  | genOPK u j o =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      refine hPreR _ (a1gRecvLiftA1gArm (a1gArm_genOPK F)) _ _ (hArm0 _ ?_ ?_ ?_)
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfacePrimQueryWeight).le.trans
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_genOPK_prim_le S F).trans (by omega))
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfaceSigQueryWeight).le.trans
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_genOPK_sig_le F)
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfaceDdhQueryWeight).le.trans
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_genOPK_ddh_le F).trans (by omega))
  | sendOPK u i bnd m0 m1 =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      obtain ⟨-, hddh, hsig, -⟩ :=
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost.a1gRecvArm_sendH_bounds S b true
      change _ ≤ 5 * F.K_ro at hddh
      have hp := a1gRecvArm_sendH_prim_le_M S b true
      change _ ≤ 45 + 24 * F.M_dh at hp
      exact hPreR _ (a1gRecvArm_sendH S F true) _ _ (hArm0 _ (hp.trans (by rw [hMdh']; omega))
        (by exact Nat.le_trans (le_of_eq hsig) (Nat.zero_le 2)) (hddh.trans (by omega)))
  | sendNoOPK u i bnd m0 m1 =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      obtain ⟨-, hddh, hsig, -⟩ :=
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost.a1gRecvArm_sendH_bounds S b false
      change _ ≤ 5 * F.K_ro at hddh
      have hp := a1gRecvArm_sendH_prim_le_M S b false
      change _ ≤ 45 + 24 * F.M_dh at hp
      exact hPreR _ (a1gRecvArm_sendH S F false) _ _ (hArm0 _ (hp.trans (by rw [hMdh']; omega))
        (by exact Nat.le_trans (le_of_eq hsig) (Nat.zero_le 2)) (hddh.trans (by omega)))
  | recvOPK k j o msg =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      obtain ⟨-, hddh, hsig, -⟩ :=
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost.a1gRecvArm_recvH_bounds S b true
      change _ ≤ 5 * F.K_ro at hddh
      have hp := a1gRecvArm_recvH_prim_le_M S b true
      change _ ≤ 45 + 6 * F.M_dh + 10 * F.M_sess at hp
      exact hPreR _ (a1gRecvArm_recvH S F true) _ _ (hArm0 _ (hp.trans (by rw [hMdh']; omega))
        (by exact Nat.le_trans (le_of_eq hsig) (Nat.zero_le 2)) (hddh.trans (by omega)))
  | recvNoOPK k j l msg =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      obtain ⟨-, hddh, hsig, -⟩ :=
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost.a1gRecvArm_recvH_bounds S b false
      change _ ≤ 5 * F.K_ro at hddh
      have hp := a1gRecvArm_recvH_prim_le_M S b false
      change _ ≤ 45 + 6 * F.M_dh + 10 * F.M_sess at hp
      exact hPreR _ (a1gRecvArm_recvH S F false) _ _ (hArm0 _ (hp.trans (by rw [hMdh']; omega))
        (by exact Nat.le_trans (le_of_eq hsig) (Nat.zero_le 2)) (hddh.trans (by omega)))
  | roQuery sec =>
      fin_cases kk; · simp [authQueryKind] at hkk
      refine hPreR _ (a1gRecvLiftA1gArm (a1gArm_roQuery F)) _ _ (hArm1 _ ?_ ?_ ?_)
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfacePrimQueryWeight).le.trans
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo.a1gArm_roQuery_prim_le F).trans (by decide))
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfaceSigQueryWeight).trans
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo.a1gArm_roQuery_sig_eq F)
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfaceDdhQueryWeight).le.trans
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo.a1gArm_roQuery_ddh_le F)
  | roRootQuery rk dh =>
      fin_cases kk; · simp [authQueryKind] at hkk
      refine hPreR _ (a1gRecvLiftA1gArm (a1gArm_roRootQueryH F)) _ _ (hArm1 _ ?_ ?_ ?_)
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfacePrimQueryWeight).le.trans
          ((Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH.a1gArm_roRootQueryH_prim_le F).trans (by omega))
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfaceSigQueryWeight).trans
          (Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH.a1gArm_roRootQueryH_sig_eq F)
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfaceDdhQueryWeight).le.trans
          ((Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH.a1gArm_roRootQueryH_ddh_le F).trans (by omega))
  | revealDhSecrets =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      refine hPreR _ (a1gRecvLiftA1gArm (a1gArm_revealDh F)) _ _ (hArm0 _ ?_ ?_ ?_)
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfacePrimQueryWeight).le.trans
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_revealDh_prim_le S F).trans (by omega))
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfaceSigQueryWeight).le.trans
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_revealDh_sig_le F)
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfaceDdhQueryWeight).le.trans
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_revealDh_ddh_le F).trans (by omega))
  | registerKey sk =>
      fin_cases kk; swap; · simp [authQueryKind] at hkk
      refine hPreR _ (a1gRecvLiftA1gArm (a1gArm_registerKey F)) _ _ (hArm0 _ ?_ ?_ ?_)
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfacePrimQueryWeight).le.trans
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_registerKey_prim_le S F).trans (by omega))
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfaceSigQueryWeight).le.trans
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_registerKey_sig_le F)
      · exact (queries_a1gRecvLiftA1gArm_eq _ authChalIfaceDdhQueryWeight).le.trans
          ((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn.a1gArm_registerKey_ddh_le F).trans (by omega))

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvReach
