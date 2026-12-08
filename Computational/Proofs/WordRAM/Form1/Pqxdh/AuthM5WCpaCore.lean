/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaV2 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaExactX -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore0
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Audit-M5 `Auth.cpa` 6-Phase Native Closers, Query Guards, & Heap Schedule (`AuthM5WCpaCore`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Provides all 6 native `PhaseOKG ∧ (touched < canonSpace) ∧ canonical out` closers for
`authM5CpaTrans` (`auCpaM5_{init,cd,res,fin,pre,post}_core`), static offline `costAtS` bounds,
per-phase `GuardedQueriesWithin` guards under `auCpaShortAns`/`AuCpaShortDom0`, `NoDhSecretsAuth`
bridges, and worst-case `cpaChOK n ch` on pausing `.inr` steps of `handlePre`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaCore

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMMacros RAMSnapshot RAMWidthOK
  TwoStageRAMTransducer packBits ramRunPhase runnerIOK stepFuel wordsFor)
open _root_.ReductionDsl (Comp Env Expr Iface Ops PB Sig Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup authMaxAdLen authMaxMsgLen
  authMaxWireLen)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length lawfulBitCodec_prod)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim compRename mapComp
  one_le_authPTag_qCost tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase
  (finalizeAuthM5ClosedKC liftM5Comp1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
  (roM5ShadowArmC_queries_zero roRootM5ShadowArmC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (cpaM5KindFinishC
  cpaM5RoArmC cpaM5RoRootArmC m5CpaChOutAtomTy m5CpaPayloadAtomTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH (
  aeadCpaM5_1KeyKindProgH cpaM5KindChDoneHC cpaM5KindFinishHC cpaM5KindHandlePostHC
  cpaM5KindHandlePreHC cpaM5KindInitHC cpaM5KindResumeHC cpaM5WrapInlH m5CpaPreAtomHTy
  m5CpaResumeLegHC m5CpaShadowStHTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost (
  aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget cpaM5KindChDoneHC_queries_eq
  cpaM5KindFinishHC_queries_le cpaM5KindHandlePostHC_queries_le cpaM5KindHandlePreHC_queries_le
  cpaM5KindInitHC_queries_eq cpaM5KindResumeHC_queries_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowFstC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
  (shadowArmC_queries)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin PhaseOKG compQFit
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (authRSer_t boolSer_t pbTripleSer_t
  unitSer_t)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS costAtS
  costAtS_eq_of_dispatchesToS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_bytes)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (queries_unit_le_cost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore0 (compQFit_true phaseOKG_mono_rel
  stepFuel_pqCanonKindList_one stepFuel_pqCanonKindList_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (pqAuthPrim_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer (gsupp_mono_ans)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaDynCaps (m5CpaCanon_capsOK
  m5CpaHandlePost_noDhSecrets m5CpaHandlePre_noDhSecrets m5CpaResume_noDhSecrets primWorstAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaDynGlue (AuCpaM5DynReachG m5CompParamsFit2
  m5CpaQueryParams m5CpaQueryParams_props m5Cpa_reSampHandlePost_eq_dispatch
  m5Cpa_reSampHandlePre_eq_dispatch)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase (aeadCpaM5_1KeyKindProgH_splitCert
  authM5CpaKs authM5CpaSplitNums authM5CpaSplitNums_eq authM5CpaTrans authM5CpaXF authM5CpaXR
  canonAuCpaM5G_redGenOK2HT canonAuCpaM5NatRC2 canonAuCpaM5R2 canonAuCpaM5_costAtS_on_le
  canonAuCpaM5_hp_le_hm cpaM5H_phases_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReach (CpaM5Reach2 cpaChOutS
  cpaChOutS_meta_ok cpaM5Arm1 cpaM5Arm10 cpaM5Arm11 cpaM5Arm12 cpaM5Arm2 cpaM5Arm3 cpaM5Arm4
  cpaM5Arm5Post cpaM5Arm5Pre cpaM5Arm6Post cpaM5Arm6Pre cpaM5Arm7 cpaM5Arm8 cpaM5Arm9
  cpaM5BaseParams cpaM5FpS cpaM5FpS_meta_ok cpaM5N0 cpaM5PayS liftAnsPr liftPrimToHmC
  liftPrimToHmC_canon liftPrimToHmC_gsupp m5CpaArms_worst_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReach (m5Kmax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (guardedQueriesWithin_mono
  guardedQueriesWithin_of_queries_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach (gsupp_dispatchAuthQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPTagQuery canonAuthPrimC
  canonAuthPrimC_queries canonAuthPrimR2 canonPrfHmacC mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_q_where_halts_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auHmWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaV2 (AuCpaPreOut AuCpaShortDom0 TransFieldsEq
  auCpaAns auCpaJ auCpaShortAns auCpaWS c01_update_eq c0Of c1Of cpaChSer_time_le hw0Of64
  valFitsW_of_cpaYOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps (hmWorstAns_vshpOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (B_dom0 B_mk0 B_resp_on_worst
  L_list0 N_nat0 qFullShp qSendArgShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (B_ad_worst B_byte0
  EvalParams Lin10 VShp VShpOK compCapsOK evalCompShp leShp shiftU0Shp shpFitsB vshpOK_mono
  vshpOK_w14Free wfShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (evalCompShp_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuIntSide
  authGame_kind_Zero_or_One)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums authNIO_ge_n
  costAtS_reSampC pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK2HT
  canonSpace_lt_two_pow_w_of_ramWidthOK natCD_phaseOKG_and_touched_at
  natFin2_phaseOKG_and_touched_at natInit_phaseOKG_and_touched_at natPost_phaseOKG_and_touched_at
  natPre_phaseOKG_and_touched_at natRes_phaseOKG_and_touched_at phaseOKG_of_genOKCF pqCanon2Hp
  pqCanonDelta pqCanonFB pqCanonHB pqCanonHm pqCanonHm_add_ts_le
  pqCanonHm_natWidthAt_of_ramWidthOK pqCanonLayoutOK pqCanonTSMax
  q_total_le_two_pow_192_of_ramWidthOK wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG_le
  isVarAuthPTag pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (gsupp_reSampC_eq_of_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO cpaChOK pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authQ_ndesSlopeTD_le authRSer_pre_tS_le
  authRSer_tS_le boolSer_tS_le layW_authQ layW_bool layW_fin2Pair layW_optPb layW_unit natCdPC
  natFin2PC natHandlePC natInitPC natPrePC natResPC unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt natDesSerOK_cdVR_at
  natDesSerOK_fin2VR_at natDesSerOK_preV_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authQLay authQLay_noList authQ_layEnc authQ_layOK authQ_valFitsW_of_fits authRSer authRSer_bits
  authRSer_worstCase_ansCap23_le boolLay boolSer bool_layEnc bool_layOK fin2PairLay
  fin2Pair_layEnc fin2Pair_layOK nativeWire_decodeOut_encode optPbLay optPb_layEnc optPb_layOK
  pbTripleSer pbTripleSer_bits pbTripleSer_time_le unitLay unitSer unit_layEnc unit_layOK)

/-! ## §1. Cumulative 2-Stage Heap Schedule (`auCpaM5Hp`) & Wire / Layout Helpers -/

@[expose] def auCpaM5DeltaInit (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) + (35 * (canonAuCpaM5R2 S b w hw0).init.cost + 1000000000)

@[expose] def auCpaM5DeltaCD (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) : ℕ :=
  30000 + (35 * (canonAuCpaM5R2 S b w hw0).chDone.cost + 1000000000)

@[expose] def auCpaM5DeltaRes (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) +
    (35 * (canonAuCpaM5R2 S b w hw0).resume.cost + authM5CpaXR n)

@[expose] def auCpaM5DeltaFin (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) (n : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) +
    (35 * (canonAuCpaM5R2 S b w hw0).finish.cost + authM5CpaXF b n)

@[expose] def auCpaM5Delta0 (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 (authM5CpaSplitNums S b) 0

@[expose] def auCpaM5Delta1 (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonDelta 10850 (authKindCounts b 0) n 280 100 6800050000 (authM5CpaSplitNums S b) 1

@[expose] def auCpaM5Hm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n

/-- Stage-1 heap pointer after `init` + `(c0, c1)` queries. -/
@[expose] def auCpaM5Hp1 (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (n c0 c1 : ℕ) : ℕ :=
  pqCanonHB w (authNIO n) + auCpaM5DeltaInit S b w hw0 n +
    c0 * auCpaM5Delta0 S b n + c1 * auCpaM5Delta1 S b n

/-- Stage-1 `chDone` heap pointer (`auCpaM5Hp1 + auCpaM5DeltaCD`). -/
@[expose] def auCpaM5HpCD (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (n c0 c1 : ℕ) : ℕ :=
  auCpaM5Hp1 S b w hw0 n c0 c1 + auCpaM5DeltaCD S b w hw0

/-- Stage-2 heap pointer after `resume` + `(c0, c1)` total queries (`auCpaM5Hp1 + auCpaM5DeltaRes`). -/
@[expose] def auCpaM5Hp2 (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (n c0 c1 : ℕ) : ℕ :=
  auCpaM5Hp1 S b w hw0 n c0 c1 + auCpaM5DeltaRes S b w hw0 n

private theorem hp2_sub_le {hb dI dCD dRes c0d0 c1d1 dFin hm : ℕ}
    (h : hb + dI + dCD + dRes + c0d0 + c1d1 + dFin ≤ hm) :
    (hb + dI + c0d0 + c1d1 + dCD) + dFin ≤ hm ∧
    (hb + dI + c0d0 + c1d1 + dRes) + dFin ≤ hm :=
  ⟨by omega, by omega⟩

theorem auCpaM5Hp_le_hm {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ} {hw0 : 0 < w}
    (hSide : AuIntSide S b w n) (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    auCpaM5HpCD S b w hw0 n c0 c1 + auCpaM5DeltaFin S b w hw0 n ≤ auCpaM5Hm S b n ∧
    auCpaM5Hp2 S b w hw0 n c0 c1 + auCpaM5DeltaFin S b w hw0 n ≤ auCpaM5Hm S b n := by
  have hq192 : b.q_total ≤ 2 ^ 192 :=
    q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
  have h := canonAuCpaM5_hp_le_hm S b (n := n) hw0 hq192 hc0 hc1
  dsimp only [auCpaM5HpCD, auCpaM5Hp2, auCpaM5Hp1, auCpaM5DeltaInit, auCpaM5DeltaCD,
    auCpaM5DeltaRes, auCpaM5DeltaFin, auCpaM5Delta0, auCpaM5Delta1, auCpaM5Hm, authM5CpaXR]
  dsimp only [pqCanon2Hp] at h
  exact hp2_sub_le h

private theorem wordsFor_mono_len {w a b : ℕ} (h : a ≤ b) : wordsFor w a ≤ wordsFor w b := by
  unfold wordsFor; split_ifs
  · exact le_rfl
  · exact Nat.div_le_div_right (by omega)

private theorem inOK_pqCanonHB_of_len {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hw0 : 0 < w) (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {bs : List Bool} (hbs : bs.length ≤ nIO) :
    InOK w (pqCanonHB w nIO) bs := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hwOK
  have hn_lt : bs.length < 2 ^ w := by unfold canonSpace at hsp; omega
  refine ⟨hn_lt, ?_⟩
  rw [packBits_length hw0]
  have hwf := wordsFor_mono_len (w := w) hbs
  dsimp only [pqCanonHB, pqCanonFB]; omega

private theorem inOK_pqCanonHB_of_len_add1 {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hw0 : 0 < w) (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {bs : List Bool} (hbs : bs.length ≤ nIO + 1) :
    InOK w (pqCanonHB w nIO) bs := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hwOK
  have hn_lt : bs.length < 2 ^ w := by unfold canonSpace at hsp; omega
  refine ⟨hn_lt, ?_⟩
  rw [packBits_length hw0]
  have hwf1 : wordsFor w bs.length ≤ wordsFor w (nIO + 1) := wordsFor_mono_len hbs
  have hwf2 : wordsFor w (nIO + 1) ≤ wordsFor w nIO + 1 := by
    unfold wordsFor; split_ifs
    · omega
    · have hdiv : (nIO + 1 + w - 1) / w ≤ ((nIO + w - 1) + w) / w :=
        Nat.div_le_div_right (by omega)
      rw [Nat.add_div_right _ hw0] at hdiv; exact hdiv
  dsimp only [pqCanonHB, pqCanonFB]; omega

private theorem fits_authNIO_of_ramWidthOK {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    Fits w nIO := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hwOK
  unfold canonSpace at hsp; unfold Fits; omega

private theorem cpa_cAOut_len_le (S : Setup) (n : ℕ) (bb : Bool) :
    ((cpaWire (authGame S)).cAOut.encode bb).length ≤ authNIO n := by
  have h1 : ((cpaWire (authGame S)).cAOut.encode bb).length = 1 := by cases bb <;> rfl
  have h2 : 1 ≤ authNIO n := by
    dsimp only [authNIO]; exact le_trans (by norm_num : 1 ≤ 2 ^ 20) (le_max_right _ _)
  omega

private theorem unitLay_ndesSlopeTD_le {w nIO len : ℕ} (hw192 : w ≤ 192) (hlen : len ≤ nIO) :
    ndesSlopeTD unitLay w len ≤ 70 * (nIO + 1) + 30000 := by
  have hs : laySlope unitLay + 2 ≤ 70 := by decide
  have hc : layConst unitLay ≤ 29000 := by decide
  have hm : (laySlope unitLay + 2) * len ≤ 70 * nIO := Nat.mul_le_mul hs hlen
  simp only [ndesSlopeTD]; omega

private theorem boolLay_ndesSlopeTD_le_30k {w : ℕ} (hw192 : w ≤ 192) (bv : Bool) :
    ndesSlopeTD boolLay w (BitCodec.encode bv).length ≤ 30000 := by
  have hlen : (BitCodec.encode bv).length = 1 := by cases bv <;> rfl
  rw [hlen]; simp only [boolLay, ndesSlopeTD, laySlope, layConst]; omega

private theorem optPbLay_ndesSlopeTD_le {w nIO len : ℕ} (hw192 : w ≤ 192) (hlen : len ≤ nIO) :
    ndesSlopeTD (optPbLay authMaxWireLen) w len ≤ 70 * (nIO + 1) + 30000 := by
  have hs : laySlope (optPbLay authMaxWireLen) + 2 ≤ 70 := by decide
  have hc : layConst (optPbLay authMaxWireLen) ≤ 29000 := by decide
  have hm : (laySlope (optPbLay authMaxWireLen) + 2) * len ≤ 70 * nIO := Nat.mul_le_mul hs hlen
  simp only [ndesSlopeTD]; omega

private theorem fin2PairLay_ndesSlopeTD_le {w nIO len : ℕ} (hw192 : w ≤ 192)
    (hlen : len ≤ nIO + 1) :
    ndesSlopeTD (fin2PairLay (optPbLay authMaxWireLen)) w len ≤ 70 * (nIO + 1) + 30000 := by
  have hs : laySlope (fin2PairLay (optPbLay authMaxWireLen)) + 2 ≤ 70 := by decide
  have hc : layConst (fin2PairLay (optPbLay authMaxWireLen)) ≤ 29000 := by decide
  have hm : (laySlope (fin2PairLay (optPbLay authMaxWireLen)) + 2) * len ≤ 70 * (nIO + 1) :=
    Nat.mul_le_mul hs hlen
  simp only [ndesSlopeTD]; omega

private theorem lawful_cpaCh : LawfulBitCodec (Bytes × Bytes × Bytes) :=
  lawfulBitCodec_prod lawful_bytes (lawfulBitCodec_prod lawful_bytes lawful_bytes)

private noncomputable def cpaImpossibleCh : Bytes × Bytes × Bytes :=
  (List.replicate 12000001 0, [], [])

private noncomputable def cpaStrictDecCh (S : Setup) (bs : List Bool) : Bytes × Bytes × Bytes :=
  match (cpaWire (authGame S)).cCh.decode bs with
  | some (c, _) => c
  | none => cpaImpossibleCh

private theorem cpaStrictDecCh_encode (S : Setup) (c : Bytes × Bytes × Bytes) :
    cpaStrictDecCh S (BitCodec.encode c) = c := by
  unfold cpaStrictDecCh
  have hd : (cpaWire (authGame S)).cCh.decode (BitCodec.encode c) = some (c, []) := by
    change BitCodec.decode (BitCodec.encode c) = some (c, [])
    simpa only [List.append_nil] using lawful_cpaCh c []
  rw [hd]

private theorem cpaCh_decode_some_of_strictDec (S : Setup) {bs : List Bool}
    {c : Bytes × Bytes × Bytes} (hEq : cpaStrictDecCh S bs = c)
    (hlen : (BitCodec.encode c).length ≤ 12000000) :
    ∃ c' tail, (cpaWire (authGame S)).cCh.decode bs = some (c', tail) := by
  unfold cpaStrictDecCh at hEq
  rcases hd : (cpaWire (authGame S)).cCh.decode bs with _ | ⟨c', tail⟩
  · simp only [hd] at hEq
    subst hEq
    rw [encode_prod_length] at hlen
    have h1 : (BitCodec.encode cpaImpossibleCh.1).length = 9 * 12000001 + 1 := by
      simpa only [cpaImpossibleCh, List.length_replicate] using
        bytes_encode_length (List.replicate 12000001 (0 : UInt8))
    rw [h1] at hlen; omega
  · exact ⟨c', tail, rfl⟩

private theorem cpaM5TS_all_le_max (n : ℕ) :
    let nIO := authNIO n
    10000 ≤ pqCanonTSMax nIO ∧
    150000 ≤ pqCanonTSMax nIO ∧
    (30 * (nIO + 1) + 40000000) ≤ pqCanonTSMax nIO ∧
    (26 * (n + 1) + 3400000000) ≤ pqCanonTSMax nIO ∧
    (26 * (nIO + 1) + 3400000000) ≤ pqCanonTSMax nIO := by
  have hn := authNIO_ge_n n
  unfold pqCanonTSMax
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-! ## §2. Static `compNoVarTag`, Offline `costAtS`, Per-Phase Query Guards, & `cpaChOK` -/

section StaticGuards

private def compNoVarTag {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (isVar : I₁.Tag → Bool) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁}, Comp O₁ I₁ Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => !isVar g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    compNoVarTag isVar c && compNoVarTag isVar k
  | _, _, .iter _ _ c | _, _, .findM _ _ c | _, _, .anyM _ _ c
  | _, _, .mapM _ _ c | _, _, .consumeFirstM _ _ c _ | _, _, .foldM _ _ _ c =>
    compNoVarTag isVar c

private theorem compQFit_of_compNoVarTag {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    (isVar : I₁.Tag → Bool) (hQ : ∀ g x, isVar g = false → Q g x) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ),
      compNoVarTag isVar c = true → compQFit A Q c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, ρ, h => hQ g (e.eval ρ) (by simpa [compNoVarTag] using h)
  | _, _, .bind c k, ρ, h => by
    simp only [compNoVarTag, Bool.and_eq_true] at h
    exact ⟨compQFit_of_compNoVarTag A Q isVar hQ c ρ h.1,
      fun x _ => compQFit_of_compNoVarTag A Q isVar hQ k (.cons x ρ) h.2⟩
  | _, _, .ite _ c d, ρ, h => by
    simp only [compNoVarTag, Bool.and_eq_true] at h; dsimp only [compQFit]
    split_ifs <;>
      [exact compQFit_of_compNoVarTag A Q isVar hQ c ρ h.1;
       exact compQFit_of_compNoVarTag A Q isVar hQ d ρ h.2]
  | _, _, .caseOpt e n s, ρ, h => by
    simp only [compNoVarTag, Bool.and_eq_true] at h; dsimp only [compQFit]
    cases e.eval ρ <;>
      [exact compQFit_of_compNoVarTag A Q isVar hQ n ρ h.1;
       exact compQFit_of_compNoVarTag A Q isVar hQ s _ h.2]
  | _, _, .caseSum e l r, ρ, h => by
    simp only [compNoVarTag, Bool.and_eq_true] at h; dsimp only [compQFit]
    cases e.eval ρ <;>
      [exact compQFit_of_compNoVarTag A Q isVar hQ l _ h.1;
       exact compQFit_of_compNoVarTag A Q isVar hQ r _ h.2]
  | _, _, .iter _ _ body, ρ, h => fun _ _ a _ =>
    compQFit_of_compNoVarTag A Q isVar hQ body (.cons a ρ) h
  | _, _, .findM _ _ p, ρ, h | _, _, .anyM _ _ p, ρ, h
  | _, _, .mapM _ _ p, ρ, h | _, _, .consumeFirstM _ _ p _, ρ, h => fun x _ =>
    compQFit_of_compNoVarTag A Q isVar hQ p (.cons x ρ) h
  | _, _, .foldM _ _ _ f, ρ, h => fun _ _ x _ acc _ =>
    compQFit_of_compNoVarTag A Q isVar hQ f (.cons x (.cons acc ρ)) h

private theorem compNoVarTag_reSampC {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface pqAtomicSig T₁} (f : SampFn I₁) (isVar : I₁.Tag → Bool)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I₁ Γ t) :
    compNoVarTag (I₁ := reSampI I₁ f) isVar (reSampC f c) = compNoVarTag isVar c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [reSampC, compNoVarTag, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp only [reSampC, compNoVarTag, ih]

private theorem compNoVarTag_compRename {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface pqAtomicSig T₁} (isVar : I₁.Tag → Bool)
    {Γ Δ : List (Ty pqAtomicSig)} (ren : ∀ {a}, Var Γ a → Var Δ a)
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I₁ Γ t) :
    compNoVarTag isVar (compRename ren c) = compNoVarTag isVar c := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [compRename, compNoVarTag, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp only [compRename, compNoVarTag, ih]

private theorem compNoVarTag_mapQueryComp {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface pqAtomicSig T₁} (isVar : I₁.Tag → Bool)
    (fQ : ∀ {Γ} (g : I₁.Tag), Expr pqAtomicOps Γ (I₁.dom g) → Comp pqAtomicOps I₁ Γ (I₁.cod g))
    (hfQ : ∀ {Γ} (g : I₁.Tag) (e : Expr pqAtomicOps Γ (I₁.dom g)),
      isVar g = false → compNoVarTag isVar (fQ g e) = true)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I₁ Γ t) :
    compNoVarTag isVar c = true → compNoVarTag isVar (mapQueryComp fQ c) = true := by
  induction c with
  | ret _ | sample _ _ => intro _; rfl
  | query g e =>
    intro h; simp only [compNoVarTag, Bool.not_eq_true'] at h; exact hfQ g e h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    intro h; simp only [compNoVarTag, Bool.and_eq_true] at h
    simp only [mapQueryComp, compNoVarTag, ih1 h.1, ih2 h.2, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => intro h; exact ih h

private theorem canonAuthPTagQuery_noVar_prim {Γ : List (Ty pqAtomicSig)}
    (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) (ht : isVarAuthPTag t = false) :
    compNoVarTag isVarAuthPTag
      (canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') t e) =
      true := by
  rcases t with t0 | t0
  · cases t0 <;> rfl
  · cases t0 with
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => cases ht
    | _ => rfl

private theorem compNoVarTag_canonPrimReSamp {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hc : compNoVarTag isVarAuthPTag c = true) :
    compNoVarTag (I₁ := auCpaJ w hw0) isVarAuthPTag
      (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c)) = true := by
  rw [compNoVarTag_reSampC (I₁ := pqAuthPrimIface) (pqBaseSampFn w hw0) isVarAuthPTag]
  exact compNoVarTag_mapQueryComp isVarAuthPTag _ (fun g e hg => canonAuthPTagQuery_noVar_prim g e hg) c hc

private def noVarLenPrimB : ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig},
    Comp pqxdhOps pqPrimIface Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ =>
      match g with
      | .spqrInitSend _ _ | .spqrInitRecv _ _ | .aeadEnc _ _ _ | .aeadDec _ _ _ => false
      | _ => true
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      noVarLenPrimB c && noVarLenPrimB k
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body
  | _, _, .mapM _ _ body | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body =>
      noVarLenPrimB body

private theorem compNoVarTag_mapComp_of_noVarLenPrimB :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (cm : Comp pqxdhOps pqPrimIface Γ t),
      noVarLenPrimB cm = true →
      compNoVarTag isVarAuthPTag (mapComp tlAuthPrim cm) = true
  | _, _, .ret _, _ => rfl
  | _, _, .sample s _, _ => by cases s <;> rfl
  | _, _, .query g _, h => by
      dsimp only [mapComp]
      cases g <;> first | rfl | cases h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h
  | _, _, .caseSum _ c k, h => by
      simp only [noVarLenPrimB, Bool.and_eq_true] at h
      simp only [mapComp, compNoVarTag, compNoVarTag_mapComp_of_noVarLenPrimB c h.1,
        compNoVarTag_mapComp_of_noVarLenPrimB k h.2, Bool.and_self]
  | _, _, .iter _ _ body, h | _, _, .findM _ _ body, h | _, _, .anyM _ _ body, h
  | _, _, .mapM _ _ body, h | _, _, .consumeFirstM _ _ body _, h | _, _, .foldM _ _ _ body, h =>
      compNoVarTag_mapComp_of_noVarLenPrimB body h

private theorem noVarLenPrimB_m5CpaResumeLegHC : noVarLenPrimB m5CpaResumeLegHC = true := rfl

private theorem noVarLenPrimB_finalizeAuthM5ClosedKC (S : Setup) (K : ℕ) :
    noVarLenPrimB (finalizeAuthM5ClosedKC false S K) = true := rfl

private theorem auCpaShortDom0_of_not_var (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote)
    (hg : isVarAuthPTag g = false) : AuCpaShortDom0 g x := by
  rcases g with t0 | t0
  · trivial
  · cases t0 with
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => cases hg
    | _ => trivial

private theorem canonAuthPrimC_of_noQuery {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hc : compNoVarTag (fun _ => true) c = true) :
    canonAuthPrimC tightWidths c = c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => cases hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [compNoVarTag, Bool.and_eq_true] at hc
    dsimp only [canonAuthPrimC, mapQueryComp]
    exact congrArg₂ _ (ih1 hc.1) (ih2 hc.2)
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [canonAuthPrimC, mapQueryComp]
    exact congrArg _ (ih hc)
  | consumeFirstM _ _ _ _ ih =>
    dsimp only [canonAuthPrimC, mapQueryComp]
    exact congrArg (fun c => Comp.consumeFirstM _ _ c _) (ih hc)

private theorem dispatchAuthQ_canonPrim_costAtS_off {S : Setup} {r : Ty pqAtomicSig}
    (st : m5CpaShadowStHTy.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1)
    (a0 a1 : Comp pqAtomicOps pqAuthPrimIface [.nat, m5CpaShadowStHTy, (authCodec S).Q] r)
    (a2 : Comp pqAtomicOps pqAuthPrimIface [.prod .nat .nat, m5CpaShadowStHTy, (authCodec S).Q] r)
    (a3 : Comp pqAtomicOps pqAuthPrimIface [.prod .nat (.prod .nat .nat), m5CpaShadowStHTy, (authCodec S).Q] r)
    (a4 a5 : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q] r)
    (a6 a7 : Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q] r)
    (a8 : Comp pqAtomicOps pqAuthPrimIface [PB 192, m5CpaShadowStHTy, (authCodec S).Q] r)
    (a9 : Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), m5CpaShadowStHTy, (authCodec S).Q] r)
    (a10 : Comp pqAtomicOps pqAuthPrimIface [.unit, m5CpaShadowStHTy, (authCodec S).Q] r)
    (a11 : Comp pqAtomicOps pqAuthPrimIface [PB 32, m5CpaShadowStHTy, (authCodec S).Q] r)
    (h8 : compNoVarTag (fun _ => true) a8 = true)
    (h9 : compNoVarTag (fun _ => true) a9 = true) :
    let ρ : Env [m5CpaShadowStHTy, (authCodec S).Q] := .cons st (.cons ((authCodec S).qenc t) .nil)
    costAtS (canonAuthPrimC tightWidths (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)) ρ =
      costAtS (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ := by
  intro ρ
  cases t with
  | roQuery sec =>
    have hDc : DispatchesToS (canonAuthPrimC tightWidths (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)) ρ _ _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hDr : DispatchesToS (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ _ _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    rw [costAtS_eq_of_dispatchesToS hDc, costAtS_eq_of_dispatchesToS hDr]
    congr 1
    exact congrArg (fun c => costAtS c _)
      (canonAuthPrimC_of_noQuery _ ((compNoVarTag_compRename _ _ _).trans h8))
  | roRootQuery rk dh =>
    have hDc : DispatchesToS (canonAuthPrimC tightWidths (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)) ρ _ _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hDr : DispatchesToS (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ _ _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    rw [costAtS_eq_of_dispatchesToS hDc, costAtS_eq_of_dispatchesToS hDr]
    congr 1
    exact congrArg (fun c => costAtS c _)
      (canonAuthPrimC_of_noQuery _ ((compNoVarTag_compRename _ _ _).trans h9))
  | _ => cases h1

/-- Exact `1×` offline `costAtS` bounds on `canonAuCpaM5R2.{handlePre, handlePost}`
(`35 * costAtS ≤ 35 * cOff`). -/
theorem canonAuCpaM5_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : (canonAuCpaM5R2 S b w hw0).σ.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1) :
    35 * costAtS (canonAuCpaM5R2 S b w hw0).handlePre (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (authM5CpaSplitNums S b).cOff ∧
    35 * costAtS (canonAuCpaM5R2 S b w hw0).handlePost (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (authM5CpaSplitNums S b).cOff := by
  let F := AuthKindFuels.ofBudget S b
  let ρ : Env [m5CpaShadowStHTy, (authCodec S).Q] := .cons st (.cons ((authCodec S).qenc t) .nil)
  have hOffEq : (aeadCpaM5_1KeyKindProgH_splitCert S b).cOff = (authM5CpaSplitNums S b).cOff :=
    congrArg ArmSplitNums.cOff (authM5CpaSplitNums_eq S b)
  have hPreCert : costAtS (cpaM5KindHandlePreHC S F) ρ ≤ (authM5CpaSplitNums S b).cOff :=
    hOffEq ▸ (aeadCpaM5_1KeyKindProgH_splitCert S b).pre_off_le st t h1
  have hPostCert : costAtS (cpaM5KindHandlePostHC S F) ρ ≤ (authM5CpaSplitNums S b).cOff :=
    hOffEq ▸ (aeadCpaM5_1KeyKindProgH_splitCert S b).post_off_le st t h1
  have hRePre : costAtS (canonAuCpaM5R2 S b w hw0).handlePre ρ =
      costAtS (canonAuthPrimC tightWidths (cpaM5KindHandlePreHC S F)) ρ :=
    costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw0) _ ρ
  have hRePost : costAtS (canonAuCpaM5R2 S b w hw0).handlePost ρ =
      costAtS (canonAuthPrimC tightWidths (cpaM5KindHandlePostHC S F)) ρ :=
    costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw0) _ ρ
  refine ⟨Nat.mul_le_mul_left 35 (le_trans (le_of_eq (hRePre.trans ?_)) hPreCert),
          Nat.mul_le_mul_left 35 (le_trans (le_of_eq (hRePost.trans ?_)) hPostCert)⟩
  · dsimp only [cpaM5KindHandlePreHC]
    exact dispatchAuthQ_canonPrim_costAtS_off st t h1 _ _ _ _ _ _ _ _ _ _ _ _
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  · dsimp only [cpaM5KindHandlePostHC]
    exact dispatchAuthQ_canonPrim_costAtS_off st t h1 _ _ _ _ _ _ _ _ _ _ _ _
      (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)

private theorem canonPrimReSamp_queries_unit (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    (reSampC (pqBaseSampFn w hw : SampFn pqAuthPrimIface) (canonAuthPrimC tightWidths cm)).queries
      (fun _ => 1) (fun _ => 0) = cm.queries (fun _ => 1) (fun _ => 0) :=
  (queries_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw)
    (fun _ => 1) (fun _ => 0) (canonAuthPrimC tightWidths cm)).trans
    (canonAuthPrimC_queries tightWidths (fun _ => rfl) cm)

theorem canonAuCpaM5R2_init_queries_zero (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuCpaM5R2 S b w hw).init.queries (fun _ => 1) (fun _ => 0) = 0 :=
  (canonPrimReSamp_queries_unit w hw _).trans (cpaM5KindInitHC_queries_eq S b)

theorem canonAuCpaM5R2_chDone_queries_zero (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuCpaM5R2 S b w hw).chDone.queries (fun _ => 1) (fun _ => 0) = 0 :=
  (canonPrimReSamp_queries_unit w hw _).trans cpaM5KindChDoneHC_queries_eq

theorem canonAuCpaM5R2_resume_queries_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuCpaM5R2 S b w hw).resume.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQFix S b (b.q_ro + b.q_roRoot) := by
  rw [show (canonAuCpaM5R2 S b w hw).resume.queries (fun _ => 1) (fun _ => 0) =
      (aeadCpaM5_1KeyKindProgH S b).resume.queries (fun _ => 1) (fun _ => 0) from
    canonPrimReSamp_queries_unit w hw _]
  have hle : (aeadCpaM5_1KeyKindProgH S b).resume.queries (fun _ => 1) (fun _ => 0) ≤
      (aeadCpaM5_1KeyKindProgH S b).resume.cost :=
    queries_unit_le_cost one_le_authPTag_qCost _
  have hUnif : (aeadCpaM5_1KeyKindProgH S b).resume.cost ≤ stepCostBudgetRAM S b := by
    have ht := aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget S b
    change _ ≤ stepCostBudgetRAM S b at ht
    unfold _root_.ReductionDsl.TwoStageCostedReduction.totalCost at ht; omega
  have hSplit : (aeadCpaM5_1KeyKindProgH S b).resume.cost ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    have hf := (aeadCpaM5_1KeyKindProgH_splitCert S b).fix_le
    have hs := (aeadCpaM5_1KeyKindProgH_splitCert S b).split_le; omega
  exact le_min (hle.trans hUnif) (hle.trans hSplit)

theorem canonAuCpaM5R2_finish_queries_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuCpaM5R2 S b w hw).finish.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQFix S b (b.q_ro + b.q_roRoot) := by
  rw [show (canonAuCpaM5R2 S b w hw).finish.queries (fun _ => 1) (fun _ => 0) =
      (aeadCpaM5_1KeyKindProgH S b).finish.queries (fun _ => 1) (fun _ => 0) from
    canonPrimReSamp_queries_unit w hw _]
  have hle : (aeadCpaM5_1KeyKindProgH S b).finish.queries (fun _ => 1) (fun _ => 0) ≤
      (aeadCpaM5_1KeyKindProgH S b).finish.cost :=
    queries_unit_le_cost one_le_authPTag_qCost _
  have hUnif : (aeadCpaM5_1KeyKindProgH S b).finish.cost ≤ stepCostBudgetRAM S b := by
    have ht := aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget S b
    change _ ≤ stepCostBudgetRAM S b at ht
    unfold _root_.ReductionDsl.TwoStageCostedReduction.totalCost at ht; omega
  have hSplit : (aeadCpaM5_1KeyKindProgH S b).finish.cost ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    have hf := (aeadCpaM5_1KeyKindProgH_splitCert S b).fix_le
    have hs := (aeadCpaM5_1KeyKindProgH_splitCert S b).split_le; omega
  exact le_min (hle.trans hUnif) (hle.trans hSplit)

theorem canonAuCpaM5R2_handlePre_queries_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuCpaM5R2 S b w hw).handlePre.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 := by
  rw [show (canonAuCpaM5R2 S b w hw).handlePre.queries (fun _ => 1) (fun _ => 0) =
      (cpaM5KindHandlePreHC S (AuthKindFuels.ofBudget S b)).queries (fun _ => 1) (fun _ => 0) from
    canonPrimReSamp_queries_unit w hw _]
  have hq := cpaM5KindHandlePreHC_queries_le S (AuthKindFuels.ofBudget S b)
  have hKon : (AuthKindFuels.ofBudget S b).K_on = min b.q_on b.q_total :=
    AuthKindFuels.K_on_eq_M_on S b
  dsimp only [pqCanonQKind, Matrix.cons_val_zero]
  rw [hKon] at hq
  exact hq.trans (by omega)

theorem canonAuCpaM5R2_handlePost_queries_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuCpaM5R2 S b w hw).handlePost.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 := by
  rw [show (canonAuCpaM5R2 S b w hw).handlePost.queries (fun _ => 1) (fun _ => 0) =
      (cpaM5KindHandlePostHC S (AuthKindFuels.ofBudget S b)).queries (fun _ => 1) (fun _ => 0) from
    canonPrimReSamp_queries_unit w hw _]
  have hq := cpaM5KindHandlePostHC_queries_le S (AuthKindFuels.ofBudget S b)
  have hKon : (AuthKindFuels.ofBudget S b).K_on = min b.q_on b.q_total :=
    AuthKindFuels.K_on_eq_M_on S b
  dsimp only [pqCanonQKind, Matrix.cons_val_zero]
  rw [hKon] at hq
  exact hq.trans (by omega)

theorem canonAuCpaM5R2_resume_compQFit (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (auCpaJ w hw)) (s : (canonAuCpaM5R2 S b w hw).σ.denote)
    (pv : (canonAuCpaM5R2 S b w hw).π.denote) (y : Option Bytes) :
    compQFit A AuCpaShortDom0 (canonAuCpaM5R2 S b w hw).resume
      (.cons s (.cons pv (.cons y .nil))) := by
  have hc : compNoVarTag isVarAuthPTag (cpaM5KindResumeHC S) = true := by
    dsimp only [cpaM5KindResumeHC, liftM5Comp1, compNoVarTag]
    rw [compNoVarTag_compRename]
    simp only [Bool.true_and, Bool.and_true]
    exact compNoVarTag_mapComp_of_noVarLenPrimB m5CpaResumeLegHC noVarLenPrimB_m5CpaResumeLegHC
  exact compQFit_of_compNoVarTag A AuCpaShortDom0 isVarAuthPTag auCpaShortDom0_of_not_var _ _
    (compNoVarTag_canonPrimReSamp hw (cpaM5KindResumeHC S) hc)

theorem canonAuCpaM5R2_finish_compQFit (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (auCpaJ w hw)) (s : (canonAuCpaM5R2 S b w hw).σ.denote)
    (c : Bool) (y : Option Bytes) :
    compQFit A AuCpaShortDom0 (canonAuCpaM5R2 S b w hw).finish
      (.cons s (.cons c (.cons y .nil))) := by
  let F := AuthKindFuels.ofBudget S b
  have hc : compNoVarTag isVarAuthPTag (cpaM5KindFinishHC S F) = true := by
    dsimp only [cpaM5KindFinishHC, shadowFstC, compNoVarTag]
    rw [compNoVarTag_compRename]
    dsimp only [cpaM5KindFinishC, liftM5Comp1, compNoVarTag]
    rw [compNoVarTag_compRename]
    simp only [Bool.true_and]
    exact compNoVarTag_mapComp_of_noVarLenPrimB (finalizeAuthM5ClosedKC false S F.K_on)
      (noVarLenPrimB_finalizeAuthM5ClosedKC S F.K_on)
  exact compQFit_of_compNoVarTag A AuCpaShortDom0 isVarAuthPTag auCpaShortDom0_of_not_var _ _
    (compNoVarTag_canonPrimReSamp hw (cpaM5KindFinishHC S F) hc)

attribute [local irreducible] cpaM5KindInitHC cpaM5KindChDoneHC cpaM5KindResumeHC cpaM5KindFinishHC

theorem canonAuCpaM5R2_init_guarded (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (auCpaJ w hw)) (x : Unit) :
    GuardedQueriesWithin (auCpaJ w hw) A AuCpaShortDom0 (fun _ => 1)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (wireEval (canonAuCpaM5R2 S b w hw).init (.cons x .nil)) :=
  guardedQueriesWithin_of_queries_zero A AuCpaShortDom0 _ _ _
    (canonAuCpaM5R2_init_queries_zero S b w hw)

theorem canonAuCpaM5R2_chDone_guarded (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (auCpaJ w hw)) (s : (canonAuCpaM5R2 S b w hw).σ.denote) (c : Bool) :
    GuardedQueriesWithin (auCpaJ w hw) A AuCpaShortDom0 (fun _ => 1)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (wireEval (canonAuCpaM5R2 S b w hw).chDone (.cons s (.cons c .nil))) :=
  guardedQueriesWithin_of_queries_zero A AuCpaShortDom0 _ _ _
    (canonAuCpaM5R2_chDone_queries_zero S b w hw)

theorem canonAuCpaM5R2_resume_guarded (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (auCpaJ w hw)) (s : (canonAuCpaM5R2 S b w hw).σ.denote)
    (pv : (canonAuCpaM5R2 S b w hw).π.denote) (y : Option Bytes) :
    GuardedQueriesWithin (auCpaJ w hw) A AuCpaShortDom0 (fun _ => 1)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (wireEval (canonAuCpaM5R2 S b w hw).resume (.cons s (.cons pv (.cons y .nil)))) :=
  guardedQueriesWithin_mono A AuCpaShortDom0 (fun _ => 1) _
    (canonAuCpaM5R2_resume_queries_le S b w hw)
    (wireEval_queriesWithin A AuCpaShortDom0 (fun _ => 1) (fun _ => 0) _ _
      (canonAuCpaM5R2_resume_compQFit S b w hw A s pv y))

theorem canonAuCpaM5R2_finish_guarded (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (auCpaJ w hw)) (s : (canonAuCpaM5R2 S b w hw).σ.denote)
    (c : Bool) (y : Option Bytes) :
    GuardedQueriesWithin (auCpaJ w hw) A AuCpaShortDom0 (fun _ => 1)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (wireEval (canonAuCpaM5R2 S b w hw).finish (.cons s (.cons c (.cons y .nil)))) :=
  guardedQueriesWithin_mono A AuCpaShortDom0 (fun _ => 1) _
    (canonAuCpaM5R2_finish_queries_le S b w hw)
    (wireEval_queriesWithin A AuCpaShortDom0 (fun _ => 1) (fun _ => 0) _ _
      (canonAuCpaM5R2_finish_compQFit S b w hw A s c y))

private theorem dispatchAuthQ_cpaM5_kind1_guarded (S : Setup) (w : ℕ) (hw : 0 < w)
    {r : Ty pqAtomicSig} (A : AnsPred (auCpaJ w hw)) (Q : ∀ g : AuthPTag, g.dom.denote → Prop)
    (Q_cap : ℕ) (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (hk : (authGame S).kind t = 1)
    (c0 c1 : Comp pqAtomicOps (auCpaJ w hw) [.nat, m5CpaShadowStHTy, (authCodec S).Q] r)
    (c2 : Comp pqAtomicOps (auCpaJ w hw) [.prod .nat .nat, m5CpaShadowStHTy, (authCodec S).Q] r)
    (c3 : Comp pqAtomicOps (auCpaJ w hw) [.prod .nat (.prod .nat .nat), m5CpaShadowStHTy, (authCodec S).Q] r)
    (c4 c5 : Comp pqAtomicOps (auCpaJ w hw) [authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q] r)
    (c6 c7 : Comp pqAtomicOps (auCpaJ w hw) [authRecvQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q] r)
    (c8 : Comp pqAtomicOps (auCpaJ w hw) [PB 192, m5CpaShadowStHTy, (authCodec S).Q] r)
    (c9 : Comp pqAtomicOps (auCpaJ w hw) [.prod (PB 32) (PB 32), m5CpaShadowStHTy, (authCodec S).Q] r)
    (c10 : Comp pqAtomicOps (auCpaJ w hw) [.unit, m5CpaShadowStHTy, (authCodec S).Q] r)
    (c11 : Comp pqAtomicOps (auCpaJ w hw) [PB 32, m5CpaShadowStHTy, (authCodec S).Q] r)
    (hz8 : c8.queries (fun _ => 1) (fun _ => 0) = 0)
    (hz9 : c9.queries (fun _ => 1) (fun _ => 0) = 0) :
    GuardedQueriesWithin (auCpaJ w hw) A Q (fun _ => 1) Q_cap
      (wireEval (dispatchAuthQ (Γ := [m5CpaShadowStHTy, (authCodec S).Q]) .v1
        c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11)
        (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  cases t with
  | roQuery sec =>
    dsimp only [dispatchAuthQ, wireEval, Expr.eval, Env.get, Expr.v1, authCodec,
      _root_.SignalPqxdh.Costed.authQenc]
    exact guardedQueriesWithin_of_queries_zero A Q Q_cap _ _
      ((Computational.Proofs.SignalPqxdh.AtomicLift.compRename_queries _ _ _ c8).trans hz8)
  | roRootQuery rk dh =>
    dsimp only [dispatchAuthQ, wireEval, Expr.eval, Env.get, Expr.v1, authCodec,
      _root_.SignalPqxdh.Costed.authQenc]
    exact guardedQueriesWithin_of_queries_zero A Q Q_cap _ _
      ((Computational.Proofs.SignalPqxdh.AtomicLift.compRename_queries _ _ _ c9).trans hz9)
  | _ => cases hk

private theorem cpaM5Arm9_queries_zero (S : Setup) (F : AuthKindFuels) :
    (cpaM5Arm9 S F).queries (fun _ => 1) (fun _ => 0) = 0 := by
  change (shadowArmC (sh := shA) (cpaM5RoArmC F.K_cap) (Γ := [(authCodec S).Q])).queries
    (fun _ => 1) (fun _ => 0) = 0
  rw [shadowArmC_queries]; dsimp only [cpaM5RoArmC, Comp.queries]; rw [Nat.add_zero]
  exact roM5ShadowArmC_queries_zero aiAuthPrim false (fun _ => 1) F.K_cap _ _

private theorem cpaM5Arm10_queries_zero (S : Setup) (F : AuthKindFuels) :
    (cpaM5Arm10 S F).queries (fun _ => 1) (fun _ => 0) = 0 := by
  change (shadowArmC (sh := shA) (cpaM5RoRootArmC F.K_cap) (Γ := [(authCodec S).Q])).queries
    (fun _ => 1) (fun _ => 0) = 0
  rw [shadowArmC_queries]; dsimp only [cpaM5RoRootArmC, Comp.queries]; rw [Nat.add_zero]
  exact roRootM5ShadowArmC_queries_zero aiAuthPrim false (fun _ => 1) F.K_cap _ _

attribute [local irreducible] cpaM5Arm1 cpaM5Arm2 cpaM5Arm3 cpaM5Arm4 cpaM5Arm5Pre cpaM5Arm6Pre
  cpaM5Arm5Post cpaM5Arm6Post cpaM5Arm7 cpaM5Arm8 cpaM5Arm9 cpaM5Arm10 cpaM5Arm11 cpaM5Arm12

theorem canonAuCpaM5R2_handlePre_kind1_guarded (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (auCpaJ w hw)) (Q : ∀ g : AuthPTag, g.dom.denote → Prop) (Q_cap : ℕ)
    (s : (canonAuCpaM5R2 S b w hw).σ.denote) (t : AuthQuery S) (hk : (authGame S).kind t = 1) :
    GuardedQueriesWithin (auCpaJ w hw) A Q (fun _ => 1) Q_cap
      (wireEval (canonAuCpaM5R2 S b w hw).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  let F := AuthKindFuels.ofBudget S b
  have hzRo : (reSampC (pqBaseSampFn w hw)
      (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm9 S F)))).queries
      (fun _ => 1) (fun _ => 0) = 0 := by
    refine (canonPrimReSamp_queries_unit w hw _).trans ?_
    exact (Nat.add_zero _).trans (cpaM5Arm9_queries_zero S F)
  have hzRt : (reSampC (pqBaseSampFn w hw)
      (canonAuthPrimC tightWidths (cpaM5WrapInlH (cpaM5Arm10 S F)))).queries
      (fun _ => 1) (fun _ => 0) = 0 := by
    refine (canonPrimReSamp_queries_unit w hw _).trans ?_
    exact (Nat.add_zero _).trans (cpaM5Arm10_queries_zero S F)
  rw [m5Cpa_reSampHandlePre_eq_dispatch S b w hw]
  exact dispatchAuthQ_cpaM5_kind1_guarded S w hw A Q Q_cap s t hk
    _ _ _ _ _ _ _ _ _ _ _ _ hzRo hzRt

theorem canonAuCpaM5R2_handlePost_kind1_guarded (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (auCpaJ w hw)) (Q : ∀ g : AuthPTag, g.dom.denote → Prop) (Q_cap : ℕ)
    (s : (canonAuCpaM5R2 S b w hw).σ.denote) (t : AuthQuery S) (hk : (authGame S).kind t = 1) :
    GuardedQueriesWithin (auCpaJ w hw) A Q (fun _ => 1) Q_cap
      (wireEval (canonAuCpaM5R2 S b w hw).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  let F := AuthKindFuels.ofBudget S b
  have hzRo : (reSampC (pqBaseSampFn w hw)
      (canonAuthPrimC tightWidths (cpaM5Arm9 S F))).queries
      (fun _ => 1) (fun _ => 0) = 0 :=
    (canonPrimReSamp_queries_unit w hw _).trans (cpaM5Arm9_queries_zero S F)
  have hzRt : (reSampC (pqBaseSampFn w hw)
      (canonAuthPrimC tightWidths (cpaM5Arm10 S F))).queries
      (fun _ => 1) (fun _ => 0) = 0 :=
    (canonPrimReSamp_queries_unit w hw _).trans (cpaM5Arm10_queries_zero S F)
  rw [m5Cpa_reSampHandlePost_eq_dispatch S b w hw]
  exact dispatchAuthQ_cpaM5_kind1_guarded S w hw A Q Q_cap s t hk
    _ _ _ _ _ _ _ _ _ _ _ _ hzRo hzRt

theorem canonAuCpaM5_handlePre_noDhSecrets (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : (canonAuCpaM5R2 S b w hw0).σ.denote) (q : (authCodec S).Q.denote)
    (r : (authCodec S).R.denote) (s' : (canonAuCpaM5R2 S b w hw0).σ.denote)
    (hv : .inl (r, s') ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval (canonAuCpaM5R2 S b w hw0).handlePre (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth r :=
  m5CpaHandlePre_noDhSecrets S b s q (.inl (r, s'))
    (Eq.mp (congrArg (.inl (r, s') ∈ ·)
      (gsupp_reSampC_eq_of_deq (I := pqAuthPrimIface) (pqBaseSampFn w hw0)
        (pqBaseSampFn_deq w hw0) primWorstAns
        (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePre)
        (.cons s (.cons q .nil)))) hv) r s' rfl

theorem canonAuCpaM5_resume_noDhSecrets (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : (canonAuCpaM5R2 S b w hw0).σ.denote) (pv : (canonAuCpaM5R2 S b w hw0).π.denote)
    (y : Option Bytes) (v : (authCodec S).R.denote × (canonAuCpaM5R2 S b w hw0).σ.denote)
    (hv : v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval (canonAuCpaM5R2 S b w hw0).resume (.cons s (.cons pv (.cons y .nil))))) :
    NoDhSecretsAuth v.1 :=
  m5CpaResume_noDhSecrets S b s pv y v
    (Eq.mp (congrArg (v ∈ ·)
      (gsupp_reSampC_eq_of_deq (I := pqAuthPrimIface) (pqBaseSampFn w hw0)
        (pqBaseSampFn_deq w hw0) primWorstAns
        (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).resume)
        (.cons s (.cons pv (.cons y .nil))))) hv)

theorem canonAuCpaM5_handlePost_noDhSecrets (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : (canonAuCpaM5R2 S b w hw0).σ.denote) (q : (authCodec S).Q.denote)
    (v : (authCodec S).R.denote × (canonAuCpaM5R2 S b w hw0).σ.denote)
    (hv : v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval (canonAuCpaM5R2 S b w hw0).handlePost (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 :=
  m5CpaHandlePost_noDhSecrets S b s q v
    (Eq.mp (congrArg (v ∈ ·)
      (gsupp_reSampC_eq_of_deq (I := pqAuthPrimIface) (pqBaseSampFn w hw0)
        (pqBaseSampFn_deq w hw0) primWorstAns
        (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePost)
        (.cons s (.cons q .nil)))) hv)

private theorem gsupp_wrapInl_not_inr {S : Setup} {a : Ty pqAtomicSig}
    (cArm : Comp pqAtomicOps pqAuthPrimIface [a, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5CpaShadowStHTy))
    {w : ℕ} (hw0 : 0 < w) (x : a.denote) (s : m5CpaShadowStHTy.denote)
    (q : (authCodec S).Q.denote)
    (ch : Bytes × Bytes × Bytes) (pv : m5CpaPayloadAtomTy.denote) (s' : m5CpaShadowStHTy.denote)
    (hv : (.inr (ch, pv, s') : m5CpaPreAtomHTy.denote) ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (cpaM5WrapInlH cArm)))
        (.cons x (.cons s (.cons q .nil))))) :
    False := by
  have hv1 : (.inr (ch, pv, s') : m5CpaPreAtomHTy.denote) ∈ gsupp pqAuthPrimIface primWorstAns
      (wireEval (canonAuthPrimC tightWidths (cpaM5WrapInlH cArm)) (.cons x (.cons s (.cons q .nil)))) :=
    Eq.mp (congrArg ((.inr (ch, pv, s') : m5CpaPreAtomHTy.denote) ∈ ·)
      (gsupp_reSampC_eq_of_deq (I := pqAuthPrimIface) (pqBaseSampFn w hw0)
        (pqBaseSampFn_deq w hw0) primWorstAns _ _)) hv
  dsimp only [cpaM5WrapInlH, canonAuthPrimC, mapQueryComp, wireEval] at hv1
  obtain ⟨_, _, hret⟩ := mem_gsupp_bind hv1
  have hEq := mem_gsupp_pure hret
  cases hEq

private theorem bByte0_eval_le (P' : EvalParams) (_hW0 : P'.W0 ≤ 116508) :
    B_byte0.eval P' ≤ 2500000 := by
  dsimp only [B_byte0, Lin10.const, Lin10.eval]; omega

private theorem cpaM5N0_le (S : Setup) (b : QueryBudget) :
    cpaM5N0 S b ≤ 2 * (b.q_total + 1) := by
  unfold cpaM5N0; omega

private theorem primWorstAns_vshpOK {B_mk B_dom B_ad B_arg : Lin10}
    (P' : EvalParams) (hW : P'.w1 + P'.w2 + P'.w3 + P'.w4 ≤ P'.W0)
    (g : pqPrfHmacIface.Tag) (sa : VShp) (x : (pqPrfHmacIface.dom g).denote)
    (y : (pqPrfHmacIface.cod g).denote)
    (hwf : wfShp (pqPrfHmacIface.dom g) sa = true)
    (hx : VShpOK P' (pqPrfHmacIface.dom g) x sa)
    (hchk : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval.checkQueryArgShp
      B_mk B_dom B_ad B_arg g sa = true)
    (hy : liftAnsPr primWorstAns g x y) :
    VShpOK P' (pqPrfHmacIface.cod g) y
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval.evalQueryAnsShp .worst g sa) := by
  rcases g with g0 | _
  · exact hmWorstAns_vshpOK P' hW (.inl g0) sa x y hwf hx hchk hy
  · exact False.elim hy

private theorem sendPre_chOK_of_eval {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hw0 : 0 < w) (hSide : AuIntSide S b w n) (hqn : q_cap ≤ n) (hq_cap : q_cap ≤ 2 ^ 20)
    (hcLe : c0 + c1 ≤ 2 * b.q_total)
    (cArm : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, m5CpaShadowStHTy, (authCodec S).Q]
      m5CpaPreAtomHTy)
    (hCaps : compCapsOK (m5Kmax b) (cpaM5N0 S b) (canonPrfHmacC tightWidths (liftPrimToHmC cArm)))
    (hArm : Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReach.checkCpaSendPreWorstB
      cpaM5FpS (shiftU0Shp cpaM5FpS) cpaChOutS cpaM5PayS cpaM5FpS B_resp_on_worst 67110912
      (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) = true)
    (P : EvalParams) (hu0 : P.u0 = c0) (hu1 : P.u1 = c1) (hN0 : P.N0 = cpaM5N0 S b)
    (hW0 : P.W0 = q_cap / 9) (hr0 : P.r0 = 0) (hr1 : P.r1 = 0)
    (hW : P.w1 + P.w2 + P.w3 + P.w4 ≤ P.W0)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (x : authSendQAtomicTy.denote)
    (hArg : VShpOK P authSendQAtomicTy x qSendArgShp)
    (hSt : VShpOK P m5CpaShadowStHTy s cpaM5FpS)
    (hQ : VShpOK P (authCodec S).Q ((authCodec S).qenc t) qFullShp)
    (ch : Bytes × Bytes × Bytes) (pv : m5CpaPayloadAtomTy.denote) (s' : m5CpaShadowStHTy.denote)
    (hv : (.inr (ch, pv, s') : m5CpaPreAtomHTy.denote) ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths cArm))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))))) :
    cpaChOK n ch := by
  let _ : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) :=
    (auHmWS w hw0).domCodec
  let _ : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote),
    (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  have hv1 : (.inr (ch, pv, s') : m5CpaPreAtomHTy.denote) ∈ gsupp pqAuthPrimIface primWorstAns
      (wireEval (canonAuthPrimC tightWidths cArm) (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))) :=
    Eq.mp (congrArg ((.inr (ch, pv, s') : m5CpaPreAtomHTy.denote) ∈ ·)
      (gsupp_reSampC_eq_of_deq (I := pqAuthPrimIface) (pqBaseSampFn w hw0)
        (pqBaseSampFn_deq w hw0) primWorstAns _ _)) hv
  have hvL : (.inr (ch, pv, s') : m5CpaPreAtomHTy.denote) ∈ gsupp pqPrfHmacIface (liftAnsPr primWorstAns)
      (wireEval (canonPrfHmacC tightWidths (liftPrimToHmC cArm))
        (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil)))) := by
    rw [← liftPrimToHmC_canon tightWidths cArm, liftPrimToHmC_gsupp]
    exact hv1
  have hPF := m5CompParamsFit2 (B_byte := B_byte0) (B_ad := B_ad_worst) (B_arg := B_byte0)
    hSide hq_cap hcLe ⟨rfl, rfl⟩ bByte0_eval_le ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    P hu0 hu1 (hN0 ▸ cpaM5N0_le S b) hW0 hr0 hr1 hW
  have hCaps' : compCapsOK (m5Kmax b) P.N0 (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) :=
    hN0 ▸ hCaps
  let r := evalCompShp false .worst B_byte0 B_mk0 B_dom0 B_ad_worst B_byte0 L_list0 N_nat0
    [qSendArgShp, cpaM5FpS, qFullShp] (canonPrfHmacC tightWidths (liftPrimToHmC cArm))
  have hArm0 : (match r.2 with
      | .sum (.prod rShp sL) (.prod chS (.prod payS sR)) =>
          r.1 && leShp sL (shiftU0Shp cpaM5FpS) && shpFitsB B_resp_on_worst L_list0 N_nat0 rShp &&
            Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntRespMax.checkRespShpB 67110912 rShp &&
            leShp chS cpaChOutS && leShp payS cpaM5PayS && leShp sR cpaM5FpS
      | _ => false) = true := hArm
  rcases hr2 : r.2 with _ | _ | _ | _ | _ | ⟨sl, sr⟩ | _ | _ <;>
    simp only [hr2] at hArm0 <;> try exact Bool.noConfusion hArm0
  rcases sl with _ | _ | _ | _ | ⟨rShp, sL⟩ | _ | _ | _ <;>
    first | exact Bool.noConfusion hArm0 | skip
  rcases sr with _ | _ | _ | _ | ⟨chS, sr2⟩ | _ | _ | _ <;>
    first | exact Bool.noConfusion hArm0 | skip
  rcases sr2 with _ | _ | _ | _ | ⟨payS, sR⟩ | _ | _ | _ <;>
    first | exact Bool.noConfusion hArm0 | skip
  simp only [Bool.and_eq_true] at hArm0
  obtain ⟨hSupp, _, _, _⟩ := evalCompShp_sound (liftAnsPr primWorstAns)
    (fun P' hW' => primWorstAns_vshpOK P' hW')
    (canonPrfHmacC tightWidths (liftPrimToHmC cArm)) false [qSendArgShp, cpaM5FpS, qFullShp] P
    (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) hPF hCaps'
    (And.intro hArg (And.intro hSt (And.intro hQ trivial))) hArm0.1.1.1.1.1.1
  have hvOut : VShpOK P m5CpaPreAtomHTy (.inr (ch, pv, s'))
      (.sum (.prod rShp sL) (.prod chS (.prod payS sR))) := by
    have h0 : VShpOK P m5CpaPreAtomHTy (.inr (ch, pv, s')) r.2 := hSupp _ hvL
    rwa [hr2] at h0
  have hCh : VShpOK P m5CpaChOutAtomTy ch cpaChOutS :=
    vshpOK_mono hW m5CpaChOutAtomTy ch cpaChOutS_meta_ok.1 hArm0.1.1.2 hvOut.2.2.1
  have hm0 : ch.2.1.length ≤ P.W0 := by
    have := hCh.2.1; change ch.2.1.length ≤ (Lin10.wireW 1).eval P at this
    dsimp only [Lin10.wireW, Lin10.eval] at this; omega
  have hm1 : ch.2.2.length ≤ P.W0 := by
    have := hCh.2.2; change ch.2.2.length ≤ (Lin10.wireW 1).eval P at this
    dsimp only [Lin10.wireW, Lin10.eval] at this; omega
  exact ⟨by omega, by omega⟩

private theorem evalParams_eq {A B : EvalParams}
    (h1 : A.u0 = B.u0) (h2 : A.u1 = B.u1) (h3 : A.N0 = B.N0)
    (h4 : A.w1 = B.w1) (h5 : A.w2 = B.w2) (h6 : A.w3 = B.w3) (h7 : A.w4 = B.w4)
    (h8 : A.W0 = B.W0) (h9 : A.r0 = B.r0) (h10 : A.r1 = B.r1) : A = B := by
  cases A; cases B; dsimp only at *; subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; rfl

/-- Worst-case `cpaChOK n ch` on pausing `.inr` steps of `(canonAuCpaM5R2 S b w hw0).handlePre`
under `auCpaAns w hw0`. -/
theorem canonAuCpaM5_pre_chOK {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hqn : q_cap ≤ n) (hq_cap : q_cap ≤ 2 ^ 20)
    (hcLe : c0 + c1 < 2 * b.q_total)
    {s : (canonAuCpaM5R2 S b w (by have := hSide.1.1; omega)).σ.denote}
    {t : AuthQuery S} (hlen : ((authGame S).encQ t).length ≤ q_cap)
    (hR : CpaM5Reach2 S b q_cap c0 c1 s)
    {ch : Bytes × Bytes × Bytes}
    {pv : (canonAuCpaM5R2 S b w (by have := hSide.1.1; omega)).π.denote}
    {s' : (canonAuCpaM5R2 S b w (by have := hSide.1.1; omega)).σ.denote}
    (hv : (.inr (ch, pv, s') : m5CpaPreAtomHTy.denote) ∈
      gsupp (auCpaJ w (by have := hSide.1.1; omega)) (auCpaAns w (by have := hSide.1.1; omega))
        (wireEval (canonAuCpaM5R2 S b w (by have := hSide.1.1; omega)).handlePre
          (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    cpaChOK n ch := by
  have hw0 : 0 < w := by have := hSide.1.1; omega
  let F := AuthKindFuels.ofBudget S b
  let P := m5CpaQueryParams S b q_cap c0 c1 t
  obtain ⟨hu0, hu1, hN0, hW0, hr0, hr1, hW, hQ⟩ :=
    m5CpaQueryParams_props (b := b) (c0 := c0) (c1 := c1) hSide.2.2.1 t hlen
  have hSt : VShpOK P m5CpaShadowStHTy s cpaM5FpS := by
    have h0 := vshpOK_w14Free (cpaM5BaseParams S b q_cap c0 c1) P.w1 P.w2 P.w3 P.w4
      m5CpaShadowStHTy s cpaM5FpS_meta_ok.2.2.1 hR
    have heq : { cpaM5BaseParams S b q_cap c0 c1 with w1 := P.w1, w2 := P.w2, w3 := P.w3, w4 := P.w4 } = P :=
      evalParams_eq hu0.symm hu1.symm hN0.symm rfl rfl rfl rfl hW0.symm hr0.symm hr1.symm
    rwa [heq] at h0
  obtain ⟨_, _, _, _, _, _, _, _, cp5p, cp6p, _, _, _, _, _, _, _, _⟩ := m5CpaCanon_capsOK hSide
  obtain ⟨_, _, _, _, w5p, w6p, _, _, _, _, _, _, _, _⟩ := m5CpaArms_worst_ok S F
  rw [m5Cpa_reSampHandlePre_eq_dispatch S b w hw0] at hv
  exact gsupp_dispatchAuthQ (Γ := [m5CpaShadowStHTy, (authCodec S).Q]) (out := m5CpaPreAtomHTy)
    (auCpaAns w hw0) .v1 _ _ _ _ _ _ _ _ _ _ _ _
    (.cons s (.cons ((authCodec S).qenc t) .nil))
    (P := fun v' => ∀ ch' pv' s'', v' = .inr (ch', pv', s'') → cpaChOK n ch')
    (fun u _ _ hy ch' pv' s'' hEq => (gsupp_wrapInl_not_inr _ hw0 u s _ ch' pv' s'' (hEq ▸ hy)).elim)
    (fun u _ _ hy ch' pv' s'' hEq => (gsupp_wrapInl_not_inr _ hw0 u s _ ch' pv' s'' (hEq ▸ hy)).elim)
    (fun x _ _ hy ch' pv' s'' hEq => (gsupp_wrapInl_not_inr _ hw0 x s _ ch' pv' s'' (hEq ▸ hy)).elim)
    (fun x _ _ hy ch' pv' s'' hEq => (gsupp_wrapInl_not_inr _ hw0 x s _ ch' pv' s'' (hEq ▸ hy)).elim)
    (fun x hx _ hy ch' pv' s'' hEq =>
      sendPre_chOK_of_eval hw0 hSide hqn hq_cap hcLe.le (cpaM5Arm5Pre S F) cp5p
        w5p P hu0 hu1 hN0 hW0 hr0 hr1 hW s t x
        (by change (authCodec S).qenc t = _ at hx; rw [hx] at hQ; exact hQ.2.2.2.2.2.2.2.2.2.2)
        hSt hQ ch' pv' s'' (hEq ▸ hy))
    (fun x hx _ hy ch' pv' s'' hEq =>
      sendPre_chOK_of_eval hw0 hSide hqn hq_cap hcLe.le (cpaM5Arm6Pre S F) cp6p
        w6p P hu0 hu1 hN0 hW0 hr0 hr1 hW s t x
        (by change (authCodec S).qenc t = _ at hx; rw [hx] at hQ; exact hQ.2.2.2.2.2.2.2.2.2.2.2.2)
        hSt hQ ch' pv' s'' (hEq ▸ hy))
    (fun x _ _ hy ch' pv' s'' hEq => (gsupp_wrapInl_not_inr _ hw0 x s _ ch' pv' s'' (hEq ▸ hy)).elim)
    (fun x _ _ hy ch' pv' s'' hEq => (gsupp_wrapInl_not_inr _ hw0 x s _ ch' pv' s'' (hEq ▸ hy)).elim)
    (fun x _ _ hy ch' pv' s'' hEq => (gsupp_wrapInl_not_inr _ hw0 x s _ ch' pv' s'' (hEq ▸ hy)).elim)
    (fun x _ _ hy ch' pv' s'' hEq => (gsupp_wrapInl_not_inr _ hw0 x s _ ch' pv' s'' (hEq ▸ hy)).elim)
    (fun x _ _ hy ch' pv' s'' hEq => by
      dsimp only [reSampC, canonAuthPrimC, mapQueryComp, wireEval] at hy
      have hp := mem_gsupp_pure hy
      rw [hEq] at hp; cases hp)
    (fun x _ _ hy ch' pv' s'' hEq => (gsupp_wrapInl_not_inr _ hw0 x s _ ch' pv' s'' (hEq ▸ hy)).elim)
    (.inr (ch, pv, s')) hv ch pv s' rfl

/-- `GsuppFiniteAll` for `auCpaAns w hw0`. -/
theorem auCpaAns_gsuppFiniteAll (w : ℕ) (hw0 : 0 < w) :
    GsuppFiniteAll (auCpaJ w hw0) (auCpaAns w hw0) := by
  intro α oa
  refine (pqAuthPrim_gsuppFiniteAll (pqBaseSampFn w hw0) authAnsCap oa).subset
    (gsupp_mono_ans (fun g _ y hy => ?_) oa)
  exact le_trans hy (auPTagCapG_le (by unfold authAnsCap; decide) g)

/-- `CompXB` for `exactX` on any `auCpaJ w hw0` computation under `auCpaAns w hw0`. -/
theorem auCpa_compXB_exactX (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (auCpaJ w hw0) Γ t) :
    CompXB (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) cm
      (exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) cm) :=
  compXB_exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
    (auCpaAns_gsuppFiniteAll w hw0) cm

end StaticGuards

/-! ## §3. O(1)-Kernel `phaseFuel` / `compilePhase` / `TransFieldsEq` Bridges -/

private theorem phaseFuel_le_refl {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    (B : ℕ) (pc : PhaseCode) (cm : Comp O I Γ t) :
    pc.tPre + (B * cm.cost + pc.xMax) + pc.tSuf + 1 ≤ phaseFuel B pc cm :=
  le_rfl

private theorem phaseFuel_canonAuCpaM5NatRC2_pre (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (n : ℕ) {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    phaseFuel 35 (canonAuCpaM5NatRC2 S b hw64 n).pre cm =
      ((70 * (n + 1) + 30000) + 5) +
        (35 * cm.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
        (15 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 :=
  rfl

private theorem phaseFuel_canonAuCpaM5NatRC2_post (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (n : ℕ) {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    phaseFuel 35 (canonAuCpaM5NatRC2 S b hw64 n).post cm =
      ((70 * (n + 1) + 30000) + 5) +
        (35 * cm.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
        (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 :=
  rfl

private theorem authM5CpaKs_eq (S : Setup) (b : QueryBudget) (n : ℕ) :
    authM5CpaKs S b n =
      pqCanonKindList 10850 (authKindCounts b 0) n 280 100 6800050000 (authM5CpaSplitNums S b) :=
  rfl

private theorem auCpaM5_pre_stepFuel_on_arith (hCost qTot cOn m0 n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10725 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1)) +
      (15 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 ≤
    min (((70 * (n + 1) + 30000) + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (15 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
      ((10850 * cOn + 4000000000 * (m0 + 1) + 280 * (n + 1) + 6800050000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10725 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10725 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
  exact le_min (by omega) (by omega)

private theorem auCpaM5_pre_stepFuel_off_arith (hCost qTot cOff n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10035 * cOff + 30 * (n + 1) + 400000000) +
      (15 + (2 + 2 * 150000)) + 1 ≤
    min (((70 * (n + 1) + 30000) + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (15 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
      ((10850 * cOff + 400000000 + 100 * (n + 1) + 400000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10035 * cOff + 30 * (n + 1) + 400000000)
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10035 * cOff + 30 * (n + 1) + 400000000)
  exact le_min (by omega) (by omega)

private theorem auCpaM5_post_stepFuel_on_arith (hCost qTot cOn m0 n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10725 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1)) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 ≤
    min (((70 * (n + 1) + 30000) + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
      ((10850 * cOn + 4000000000 * (m0 + 1) + 280 * (n + 1) + 6800050000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10725 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10725 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
  exact le_min (by omega) (by omega)

private theorem auCpaM5_post_stepFuel_off_arith (hCost qTot cOff n rio : ℕ) :
    ((70 * (n + 1) + 30000) + 5) +
      min (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
        (10035 * cOff + 30 * (n + 1) + 400000000) +
      (7 + (2 + 2 * 150000)) + 1 ≤
    min (((70 * (n + 1) + 30000) + 5) +
          (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1))) +
          (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1)
      ((10850 * cOff + 400000000 + 100 * (n + 1) + 400000) + rio) := by
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10035 * cOff + 30 * (n + 1) + 400000000)
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (qTot + 1) + 150 * (n + 1)))
    (10035 * cOff + 30 * (n + 1) + 400000000)
  exact le_min (by omega) (by omega)

private theorem auCpaM5_pre_stepFuel_ge (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    {hw0 : 0 < w} (n : ℕ) (t : AuthQuery S) :
    let E := pqAuthEMF w
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let R := canonAuCpaM5R2 S b w hw0
    let rc := canonAuCpaM5NatRC2 S b hw64 n
    let sp := authM5CpaSplitNums S b
    let m0 := authKindCounts b 0
    let tD := 70 * (n + 1) + 30000
    let tS := if (authGame S).kind t = 0 then 26 * (n + 1) + 3400000000 else 150000
    let tB := if (authGame S).kind t = 0 then
        min (35 * R.handlePre.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10725 * sp.cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
      else
        min (35 * R.handlePre.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10035 * sp.cOff + 30 * (n + 1) + 400000000)
    (natPrePC hw0 (pqCanonFB w (authNIO n)) (compReq E EC R.handlePre) 0 (compLen E EC R.handlePre)
      tD tS authQLay (layW_authQ hw64) (authRSer w [true])
      (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [true]) 3).tPre + tB +
    (natPrePC hw0 (pqCanonFB w (authNIO n)) (compReq E EC R.handlePre) 0 (compLen E EC R.handlePre)
      tD tS authQLay (layW_authQ hw64) (authRSer w [true])
      (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [true]) 3).tSuf + 1 ≤
    stepFuel w (phaseFuel 35 rc.pre R.handlePre) (authM5CpaKs S b n) (authGame S) t := by
  intro E EC R rc sp m0 tD tS tB
  have h1 := phaseFuel_canonAuCpaM5NatRC2_pre S b hw64 n R.handlePre
  have h2 := authM5CpaKs_eq S b n
  dsimp only [natPrePC, tD, tB, tS]
  by_cases h0 : (authGame S).kind t = 0
  · simp only [h0, ↓reduceIte]
    rw [h1, h2, stepFuel_pqCanonKindList_zero (hk0 := h0)]
    exact auCpaM5_pre_stepFuel_on_arith R.handlePre.cost b.q_total sp.cOn m0 n
      (runnerIOK * (((authGame S).encQ t).length / w + 1))
  · simp only [h0, ↓reduceIte]
    have hk1 := ((authGame_kind_Zero_or_One S t).2.mp h0).1
    rw [h1, h2, stepFuel_pqCanonKindList_one (hk1 := hk1)]
    exact auCpaM5_pre_stepFuel_off_arith R.handlePre.cost b.q_total sp.cOff n
      (runnerIOK * (((authGame S).encQ t).length / w + 1))

private theorem auCpaM5_post_stepFuel_ge (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    {hw0 : 0 < w} (n : ℕ) (t : AuthQuery S) :
    let E := pqAuthEMF w
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let R := canonAuCpaM5R2 S b w hw0
    let rc := canonAuCpaM5NatRC2 S b hw64 n
    let sp := authM5CpaSplitNums S b
    let m0 := authKindCounts b 0
    let tD := 70 * (n + 1) + 30000
    let tS := if (authGame S).kind t = 0 then 26 * (n + 1) + 3400000000 else 150000
    let tB := if (authGame S).kind t = 0 then
        min (35 * R.handlePost.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10725 * sp.cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
      else
        min (35 * R.handlePost.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10035 * sp.cOff + 30 * (n + 1) + 400000000)
    (natHandlePC hw0 (pqCanonFB w (authNIO n)) (compReq E EC R.handlePost) 0
      (compLen E EC R.handlePost) tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tPre + tB +
    (natHandlePC hw0 (pqCanonFB w (authNIO n)) (compReq E EC R.handlePost) 0
      (compLen E EC R.handlePost) tD tS authQLay (layW_authQ hw64) (authRSer w []) 3).tSuf + 1 ≤
    stepFuel w (phaseFuel 35 rc.post R.handlePost) (authM5CpaKs S b n) (authGame S) t := by
  intro E EC R rc sp m0 tD tS tB
  have h1 := phaseFuel_canonAuCpaM5NatRC2_post S b hw64 n R.handlePost
  have h2 := authM5CpaKs_eq S b n
  dsimp only [natHandlePC, tD, tB, tS]
  by_cases h0 : (authGame S).kind t = 0
  · simp only [h0, ↓reduceIte]
    rw [h1, h2, stepFuel_pqCanonKindList_zero (hk0 := h0)]
    exact auCpaM5_post_stepFuel_on_arith R.handlePost.cost b.q_total sp.cOn m0 n
      (runnerIOK * (((authGame S).encQ t).length / w + 1))
  · simp only [h0, ↓reduceIte]
    have hk1 := ((authGame_kind_Zero_or_One S t).2.mp h0).1
    rw [h1, h2, stepFuel_pqCanonKindList_one (hk1 := hk1)]
    exact auCpaM5_post_stepFuel_off_arith R.handlePost.cost b.q_total sp.cOff n
      (runnerIOK * (((authGame S).encQ t).length / w + 1))

private theorem auCpaM5_tB_on_arith {cAt cUnif xVal qTot cOn m0 n : ℕ}
    (hu : 35 * cAt ≤ 35 * cUnif) (hc : 35 * cAt ≤ 1575 * cOn)
    (hx : xVal ≤ min (4000000000 * (qTot + 1) + 150 * (n + 1))
      (9100 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))) :
    35 * cAt + xVal ≤ min (35 * cUnif + (4000000000 * (qTot + 1) + 150 * (n + 1)))
      (10725 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1)) := by
  have h1 := le_trans hx (Nat.min_le_left _ _)
  have h2 := le_trans hx (Nat.min_le_right _ _)
  exact le_min (by omega) (by omega)

private theorem auCpaM5_tB_off_arith {cAt cUnif xVal qTot cOff n : ℕ}
    (hu : 35 * cAt ≤ 35 * cUnif) (hc : 35 * cAt ≤ 35 * cOff)
    (hx : xVal ≤ min (4000000000 * (qTot + 1) + 150 * (n + 1))
      (10000 * cOff + 30 * (n + 1) + 400000000)) :
    35 * cAt + xVal ≤ min (35 * cUnif + (4000000000 * (qTot + 1) + 150 * (n + 1)))
      (10035 * cOff + 30 * (n + 1) + 400000000) := by
  have h1 := le_trans hx (Nat.min_le_left _ _)
  have h2 := le_trans hx (Nat.min_le_right _ _)
  exact le_min (by omega) (by omega)

private theorem hp1_zero_le (hb dI d0 d1 : ℕ) :
    hb + dI ≤ hb + dI + 0 * d0 + 0 * d1 := by omega

private theorem hp1_add_c0 {base c0 c1 d0 d1 inc : ℕ} (h : inc ≤ d0) :
    base + c0 * d0 + c1 * d1 + inc ≤ base + (c0 + 1) * d0 + c1 * d1 := by
  rw [Nat.add_one_mul]; omega

private theorem hp1_add_c1 {base c0 c1 d0 d1 inc : ℕ} (h : inc ≤ d1) :
    base + c0 * d0 + c1 * d1 + inc ≤ base + c0 * d0 + (c1 + 1) * d1 := by
  rw [Nat.add_one_mul]; omega

private theorem hp2_add_c0 {base c0 c1 d0 d1 dR inc : ℕ} (h : inc ≤ d0) :
    (base + c0 * d0 + c1 * d1 + dR) + inc ≤ (base + (c0 + 1) * d0 + c1 * d1) + dR := by
  rw [Nat.add_one_mul]; omega

private theorem hp2_add_c1 {base c0 c1 d0 d1 dR inc : ℕ} (h : inc ≤ d1) :
    (base + c0 * d0 + c1 * d1 + dR) + inc ≤ (base + c0 * d0 + (c1 + 1) * d1) + dR := by
  rw [Nat.add_one_mul]; omega

private theorem cpaM5_pre_compilePhase_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    (n tD tS : ℕ) (hw0 : 0 < w) :
    let E := pqAuthEMF w
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let R := canonAuCpaM5R2 S b w hw0
    let rc := canonAuCpaM5NatRC2 S b hw64 n
    compilePhase w E EC rc.pre R.handlePre =
      compilePhase w E EC
        (natPrePC hw0 (pqCanonFB w (authNIO n)) (compReq E EC R.handlePre) 0
          (compLen E EC R.handlePre) tD tS authQLay (layW_authQ hw64) (authRSer w [true])
          (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [true]) 3)
        R.handlePre := by
  cases Subsingleton.elim (by omega : 0 < w) hw0; rfl

private theorem cpaM5_post_compilePhase_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    (n tD tS : ℕ) (hw0 : 0 < w) :
    let E := pqAuthEMF w
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let R := canonAuCpaM5R2 S b w hw0
    let rc := canonAuCpaM5NatRC2 S b hw64 n
    compilePhase w E EC rc.post R.handlePost =
      compilePhase w E EC
        (natHandlePC hw0 (pqCanonFB w (authNIO n)) (compReq E EC R.handlePost) 0
          (compLen E EC R.handlePost) tD tS authQLay (layW_authQ hw64) (authRSer w []) 3)
        R.handlePost := by
  cases Subsingleton.elim (by omega : 0 < w) hw0; rfl

set_option linter.constructorNameAsVariable false in
private theorem rcpaM5_phases_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    (n : ℕ) (hw0 : 0 < w) :
    let nIO := authNIO n
    let rc := canonAuCpaM5NatRC2 S b hw64 n
    let E := pqAuthEMF w
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let R := canonAuCpaM5R2 S b w hw0
    let pcInit := natInitPC hw0 (pqCanonFB w nIO) (pqCanonHB w nIO) (compReq E EC R.init) 1000000000
      (compLen E EC R.init) (70 * (nIO + 1) + 30000) 10000 unitLay (layW_unit w) (unitSer w []) 3
    let pcCD := natCdPC hw0 (pqCanonFB w nIO) (compReq E EC R.chDone) 1000000000
      (compLen E EC R.chDone) 30000 (30 * (nIO + 1) + 40000000) boolLay (layW_bool w)
      (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen []) 3
    let pcRes := natResPC hw0 (pqCanonFB w nIO) (compReq E EC R.resume) (authM5CpaXR n)
      (compLen E EC R.resume) (70 * (nIO + 1) + 30000) (26 * (nIO + 1) + 3400000000)
      (optPbLay authMaxWireLen) (layW_optPb (w := w) (by omega) authMaxWireLen) (authRSer w []) 3
    let pcFin := natFin2PC hw0 (pqCanonFB w nIO) (compReq E EC R.finish) (authM5CpaXF b n)
      (compLen E EC R.finish) (70 * (nIO + 1) + 30000) (30 * (nIO + 1) + 40000000)
      (fin2PairLay (optPbLay authMaxWireLen))
      (layW_fin2Pair (layW_optPb (w := w) (by omega) authMaxWireLen)) (boolSer w []) 3
    (authM5CpaTrans S b hw64 n).initP = compilePhase w E EC pcInit R.init ∧
    (authM5CpaTrans S b hw64 n).tInit = phaseFuel 35 pcInit R.init ∧
    (authM5CpaTrans S b hw64 n).chDoneP = compilePhase w E EC pcCD R.chDone ∧
    (authM5CpaTrans S b hw64 n).tCD = phaseFuel 35 pcCD R.chDone ∧
    (authM5CpaTrans S b hw64 n).resumeP = compilePhase w E EC pcRes R.resume ∧
    (authM5CpaTrans S b hw64 n).tRes = phaseFuel 35 pcRes R.resume ∧
    (authM5CpaTrans S b hw64 n).finishP = compilePhase w E EC pcFin R.finish ∧
    (authM5CpaTrans S b hw64 n).tFin = phaseFuel 35 pcFin R.finish ∧
    (authM5CpaTrans S b hw64 n).handlePreP = compilePhase w E EC rc.pre R.handlePre ∧
    (authM5CpaTrans S b hw64 n).tPre = phaseFuel 35 rc.pre R.handlePre ∧
    (authM5CpaTrans S b hw64 n).handlePostP = compilePhase w E EC rc.post R.handlePost ∧
    (authM5CpaTrans S b hw64 n).tPost = phaseFuel 35 rc.post R.handlePost ∧
    (authM5CpaTrans S b hw64 n).tPreK = authM5CpaKs S b n ∧
    (authM5CpaTrans S b hw64 n).tPostK = authM5CpaKs S b n := by
  cases Subsingleton.elim (by omega : 0 < w) hw0
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option linter.style.haveILetI false in
private theorem cpaM5G_redGenOK2HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w) :
    letI := (auCpaWS w hw0).domCodec
    letI := (auCpaWS w hw0).pairCodec
    RedGenOK2HT (I := auCpaJ w hw0) 35 w RAMMacros.none sEnc
      (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuCpaM5R2 S b w hw0) := by
  cases Subsingleton.elim (by omega : 0 < w) hw0
  exact canonAuCpaM5G_redGenOK2HT S b hw64 hw192

theorem canonAuCpaM5R2_eq_reSamp (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    canonAuCpaM5R2 S b w hw0 =
      reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 tightWidths (aeadCpaM5_1KeyKindProgH S b)) :=
  rfl

set_option linter.constructorNameAsVariable false in
theorem authM5CpaTrans_eq_arm2T (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (hw0 : 0 < w) :
    authM5CpaTrans S b hw n =
      arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (canonAuCpaM5R2 S b w hw0) (canonAuCpaM5NatRC2 S b hw n)
        (authM5CpaKs S b n) (authM5CpaKs S b n) := by
  cases Subsingleton.elim (by omega : 0 < w) hw0; rfl

set_option linter.constructorNameAsVariable false in
theorem authM5CpaTrans_fields_eq_arm2T (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (hw0 : 0 < w) :
    let T₁ := authM5CpaTrans S b hw n
    let T₂ := arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuCpaM5R2 S b w hw0) (canonAuCpaM5NatRC2 S b hw n)
      (authM5CpaKs S b n) (authM5CpaKs S b n)
    TransFieldsEq
      T₁.initP T₂.initP T₁.chDoneP T₂.chDoneP T₁.resumeP T₂.resumeP T₁.finishP T₂.finishP
      T₁.handlePreP T₂.handlePreP T₁.handlePostP T₂.handlePostP
      T₁.tInit T₂.tInit T₁.tCD T₂.tCD T₁.tRes T₂.tRes T₁.tFin T₂.tFin T₁.tPre T₂.tPre
      T₁.tPost T₂.tPost T₁.tPreK T₂.tPreK T₁.tPostK T₂.tPostK := by
  cases Subsingleton.elim (by omega : 0 < w) hw0
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## §4. All 6 Native Phase Closers (`PhaseOKG` + `< canonSpace` Touched + Canonical Decode) -/

section OpaquePhaseClosers

attribute [local irreducible] canonAuCpaM5R2 aeadCpaM5_1KeyKindProgH pqBaseSampFn
  pqAuthEMF pqECNatAuthPrimG canonAuCpaM5NatRC2 authM5CpaSplitNums authM5CpaKs

private theorem auCpaM5_layoutOK (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    (hw0 : 0 < w) (nIO : ℕ) :
    let R := canonAuCpaM5R2 S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.init) ∧
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.handlePre) ∧
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.chDone) ∧
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.resume) ∧
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.handlePost) ∧
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq (pqAuthEMF w) EC R.finish) := by
  obtain ⟨⟨_, r1⟩, ⟨_, r2⟩, ⟨_, r3⟩, ⟨_, r4⟩, ⟨_, r5⟩, ⟨_, r6⟩⟩ := cpaM5H_phases_le S b hw64 hw0
  exact ⟨pqCanonLayoutOK r1, pqCanonLayoutOK r2, pqCanonLayoutOK r3,
    pqCanonLayoutOK r4, pqCanonLayoutOK r5, pqCanonLayoutOK r6⟩

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **1/6 (`init`)**: `PhaseOKG ∧ (touched < canonSpace)` at `hp_init = auCpaM5Hp1 S b w hw0 n 0 0`. -/
theorem auCpaM5_init_core {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    {Q_bare Q_short : (g : pqAuthPrimIface.Tag) → (pqAuthPrimIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n)
    (D : AuCpaM5DynReachG S b Q_bare Q_short q_cap hSide)
    (x : Unit) (hx : ((cpaWire (authGame S)).cIn₁.encode x).length ≤ authNIO n) :
    let hw64 := hSide.1.1
    let hw0 := hw0Of64 hw64
    letI := (auCpaWS w hw0).domCodec
    letI := (auCpaWS w hw0).pairCodec
    let Rcpa := authM5CpaTrans S b hw64 n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) Rcpa.initP Rcpa.tInit
      (RAMSnapshot.empty numRegs) ((cpaWire (authGame S)).cIn₁.encode x)
      (canonAuCpaM5R2 S b w hw0).init (.cons x .nil) id
      (fun p r =>
        (cpaWire (authGame S)).cAIn.decodeOut p.1 = r.1 ∧
          NatInvAt w sEnc (pqCanonHB w (authNIO n)) (auCpaM5Hp1 S b w hw0 n 0 0)
            (auCpaM5Hm S b n) (canonAuCpaM5R2 S b w hw0).σ p.2 r.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
        (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none Rcpa.initP Rcpa.tInit
          (RAMSnapshot.empty numRegs) ((cpaWire (authGame S)).cIn₁.encode x)) →
      ∀ a ∈ c_end.touched, a < Sp) := by
  cases x
  have hw64 := hSide.1.1
  have hw192 := hSide.1.2
  have hw0 := hw0Of64 hw64
  let _ := (auCpaWS w hw0).domCodec
  let _ := (auCpaWS w hw0).pairCodec
  let nIO := authNIO n
  let E := pqAuthEMF w
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let R := canonAuCpaM5R2 S b w hw0
  let pcInit := natInitPC hw0 (pqCanonFB w nIO) (pqCanonHB w nIO) (compReq E EC R.init) 1000000000
    (compLen E EC R.init) (70 * (nIO + 1) + 30000) 10000 unitLay (layW_unit w) (unitSer w []) 3
  have hRcpa := rcpaM5_phases_eq S b hw64 n hw0
  change PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) (authM5CpaTrans S b hw64 n).initP
      (authM5CpaTrans S b hw64 n).tInit _ _ _ _ _ _ ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
        (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none
          (authM5CpaTrans S b hw64 n).initP (authM5CpaTrans S b hw64 n).tInit _ _) → _)
  rw [hRcpa.1, hRcpa.2.1]
  have htS := (cpaM5TS_all_le_max n).1
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS
  have hW := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS hSide.2.2.2
  have hL := (auCpaM5_layoutOK S b hw64 hw0 nIO).1
  have hGen := cpaM5G_redGenOK2HT S b hw64 hw192 hw0
  have hg := hGen.init (auCpa_compXB_exactX w hw0 R.init)
  have htB : 35 * R.init.cost + exactX (auCpaAns w hw0) E EC R.init (.cons () .nil) ≤
      35 * R.init.cost + 1000000000 :=
    Nat.add_le_add_left D.xInit _
  have hHm : auCpaM5Hp1 S b w hw0 n 0 0 ≤ auCpaM5Hm S b n :=
    Nat.le_of_add_right_le
      (Nat.le_of_add_right_le (auCpaM5Hp_le_hm (hw0 := hw0) hSide (Nat.zero_le _) (Nat.zero_le _)).1)
  have hΔ : pqCanonHB w nIO + ((70 * (nIO + 1) + 30000) + (35 * R.init.cost + 1000000000)) ≤
      auCpaM5Hp1 S b w hw0 n 0 0 :=
    hp1_zero_le _ _ _ _
  have hin := inOK_pqCanonHB_of_len hw0 hSide.2.2.2 hx
  have htD := unitLay_ndesSlopeTD_le hw192 hx
  exact natInit_phaseOKG_and_touched_at (I := auCpaJ w hw0)
    (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auCpaAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.init)
    (auCpaM5Hp1 S b w hw0 n 0 0) (auCpaM5Hm S b n) 1000000000
    (35 * R.init.cost + 1000000000) (70 * (nIO + 1) + 30000) 10000
    (phaseFuel 35 pcInit R.init)
    hB unitLay (layW_unit w) rfl (unitSer w []) (unitSer_t w []) R.init hg le_rfl
    (cpaWire (authGame S)).cAIn.decodeOut hW hL hΔ hHm
    ((cpaWire (authGame S)).cIn₁.encode ()) hin (unit_layEnc ()).symm (unit_layOK ()) trivial
    htD (unitSer_tS_le w) (fun a => by cases a; rfl) htB (phaseFuel_le_refl 35 pcInit R.init)
    D.fitsInit

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **2/6 (`chDone`)**: `PhaseOKG ∧ (touched < canonSpace) ∧ (cCh.decode = some)`. -/
theorem auCpaM5_cd_core {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    {Q_bare Q_short : (g : pqAuthPrimIface.Tag) → (pqAuthPrimIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n)
    (D : AuCpaM5DynReachG S b Q_bare Q_short q_cap hSide)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) (hsum : c0 + c1 ≤ 2 * b.q_total)
    (snap : RAMSnapshot numRegs) (s : (canonAuCpaM5R2 S b w (hw0Of64 hSide.1.1)).σ.denote) (bb : Bool)
    (hInv : NatInvAt w sEnc (pqCanonHB w (authNIO n))
      (auCpaM5Hp1 S b w (hw0Of64 hSide.1.1) n c0 c1) (auCpaM5Hm S b n)
      (canonAuCpaM5R2 S b w (hw0Of64 hSide.1.1)).σ snap s)
    (hs : D.Reach2 c0 c1 s) :
    let hw64 := hSide.1.1
    let hw0 := hw0Of64 hw64
    letI := (auCpaWS w hw0).domCodec
    letI := (auCpaWS w hw0).pairCodec
    let Rcpa := authM5CpaTrans S b hw64 n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) Rcpa.chDoneP Rcpa.tCD snap
      ((cpaWire (authGame S)).cAOut.encode bb)
      (canonAuCpaM5R2 S b w hw0).chDone (.cons s (.cons bb .nil)) id
      (fun p c' =>
        (cpaWire (authGame S)).cCh.decodeOut p.1 = c' ∧
          NatInvAt w sEnc (pqCanonHB w (authNIO n)) (auCpaM5HpCD S b w hw0 n c0 c1)
            (auCpaM5Hm S b n) (canonAuCpaM5R2 S b w hw0).σ p.2 s) ∧
    ((∀ a ∈ snap.touched, a < Sp) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
          (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none Rcpa.chDoneP Rcpa.tCD
            snap ((cpaWire (authGame S)).cAOut.encode bb)) →
        (∀ a ∈ c_end.touched, a < Sp) ∧
          ∃ ch tail, (cpaWire (authGame S)).cCh.decode out = some (ch, tail)) := by
  have hw64 := hSide.1.1
  have hw192 := hSide.1.2
  have hw0 := hw0Of64 hw64
  let _ := (auCpaWS w hw0).domCodec
  let _ := (auCpaWS w hw0).pairCodec
  let nIO := authNIO n
  let E := pqAuthEMF w
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let R := canonAuCpaM5R2 S b w hw0
  let SC := pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen []
  let pc := natCdPC hw0 (pqCanonFB w nIO) (compReq E EC R.chDone) 1000000000
    (compLen E EC R.chDone) 30000 (30 * (nIO + 1) + 40000000) boolLay (layW_bool w) SC 3
  have hRcpa := rcpaM5_phases_eq S b hw64 n hw0
  change PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) (authM5CpaTrans S b hw64 n).chDoneP
      (authM5CpaTrans S b hw64 n).tCD _ _ _ _ _ _ ∧
    (_ → ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
        (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none
          (authM5CpaTrans S b hw64 n).chDoneP (authM5CpaTrans S b hw64 n).tCD _ _) → _)
  rw [hRcpa.2.2.1, hRcpa.2.2.2.1]
  have htS_max := (cpaM5TS_all_le_max n).2.2.1
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have hW := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hSide.2.2.2
  have hL := (auCpaM5_layoutOK S b hw64 hw0 nIO).2.2.1
  have hGen := cpaM5G_redGenOK2HT S b hw64 hw192 hw0
  have hg := hGen.chDone (auCpa_compXB_exactX w hw0 R.chDone)
  have htB : 35 * R.chDone.cost + exactX (auCpaAns w hw0) E EC R.chDone (.cons s (.cons bb .nil)) ≤
      35 * R.chDone.cost + 1000000000 :=
    Nat.add_le_add_left (D.xChDone bb hc0 hc1 hsum hs) _
  have hHm : auCpaM5HpCD S b w hw0 n c0 c1 ≤ auCpaM5Hm S b n :=
    Nat.le_of_add_right_le (auCpaM5Hp_le_hm (hw0 := hw0) hSide hc0 hc1).1
  have hΔ : auCpaM5Hp1 S b w hw0 n c0 c1 + (30000 + (35 * R.chDone.cost + 1000000000)) ≤
      auCpaM5HpCD S b w hw0 n c0 c1 := le_rfl
  have hbs_len := cpa_cAOut_len_le S n bb
  have hin := inOK_pqCanonHB_of_len hw0 hSide.2.2.2 hbs_len
  have htD : ndesSlopeTD boolLay w ((cpaWire (authGame S)).cAOut.encode bb).length ≤ 30000 :=
    boolLay_ndesSlopeTD_le_30k hw192 bb
  have hFits := D.fitsChDone bb hc0 hc1 hsum hs
  let Pser : (Bytes × Bytes × Bytes) → Prop := fun c => (BitCodec.encode c).length ≤ 200
  have hGs : ∀ ch ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval R.chDone (.cons s (.cons bb .nil))), Pser ch := fun ch hch => by
    have hEq := D.chDoneOut bb hc0 hc1 hsum hs ch hch
    rw [hEq]; dsimp only [Pser]; decide
  have htSC : ∀ c, Pser c → 5 + SC.time c + 5 ≤ 30 * (nIO + 1) + 40000000 := by
    intro c hc
    have ht := pbTripleSer_time_le w authMaxAdLen authMaxMsgLen authMaxMsgLen c
    dsimp only [SC, Pser] at hc ⊢; omega
  have hOut_dec : ∀ c, Pser c → (cpaWire (authGame S)).cCh.decodeOut (SC.bits c) = c := by
    intro c _
    rw [pbTripleSer_bits]
    exact nativeWire_decodeOut_encode lawful_cpaCh ([], [], []) c
  have hlB : (compileComp w E EC R.chDone pc.offs pc.dst pc.pre.length).length =
      compLen E EC R.chDone := hg.toGenOKCF.1 _ _ _
  have hfuel := phaseFuel_le_refl 35 pc R.chDone
  have hdsBits := desSerOKG_of_V (O := pqAtomicOps) (A := auCpaAns w hw0) (cm := R.chDone)
    (natDesSerOK_cdVR_at (I := auCpaJ w hw0) hw0 RAMMacros.none sEnc
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.chDone)
      (auCpaM5Hp1 S b w hw0 n c0 c1) (auCpaM5HpCD S b w hw0 n c0 c1) (auCpaM5Hm S b n) 1000000000
      (compLen E EC R.chDone) (35 * R.chDone.cost + 1000000000) 30000 (30 * (nIO + 1) + 40000000)
      boolLay (layW_bool w) rfl SC
      (compileComp w E EC R.chDone pc.offs pc.dst pc.pre.length) hlB
      (fun bs' c => bs' = SC.bits c) Pser
      (fun v => v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0) (wireEval R.chDone (.cons s (.cons bb .nil))))
      hGs hW hL hΔ hHm htSC (fun _ _ => rfl) snap s hInv
      ((cpaWire (authGame S)).cAOut.encode bb) hin (bool_layEnc bb).symm (bool_layOK bb) trivial htD)
  have hPhaseBits := phaseOKG_of_genOKCF hg.toGenOKCF pc le_rfl snap
    ((cpaWire (authGame S)).cAOut.encode bb) (.cons s (.cons bb .nil)) htB hfuel
    id (fun p c => p.1 = SC.bits c ∧
      NatInvAt w sEnc (pqCanonHB w nIO) (auCpaM5HpCD S b w hw0 n c0 c1) (auCpaM5Hm S b n) R.σ p.2 s)
    hdsBits hFits
  refine ⟨phaseOKG_mono_rel hPhaseBits (fun p c ⟨heq, hi⟩ =>
      ⟨by rw [heq, pbTripleSer_bits]; exact nativeWire_decodeOut_encode lawful_cpaCh ([], [], []) c,
        hi⟩),
    fun hsnap_tch out c_end ho => ⟨?_, ?_⟩⟩
  · exact (natCD_phaseOKG_and_touched_at (I := auCpaJ w hw0)
      (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auCpaAns w hw0) E EC
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.chDone)
      (auCpaM5Hp1 S b w hw0 n c0 c1) (auCpaM5HpCD S b w hw0 n c0 c1) (auCpaM5Hm S b n) 1000000000
      (35 * R.chDone.cost + 1000000000) 30000 (30 * (nIO + 1) + 40000000)
      (phaseFuel 35 pc R.chDone)
      hB boolLay (layW_bool w) rfl SC (pbTripleSer_t w authMaxAdLen authMaxMsgLen authMaxMsgLen [])
      R.chDone hg le_rfl (cpaWire (authGame S)).cCh.decodeOut Pser hGs hW hL hΔ hHm htSC hOut_dec
      snap hsnap_tch hInv ((cpaWire (authGame S)).cAOut.encode bb) hin
      (bool_layEnc bb).symm (bool_layOK bb) trivial htD htB hfuel hFits).2 ho
  · obtain ⟨out', c', hsome, -, -, ch, -, -, hrel⟩ :=
      phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auCpaAns w hw0) (fun _ _ => True) _ _
        snap ((cpaWire (authGame S)).cAOut.encode bb) R.chDone (.cons s (.cons bb .nil)) id _
        hPhaseBits (compQFit_true _ _ _) (wireAnsPred (auCpaAns w hw0)) (fun _ _ _ _ hy => hy)
        (some (out, c_end)) ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    have hout : out = SC.bits ch := hrel.1
    rw [hout, pbTripleSer_bits]
    refine ⟨ch, [], ?_⟩
    change BitCodec.decode (BitCodec.encode ch) = some (ch, [])
    simpa only [List.append_nil] using lawful_cpaCh ch []

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **3/6 (`resume`)**: `PhaseOKG ∧ (touched < canonSpace) ∧ (out = encode (decR t out))`.
Note: in `auCpaM5`, the pausing query `t` already advanced the heap counter to `(c0 + 1, c1)`
during `pre`, while `D.Reach2 c0 c1 s` and `D.PayOK c0 c1 pv` sit at `(c0, c1)` and transition to
`D.Reach2 (c0 + 1) c1 v.2` on `resume`. -/
theorem auCpaM5_res_core {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    {Q_bare Q_short : (g : pqAuthPrimIface.Tag) → (pqAuthPrimIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n)
    (D : AuCpaM5DynReachG S b Q_bare Q_short q_cap hSide)
    (hc0 : c0 < authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) (hsum : c0 + c1 < 2 * b.q_total)
    (t : AuthQuery S) (snap : RAMSnapshot numRegs)
    (pv : (canonAuCpaM5R2 S b w (hw0Of64 hSide.1.1)).π.denote)
    (s : (canonAuCpaM5R2 S b w (hw0Of64 hSide.1.1)).σ.denote) (y : Option Bytes)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n)
    (hInv : NatInvAt w sEnc (pqCanonHB w (authNIO n))
      (auCpaM5Hp1 S b w (hw0Of64 hSide.1.1) n (c0 + 1) c1) (auCpaM5Hm S b n)
      (.prod (canonAuCpaM5R2 S b w (hw0Of64 hSide.1.1)).π (canonAuCpaM5R2 S b w (hw0Of64 hSide.1.1)).σ)
      snap (pv, s))
    (hs : D.Reach2 c0 c1 s) (hpay : D.PayOK c0 c1 pv) :
    let hw64 := hSide.1.1
    let hw0 := hw0Of64 hw64
    letI := (auCpaWS w hw0).domCodec
    letI := (auCpaWS w hw0).pairCodec
    let Rcpa := authM5CpaTrans S b hw64 n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) Rcpa.resumeP Rcpa.tRes snap
      ((cpaWire (authGame S)).cIn₂.encode y)
      (canonAuCpaM5R2 S b w hw0).resume (.cons s (.cons pv (.cons y .nil)))
      (fun p => ((authCodec S).rdec t p.1, p.2))
      (fun p z =>
        (authGame S).decR t p.1 = z.1 ∧
          NatInvAt w sEnc (pqCanonHB w (authNIO n)) (auCpaM5Hp2 S b w hw0 n (c0 + 1) c1)
            (auCpaM5Hm S b n) (canonAuCpaM5R2 S b w hw0).σ p.2 z.2) ∧
    ((∀ a ∈ snap.touched, a < Sp) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
          (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none Rcpa.resumeP Rcpa.tRes
            snap ((cpaWire (authGame S)).cIn₂.encode y)) →
        (∀ a ∈ c_end.touched, a < Sp) ∧ out = BitCodec.encode ((authGame S).decR t out)) := by
  have hw64 := hSide.1.1
  have hw192 := hSide.1.2
  have hw0 := hw0Of64 hw64
  let _ := (auCpaWS w hw0).domCodec
  let _ := (auCpaWS w hw0).pairCodec
  let nIO := authNIO n
  let E := pqAuthEMF w
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let R := canonAuCpaM5R2 S b w hw0
  let hLY := layW_optPb (w := w) (by omega) authMaxWireLen
  let pcRes := natResPC hw0 (pqCanonFB w nIO) (compReq E EC R.resume) (authM5CpaXR n)
    (compLen E EC R.resume) (70 * (nIO + 1) + 30000) (26 * (nIO + 1) + 3400000000)
    (optPbLay authMaxWireLen) hLY (authRSer w []) 3
  have hRcpa := rcpaM5_phases_eq S b hw64 n hw0
  change PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) (authM5CpaTrans S b hw64 n).resumeP
      (authM5CpaTrans S b hw64 n).tRes _ _ _ _ _ _ ∧
    (_ → ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
        (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none
          (authM5CpaTrans S b hw64 n).resumeP (authM5CpaTrans S b hw64 n).tRes _ _) → _)
  rw [hRcpa.2.2.2.2.1, hRcpa.2.2.2.2.2.1]
  have htS_max := (cpaM5TS_all_le_max n).2.2.2.2
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have hW := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hSide.2.2.2
  have hL := (auCpaM5_layoutOK S b hw64 hw0 nIO).2.2.2.1
  have hGen := cpaM5G_redGenOK2HT S b hw64 hw192 hw0
  have hg := hGen.resume (auCpa_compXB_exactX w hw0 R.resume)
  have htB : 35 * R.resume.cost + exactX (auCpaAns w hw0) E EC R.resume (.cons s (.cons pv (.cons y .nil))) ≤
      35 * R.resume.cost + authM5CpaXR n :=
    Nat.add_le_add_left (D.xResume y hc0 hc1 hsum hy hs hpay) _
  have hHm : auCpaM5Hp2 S b w hw0 n (c0 + 1) c1 ≤ auCpaM5Hm S b n :=
    Nat.le_of_add_right_le (auCpaM5Hp_le_hm (hw0 := hw0) hSide (Nat.succ_le_of_lt hc0) hc1).2
  have hΔ : auCpaM5Hp1 S b w hw0 n (c0 + 1) c1 +
      ((70 * (nIO + 1) + 30000) + (35 * R.resume.cost + authM5CpaXR n)) ≤
      auCpaM5Hp2 S b w hw0 n (c0 + 1) c1 := le_rfl
  have hin := inOK_pqCanonHB_of_len hw0 hSide.2.2.2 hy
  have hNIO := fits_authNIO_of_ramWidthOK hSide.2.2.2
  have hyFit := valFitsW_of_cpaYOK S hw0 hNIO hy
  have htD := optPbLay_ndesSlopeTD_le hw192 hy
  have hFits := D.fitsResume y hc0 hc1 hsum hy hs hpay
  let Pser : (authCodec S).R.denote → Prop := fun r =>
    NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤ nIO + 8 * 2 ^ 23 + 2048
  have hnIO := authNIO_ge_n n
  have hPG : ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), Pser v.1 := fun v hv =>
    ⟨canonAuCpaM5_resume_noDhSecrets S b hw0 s pv y v hv,
     le_trans ((D.reachResume y hc0 hc1 hsum hy hs hpay v hv).2 t)
       (Nat.add_le_add_right (Nat.add_le_add_right hnIO _) _)⟩
  have htSR : ∀ r, Pser r → 5 + (authRSer w []).time r + 5 ≤ 26 * (nIO + 1) + 3400000000 := by
    intro r ⟨hno, hrlen⟩
    have h23 := authRSer_worstCase_ansCap23_le w (π := []) (by simp) t hno hrlen
    omega
  have hOut_dec : ∀ r, Pser r → (authGame S).decR t ((authRSer w []).bits r) =
      (authCodec S).rdec t r := by
    intro r ⟨hno, _⟩; rw [authRSer_bits w [] t hno, authGame_decR_encode]
  have hfuel := phaseFuel_le_refl 35 pcRes R.resume
  let B_any := max (canonSpace S b (b.q_ro + b.q_roRoot) nIO) (snap.touched.sup id + 1)
  have hsnap_any : ∀ a ∈ snap.touched, a < B_any := fun a ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)
  have hB_any : auCpaM5Hm S b n + (26 * (nIO + 1) + 3400000000) ≤ B_any := le_trans hB (Nat.le_max_left _ _)
  let mkRes {B : ℕ} {R' : Type} (hB' : auCpaM5Hm S b n + (26 * (nIO + 1) + 3400000000) ≤ B)
      (hsnap' : ∀ a ∈ snap.touched, a < B) (dec : (authCodec S).R.denote → R') (decR : List Bool → R')
      (hOut : ∀ r, Pser r → decR ((authRSer w []).bits r) = dec r) :=
    natRes_phaseOKG_and_touched_at (I := auCpaJ w hw0) (B := B) hw0 RAMMacros.none sEnc (auCpaAns w hw0) E EC
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.resume)
      (auCpaM5Hp1 S b w hw0 n (c0 + 1) c1) (auCpaM5Hp2 S b w hw0 n (c0 + 1) c1) (auCpaM5Hm S b n)
      (authM5CpaXR n) (35 * R.resume.cost + authM5CpaXR n)
      (70 * (nIO + 1) + 30000) (26 * (nIO + 1) + 3400000000) (phaseFuel 35 pcRes R.resume)
      hB' (optPbLay authMaxWireLen) hLY rfl (authRSer w []) (authRSer_t w []) R.resume hg le_rfl
      dec decR Pser hPG hW hL (by decide) hΔ hHm htSR hOut
      snap hsnap' hInv ((cpaWire (authGame S)).cIn₂.encode y) hin
      (optPb_layEnc authMaxWireLen y).symm (optPb_layOK authMaxWireLen y) hyFit htD htB hfuel hFits
  refine ⟨(mkRes hB_any hsnap_any ((authCodec S).rdec t) ((authGame S).decR t) hOut_dec).1,
    fun hsnap_tch out c_end ho => ⟨(mkRes hB hsnap_tch ((authCodec S).rdec t) ((authGame S).decR t) hOut_dec).2 ho, ?_⟩⟩
  obtain ⟨out', c', hsome, -, -, v, -, hvg, hrel⟩ :=
    phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auCpaAns w hw0) (fun _ _ => True) _ _
      snap ((cpaWire (authGame S)).cIn₂.encode y) R.resume (.cons s (.cons pv (.cons y .nil)))
      (fun p => ((authRSer w []).bits p.1, p.2)) _
      (mkRes hB_any hsnap_any (fun r => (authRSer w []).bits r) id (fun _ _ => rfl)).1
      (compQFit_true _ _ _) (wireAnsPred (auCpaAns w hw0)) (fun _ _ _ _ hy0 => hy0) (some (out, c_end)) ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
  have hout_eq : out = (authRSer w []).bits v.1 := hrel.1
  rw [hout_eq, authRSer_bits w [] t (canonAuCpaM5_resume_noDhSecrets S b hw0 s pv y v hvg),
    authGame_decR_encode]

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **4/6 (`finish`)**: `PhaseOKG ∧ (touched < canonSpace) ∧ (cOut.decode = some)` at any
`hp_cur + auCpaM5DeltaFin ≤ auCpaM5Hm`. -/
theorem auCpaM5_fin_core {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 hp_cur : ℕ}
    {Q_bare Q_short : (g : pqAuthPrimIface.Tag) → (pqAuthPrimIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n)
    (D : AuCpaM5DynReachG S b Q_bare Q_short q_cap hSide)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) (hsum : c0 + c1 ≤ 2 * b.q_total)
    (hΔ : hp_cur + auCpaM5DeltaFin S b w (hw0Of64 hSide.1.1) n ≤ auCpaM5Hm S b n)
    (snap : RAMSnapshot numRegs) (s : (canonAuCpaM5R2 S b w (hw0Of64 hSide.1.1)).σ.denote)
    (bb : Bool) (y : Option Bytes)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n)
    (hInv : NatInvAt w sEnc (pqCanonHB w (authNIO n)) hp_cur (auCpaM5Hm S b n)
      (canonAuCpaM5R2 S b w (hw0Of64 hSide.1.1)).σ snap s)
    (hs : D.Reach2 c0 c1 s) :
    let hw64 := hSide.1.1
    let hw0 := hw0Of64 hw64
    letI := (auCpaWS w hw0).domCodec
    letI := (auCpaWS w hw0).pairCodec
    let Rcpa := authM5CpaTrans S b hw64 n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    let bs := (cpaWire (authGame S)).cAOut.encode bb ++ (cpaWire (authGame S)).cIn₂.encode y
    PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) Rcpa.finishP Rcpa.tFin snap bs
      (canonAuCpaM5R2 S b w hw0).finish (.cons s (.cons bb (.cons y .nil))) id
      (fun p o => (cpaWire (authGame S)).cOut.decodeOut p.1 = o) ∧
    ((∀ a ∈ snap.touched, a < Sp) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
          (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none Rcpa.finishP Rcpa.tFin
            snap bs) →
        (∀ a ∈ c_end.touched, a < Sp) ∧
          ∃ o' tail, (cpaWire (authGame S)).cOut.decode out = some (o', tail)) := by
  have hw64 := hSide.1.1
  have hw192 := hSide.1.2
  have hw0 := hw0Of64 hw64
  let _ := (auCpaWS w hw0).domCodec
  let _ := (auCpaWS w hw0).pairCodec
  let nIO := authNIO n
  let E := pqAuthEMF w
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let R := canonAuCpaM5R2 S b w hw0
  let bs := (cpaWire (authGame S)).cAOut.encode bb ++ (cpaWire (authGame S)).cIn₂.encode y
  let LBY := fin2PairLay (optPbLay authMaxWireLen)
  let hLBY := layW_fin2Pair (layW_optPb (w := w) (by omega) authMaxWireLen)
  let pc := natFin2PC hw0 (pqCanonFB w nIO) (compReq E EC R.finish) (authM5CpaXF b n)
    (compLen E EC R.finish) (70 * (nIO + 1) + 30000) (30 * (nIO + 1) + 40000000)
    LBY hLBY (boolSer w []) 3
  have hRcpa := rcpaM5_phases_eq S b hw64 n hw0
  change PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) (authM5CpaTrans S b hw64 n).finishP
      (authM5CpaTrans S b hw64 n).tFin _ bs _ _ _ _ ∧
    (_ → ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
        (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none
          (authM5CpaTrans S b hw64 n).finishP (authM5CpaTrans S b hw64 n).tFin _ bs) → _)
  rw [hRcpa.2.2.2.2.2.2.1, hRcpa.2.2.2.2.2.2.2.1]
  have htS_max := (cpaM5TS_all_le_max n).2.2.1
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have hW := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hSide.2.2.2
  have hL := (auCpaM5_layoutOK S b hw64 hw0 nIO).2.2.2.2.2
  have hGen := cpaM5G_redGenOK2HT S b hw64 hw192 hw0
  have hg := hGen.finish (auCpa_compXB_exactX w hw0 R.finish)
  have htB : 35 * R.finish.cost + exactX (auCpaAns w hw0) E EC R.finish (.cons s (.cons bb (.cons y .nil))) ≤
      35 * R.finish.cost + authM5CpaXF b n :=
    Nat.add_le_add_left (D.xFin bb y hc0 hc1 hsum hy hs) _
  have hbs_len : bs.length ≤ nIO + 1 := by
    have hbb : ((cpaWire (authGame S)).cAOut.encode bb).length = 1 := by cases bb <;> rfl
    dsimp only [bs]; rw [List.length_append, hbb]; omega
  have hin := inOK_pqCanonHB_of_len_add1 hw0 hSide.2.2.2 hbs_len
  have hNIO := fits_authNIO_of_ramWidthOK hSide.2.2.2
  have hbyFit : ValFitsW w sEnc (.prod .bool (.opt (PB authMaxWireLen))) (bb, y) :=
    ⟨trivial, valFitsW_of_cpaYOK S hw0 hNIO hy⟩
  have hbyEnc : bs = layEnc sEnc (fin2PairLay (optPbLay authMaxWireLen)) (bb, y) := by
    dsimp only [bs]; rw [fin2Pair_layEnc, optPb_layEnc]; rfl
  have hbyOK := fin2Pair_layOK (optPbLay authMaxWireLen) (b := bb) (optPb_layOK authMaxWireLen y)
  have htD := fin2PairLay_ndesSlopeTD_le hw192 hbs_len
  have hFits := D.fitsFin bb y hc0 hc1 hsum hy hs
  have hlB : (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length).length =
      compLen E EC R.finish := hg.toGenOKCF.1 _ _ _
  have hfuel := phaseFuel_le_refl 35 pc R.finish
  have hdsBits := desSerOKG_of_V (O := pqAtomicOps) (A := auCpaAns w hw0) (cm := R.finish)
    (natDesSerOK_fin2VR_at (I := auCpaJ w hw0) hw0 RAMMacros.none sEnc
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish)
      hp_cur (auCpaM5Hm S b n) (authM5CpaXF b n) (compLen E EC R.finish)
      (35 * R.finish.cost + authM5CpaXF b n) (70 * (nIO + 1) + 30000) (30 * (nIO + 1) + 40000000)
      LBY hLBY rfl (boolSer w [])
      (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length) hlB
      (fun bs' o => bs' = (boolSer w []).bits o) (fun _ => True)
      (fun v => v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
        (wireEval R.finish (.cons s (.cons bb (.cons y .nil)))))
      (fun _ _ => trivial) hW hL (by decide) hΔ
      (fun o _ => boolSer_tS_le w nIO o) (fun _ _ => rfl) snap s hInv
      bs hin hbyEnc hbyOK hbyFit htD)
  have hPhaseBits := phaseOKG_of_genOKCF hg.toGenOKCF pc le_rfl snap bs
    (.cons s (.cons bb (.cons y .nil))) htB hfuel
    id (fun p o => p.1 = (boolSer w []).bits o) hdsBits hFits
  refine ⟨phaseOKG_mono_rel hPhaseBits (fun p o heq => by rw [heq]; cases o <;> rfl),
    fun hsnap_tch out c_end ho => ⟨?_, ?_⟩⟩
  · exact (natFin2_phaseOKG_and_touched_at (I := auCpaJ w hw0)
      (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auCpaAns w hw0) E EC
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.finish)
      hp_cur (auCpaM5Hm S b n) (authM5CpaXF b n) (35 * R.finish.cost + authM5CpaXF b n)
      (70 * (nIO + 1) + 30000) (30 * (nIO + 1) + 40000000)
      (phaseFuel 35 pc R.finish)
      hB LBY hLBY rfl (boolSer w []) (boolSer_t w []) R.finish hg le_rfl
      (cpaWire (authGame S)).cOut.decodeOut (fun _ => True) (fun _ _ => trivial)
      hW hL (by decide) hΔ (fun o _ => boolSer_tS_le w nIO o) (fun o _ => by cases o <;> rfl)
      snap hsnap_tch hInv bs hin hbyEnc hbyOK hbyFit htD htB hfuel hFits).2 ho
  · obtain ⟨out', c', hsome, -, -, o, -, -, hout⟩ :=
      phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auCpaAns w hw0) (fun _ _ => True) _ _
        snap bs R.finish (.cons s (.cons bb (.cons y .nil))) id _
        hPhaseBits (compQFit_true _ _ _) (wireAnsPred (auCpaAns w hw0)) (fun _ _ _ _ hy0 => hy0)
        (some (out, c_end)) ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    exact ⟨o, [], by dsimp only [id] at hout; rw [hout]; cases o <;> rfl⟩

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **5/6 (`handlePre`)**: per-kind `PhaseOKG (PreRel)` + `(touched < canonSpace) ∧ AuCpaPreOut`. -/
theorem auCpaM5_pre_core {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    {Q_bare Q_short : (g : pqAuthPrimIface.Tag) → (pqAuthPrimIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n) (hqn : q_cap ≤ n)
    (D : AuCpaM5DynReachG S b Q_bare Q_short q_cap hSide)
    (snap : RAMSnapshot numRegs) (s : (canonAuCpaM5R2 S b w (hw0Of64 hSide.1.1)).σ.denote)
    (t : AuthQuery S)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) (hsum : c0 + c1 < 2 * b.q_total)
    (hk0 : (authGame S).kind t = 0 → c0 < authKindCounts b 0)
    (hk1 : (authGame S).kind t ≠ 0 → c1 < authKindCounts b 1)
    (hlen : ((authGame S).encQ t).length ≤ q_cap)
    (hInv : NatInvAt w sEnc (pqCanonHB w (authNIO n))
      (auCpaM5Hp1 S b w (hw0Of64 hSide.1.1) n c0 c1) (auCpaM5Hm S b n)
      (canonAuCpaM5R2 S b w (hw0Of64 hSide.1.1)).σ snap s)
    (hs : D.Reach2 c0 c1 s) :
    let hw64 := hSide.1.1
    let hw0 := hw0Of64 hw64
    letI := (auCpaWS w hw0).domCodec
    letI := (auCpaWS w hw0).pairCodec
    let Rcpa := authM5CpaTrans S b hw64 n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    let c0' := if (authGame S).kind t = 0 then c0 + 1 else c0
    let c1' := if (authGame S).kind t = 0 then c1 else c1 + 1
    let hp' := auCpaM5Hp1 S b w hw0 n c0' c1'
    PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) Rcpa.handlePreP
      (stepFuel w Rcpa.tPre Rcpa.tPreK (authGame S) t) snap ((authGame S).encQ t)
      (canonAuCpaM5R2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) id
      (PreRel (canonAuCpaM5R2 S b w hw0) t (authGame S) (cpaWire (authGame S)).cCh
        (NatInvAt w sEnc (pqCanonHB w (authNIO n)) hp' (auCpaM5Hm S b n) (canonAuCpaM5R2 S b w hw0).σ)
        (fun sn pv s' => NatInvAt w sEnc (pqCanonHB w (authNIO n)) hp' (auCpaM5Hm S b n)
          (.prod (canonAuCpaM5R2 S b w hw0).π (canonAuCpaM5R2 S b w hw0).σ) sn (pv, s'))) ∧
    ((∀ a ∈ snap.touched, a < Sp) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
          (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none Rcpa.handlePreP
            (stepFuel w Rcpa.tPre Rcpa.tPreK (authGame S) t) snap ((authGame S).encQ t)) →
        (∀ a ∈ c_end.touched, a < Sp) ∧ AuCpaPreOut S t out) := by
  have hw64 := hSide.1.1
  have hw192 := hSide.1.2
  have hw0 := hw0Of64 hw64
  let _ := (auCpaWS w hw0).domCodec
  let _ := (auCpaWS w hw0).pairCodec
  let nIO := authNIO n
  let E := pqAuthEMF w
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let R := canonAuCpaM5R2 S b w hw0
  let rc := canonAuCpaM5NatRC2 S b hw64 n
  let sp := authM5CpaSplitNums S b
  let m0 := authKindCounts b 0
  let ρ : Env [R.σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
  let c0' := if (authGame S).kind t = 0 then c0 + 1 else c0
  let c1' := if (authGame S).kind t = 0 then c1 else c1 + 1
  have hc0_next : c0' ≤ authKindCounts b 0 := by
    dsimp only [c0']; split_ifs with h0; exact Nat.succ_le_of_lt (hk0 h0); exact hc0
  have hc1_next : c1' ≤ authKindCounts b 1 := by
    dsimp only [c1']; split_ifs with h0; exact hc1; exact Nat.succ_le_of_lt (hk1 h0)
  let hp_cur := auCpaM5Hp1 S b w hw0 n c0 c1
  let hp_next := auCpaM5Hp1 S b w hw0 n c0' c1'
  let tD := 70 * (n + 1) + 30000
  let tS := if (authGame S).kind t = 0 then 26 * (n + 1) + 3400000000 else 150000
  let tB := if (authGame S).kind t = 0 then
      min (35 * R.handlePre.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10725 * sp.cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
    else
      min (35 * R.handlePre.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10035 * sp.cOff + 30 * (n + 1) + 400000000)
  have hRcpa := rcpaM5_phases_eq S b hw64 n hw0
  change PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) (authM5CpaTrans S b hw64 n).handlePreP
      (stepFuel w (authM5CpaTrans S b hw64 n).tPre (authM5CpaTrans S b hw64 n).tPreK (authGame S) t) _ _ _ _ _ _ ∧
    (_ → ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
        (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none
          (authM5CpaTrans S b hw64 n).handlePreP
          (stepFuel w (authM5CpaTrans S b hw64 n).tPre (authM5CpaTrans S b hw64 n).tPreK (authGame S) t) _ _) → _)
  rw [hRcpa.2.2.2.2.2.2.2.2.1, hRcpa.2.2.2.2.2.2.2.2.2.1, hRcpa.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have htS_max : tS ≤ pqCanonTSMax nIO := by
    have hts := cpaM5TS_all_le_max n
    dsimp only [tS]; split_ifs <;> [exact hts.2.2.2.1; exact hts.2.1]
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have hW := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hSide.2.2.2
  have hL := (auCpaM5_layoutOK S b hw64 hw0 nIO).2.1
  have hHm : hp_next ≤ auCpaM5Hm S b n :=
    Nat.le_of_add_right_le
      (Nat.le_of_add_right_le (auCpaM5Hp_le_hm (hw0 := hw0) hSide hc0_next hc1_next).2)
  have hlen_n : ((authGame S).encQ t).length ≤ n := le_trans hlen hqn
  have hlen_nIO : ((authGame S).encQ t).length ≤ nIO := le_trans hlen_n (authNIO_ge_n n)
  have hin := inOK_pqCanonHB_of_len hw0 hSide.2.2.2 hlen_nIO
  have hqFit := authQ_valFitsW_of_fits hSide.2.2.1 hw64 t hin.1
  have htD : ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ tD :=
    le_trans (authQ_ndesSlopeTD_le (w := w) t hlen_n) (by dsimp only [tD]; omega)
  have hGen := cpaM5G_redGenOK2HT S b hw64 hw192 hw0
  have hg := hGen.handlePreAt (auCpa_compXB_exactX w hw0 R.handlePre)
  have hCostUnif := Nat.mul_le_mul_left 35 (costAtS_le_cost R.handlePre ρ)
  have hXB := D.xPre hc0 hc1 hsum hk0 hk1 hlen hs
  have htB_ok : 35 * costAtS R.handlePre ρ + exactX (auCpaAns w hw0) E EC R.handlePre ρ ≤ tB := by
    dsimp only [tB]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte] at hXB ⊢
      have hk_on : authQueryKind t = 0 := (authGame_kind_Zero_or_One S t).1.mp h0
      exact auCpaM5_tB_on_arith hCostUnif (canonAuCpaM5_costAtS_on_le S b w hw0 s t hk_on).1 hXB
    · simp only [h0, ↓reduceIte] at hXB ⊢
      have hk_off : authQueryKind t = 1 := ((authGame_kind_Zero_or_One S t).2.mp h0).2
      exact auCpaM5_tB_off_arith hCostUnif (canonAuCpaM5_costAtS_off_le S b w hw0 s t hk_off).1 hXB
  have hΔ : hp_cur + (tD + tB + 2) ≤ hp_next := by
    dsimp only [hp_cur, hp_next, c0', c1', auCpaM5Hp1]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte]
      refine hp1_add_c0 ?_
      dsimp only [tD, tB]; simp only [h0, ↓reduceIte]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.min_le_right _ _) _) _) ?_
      dsimp only [auCpaM5Delta0, pqCanonDelta, m0, sp]; omega
    · simp only [h0, ↓reduceIte]
      refine hp1_add_c1 ?_
      dsimp only [tD, tB]; simp only [h0, ↓reduceIte]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.min_le_right _ _) _) _) ?_
      dsimp only [auCpaM5Delta1, pqCanonDelta, sp]; omega
  let rSer := authRSer w [true]
  let chSer := pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [true]
  have hfuel_ok := auCpaM5_pre_stepFuel_ge S b hw64 (hw0 := hw0) n t
  have hCodeEq := cpaM5_pre_compilePhase_eq S b hw64 n tD tS hw0
  have hFits := D.fitsPre hc0 hc1 hsum hk0 hk1 hlen hs
  let Pser : (Ty.sum (authCodec S).R
      (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))).denote → Prop :=
    fun u => match u with
      | .inl r => NoDhSecretsAuth r ∧
          (BitCodec.encode ((authCodec S).rdec t r)).length ≤
            if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000
      | .inr c => (authGame S).kind t = 0 ∧ (BitCodec.encode c).length ≤ 12000000
  have hPGL : ∀ r s', .inl (r, s') ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval R.handlePre ρ) → Pser (.inl r) := fun r s' hv =>
    ⟨canonAuCpaM5_handlePre_noDhSecrets S b hw0 s _ r s' hv,
     (D.reachPre hc0 hc1 hsum hk0 hk1 hlen hs (.inl (r, s')) hv).2⟩
  have hPGR : ∀ c pv s', .inr (c, pv, s') ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0)
      (wireEval R.handlePre ρ) → Pser (.inr c) := fun c pv s' hv =>
    let h := D.reachPre hc0 hc1 hsum hk0 hk1 hlen hs (.inr (c, pv, s')) hv
    ⟨h.1, h.2.1⟩
  have htSL : ∀ r, Pser (.inl r) → 30 + rSer.time r ≤ tS := by
    intro r ⟨hno, hrlen⟩
    dsimp only [rSer, tS]; split_ifs with h0
    · simp only [h0, ↓reduceIte] at hrlen
      have h23 := authRSer_worstCase_ansCap23_le w (π := [true]) (by decide) t hno hrlen; omega
    · simp only [h0, ↓reduceIte] at hrlen
      have h24 := authRSer_pre_tS_le w t hno hrlen; omega
  have htSR : ∀ c, Pser (.inr c) → 30 + chSer.time c ≤ tS := by
    intro c ⟨h0, hclen⟩
    have ht := cpaChSer_time_le w authMaxAdLen authMaxMsgLen authMaxMsgLen c
    dsimp only [chSer, tS]; simp only [h0, ↓reduceIte]; omega
  have hOutL : ∀ r, Pser (.inl r) → (authGame S).decR t (rSer.bits r) = (authCodec S).rdec t r :=
    fun r ⟨hno, _⟩ => by rw [authRSer_bits w [true] t hno, authGame_decR_encode]
  have hOutR : ∀ c, Pser (.inr c) → (cpaWire (authGame S)).cCh.decodeOut (chSer.bits c) = c :=
    fun c _ => by rw [pbTripleSer_bits]; exact nativeWire_decodeOut_encode lawful_cpaCh ([], [], []) c
  let pc := natPrePC hw0 (pqCanonFB w nIO) (compReq E EC R.handlePre) 0 (compLen E EC R.handlePre)
    tD tS authQLay (layW_authQ hw64) rSer chSer 3
  have hlB : (compileComp w E EC R.handlePre pc.offs pc.dst pc.pre.length).length =
      compLen E EC R.handlePre := hg.toGenOKCF.1 _ _ _
  have hdsRaw := desSerOKG_of_V (O := pqAtomicOps) (A := auCpaAns w hw0) (cm := R.handlePre)
    (natDesSerOK_preV_at (I := auCpaJ w hw0) (π := R.π) hw0 RAMMacros.none sEnc
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handlePre)
      hp_cur hp_next hp_next (auCpaM5Hm S b n) 0 (compLen E EC R.handlePre) tB tD tS
      authQLay (layW_authQ hw64) authQLay_noList rSer chSer
      (compileComp w E EC R.handlePre pc.offs pc.dst pc.pre.length) hlB
      (fun r => rSer.bits r) id (cpaStrictDecCh S) Pser
      (fun v => v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0) (wireEval R.handlePre ρ))
      hPGL hPGR hW hL hΔ hHm hΔ hHm htSL htSR
      (fun _ _ => rfl) (fun c _ => by rw [pbTripleSer_bits]; exact cpaStrictDecCh_encode S c)
      snap s hInv ((authGame S).encQ t) hin (authQ_layEnc S t) (authQ_layOK S t) hqFit htD)
  have hPhaseRaw := phaseOKG_of_genOKCF hg.toGenOKCF pc le_rfl snap ((authGame S).encQ t) ρ htB_ok
    hfuel_ok id _ hdsRaw hFits
  let B_any := max (canonSpace S b (b.q_ro + b.q_roRoot) nIO) (snap.touched.sup id + 1)
  have hsnap_any : ∀ a ∈ snap.touched, a < B_any := fun a ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)
  have hB_any : auCpaM5Hm S b n + tS ≤ B_any := le_trans hB (Nat.le_max_left _ _)
  let mkPre {B : ℕ} (hB' : auCpaM5Hm S b n + tS ≤ B) (hsnap' : ∀ a ∈ snap.touched, a < B) :=
    natPre_phaseOKG_and_touched_at (I := auCpaJ w hw0) (B := B) hw0 RAMMacros.none sEnc (auCpaAns w hw0) E EC
      R (authGame S) (cpaWire (authGame S)).cCh (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handlePre)
      hp_cur hp_next hp_next (auCpaM5Hm S b n) 0 tB tD tS
      (stepFuel w (phaseFuel 35 rc.pre R.handlePre) (authM5CpaKs S b n) (authGame S) t)
      hB' authQLay (layW_authQ hw64) authQLay_noList
      rSer (authRSer_t w [true]) chSer (pbTripleSer_t w authMaxAdLen authMaxMsgLen authMaxMsgLen [true])
      hg le_rfl Pser hPGL hPGR hW hL hΔ hHm hΔ hHm htSL htSR hOutL hOutR
      snap hsnap' hInv hin (authQ_layEnc S t) (authQ_layOK S t) hqFit htD htB_ok hfuel_ok hFits
  refine ⟨by rw [hCodeEq]; exact (mkPre hB_any hsnap_any).1, fun hsnap_tch out c_end ho => ?_⟩
  rw [hCodeEq] at ho
  refine ⟨(mkPre hB hsnap_tch).2 ho, ?_⟩
  obtain ⟨out', c', hsome, -, -, v, -, hvg, hrel⟩ :=
    phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auCpaAns w hw0) (fun _ _ => True) _ _
      snap ((authGame S).encQ t) R.handlePre ρ id _ hPhaseRaw (compQFit_true _ _ _)
      (wireAnsPred (auCpaAns w hw0)) (fun _ _ _ _ hy0 => hy0) (some (out, c_end)) ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
  rcases v with ⟨r, s'⟩ | ⟨c, pv, s'⟩
  · obtain ⟨resp, hout, hresp, -⟩ := hrel
    have hout' : out = false :: resp := hout
    rw [hout']; dsimp only [AuCpaPreOut]
    have hno := canonAuCpaM5_handlePre_noDhSecrets S b hw0 s _ r s' hvg
    have hbits : rSer.bits r = BitCodec.encode ((authCodec S).rdec t r) := authRSer_bits w [true] t hno
    have hr_eq : resp = BitCodec.encode ((authCodec S).rdec t r) := by
      dsimp only [id] at hresp; exact hresp.trans hbits
    rw [hr_eq, authGame_decR_encode]
  · obtain ⟨chBits, hout, hch, -⟩ := hrel
    have hout' : out = true :: chBits := hout
    rw [hout']; dsimp only [AuCpaPreOut]
    exact cpaCh_decode_some_of_strictDec S hch (D.reachPre hc0 hc1 hsum hk0 hk1 hlen hs (.inr (c, pv, s')) hvg).2.1

set_option linter.style.haveILetI false in
set_option linter.constructorNameAsVariable false in
/-- **6/6 (`handlePost`)**: per-kind `PhaseOKG ∧ (touched < canonSpace) ∧ (out = encode (decR t out))`. -/
theorem auCpaM5_post_core {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    {Q_bare Q_short : (g : pqAuthPrimIface.Tag) → (pqAuthPrimIface.dom g).denote → Prop}
    (hSide : AuIntSide S b w n) (hqn : q_cap ≤ n)
    (D : AuCpaM5DynReachG S b Q_bare Q_short q_cap hSide)
    (snap : RAMSnapshot numRegs) (s : (canonAuCpaM5R2 S b w (hw0Of64 hSide.1.1)).σ.denote)
    (t : AuthQuery S)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) (hsum : c0 + c1 < 2 * b.q_total)
    (hk0 : (authGame S).kind t = 0 → c0 < authKindCounts b 0)
    (hk1 : (authGame S).kind t ≠ 0 → c1 < authKindCounts b 1)
    (hlen : ((authGame S).encQ t).length ≤ q_cap)
    (hInv : NatInvAt w sEnc (pqCanonHB w (authNIO n))
      (auCpaM5Hp2 S b w (hw0Of64 hSide.1.1) n c0 c1) (auCpaM5Hm S b n)
      (canonAuCpaM5R2 S b w (hw0Of64 hSide.1.1)).σ snap s)
    (hs : D.Reach2 c0 c1 s) :
    let hw64 := hSide.1.1
    let hw0 := hw0Of64 hw64
    letI := (auCpaWS w hw0).domCodec
    letI := (auCpaWS w hw0).pairCodec
    let Rcpa := authM5CpaTrans S b hw64 n
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    let c0' := if (authGame S).kind t = 0 then c0 + 1 else c0
    let c1' := if (authGame S).kind t = 0 then c1 else c1 + 1
    let hp' := auCpaM5Hp2 S b w hw0 n c0' c1'
    PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) Rcpa.handlePostP
      (stepFuel w Rcpa.tPost Rcpa.tPostK (authGame S) t) snap ((authGame S).encQ t)
      (canonAuCpaM5R2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))
      (fun p => ((authCodec S).rdec t p.1, p.2))
      (fun p z =>
        (authGame S).decR t p.1 = z.1 ∧
          NatInvAt w sEnc (pqCanonHB w (authNIO n)) hp' (auCpaM5Hm S b n)
            (canonAuCpaM5R2 S b w hw0).σ p.2 z.2) ∧
    ((∀ a ∈ snap.touched, a < Sp) →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
          (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none Rcpa.handlePostP
            (stepFuel w Rcpa.tPost Rcpa.tPostK (authGame S) t) snap ((authGame S).encQ t)) →
        (∀ a ∈ c_end.touched, a < Sp) ∧ out = BitCodec.encode ((authGame S).decR t out)) := by
  have hw64 := hSide.1.1
  have hw192 := hSide.1.2
  have hw0 := hw0Of64 hw64
  let _ := (auCpaWS w hw0).domCodec
  let _ := (auCpaWS w hw0).pairCodec
  let nIO := authNIO n
  let E := pqAuthEMF w
  let EC := pqECNatAuthPrimG w hw0 authAnsCap
  let R := canonAuCpaM5R2 S b w hw0
  let rc := canonAuCpaM5NatRC2 S b hw64 n
  let sp := authM5CpaSplitNums S b
  let m0 := authKindCounts b 0
  let ρ : Env [R.σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
  let c0' := if (authGame S).kind t = 0 then c0 + 1 else c0
  let c1' := if (authGame S).kind t = 0 then c1 else c1 + 1
  have hc0_next : c0' ≤ authKindCounts b 0 := by
    dsimp only [c0']; split_ifs with h0; exact Nat.succ_le_of_lt (hk0 h0); exact hc0
  have hc1_next : c1' ≤ authKindCounts b 1 := by
    dsimp only [c1']; split_ifs with h0; exact hc1; exact Nat.succ_le_of_lt (hk1 h0)
  let hp_cur := auCpaM5Hp2 S b w hw0 n c0 c1
  let hp_next := auCpaM5Hp2 S b w hw0 n c0' c1'
  let tD := 70 * (n + 1) + 30000
  let tS := if (authGame S).kind t = 0 then 26 * (n + 1) + 3400000000 else 150000
  let tB := if (authGame S).kind t = 0 then
      min (35 * R.handlePost.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10725 * sp.cOn + 4000000000 * (m0 + 1) + 150 * (n + 1))
    else
      min (35 * R.handlePost.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10035 * sp.cOff + 30 * (n + 1) + 400000000)
  have hRcpa := rcpaM5_phases_eq S b hw64 n hw0
  change PhaseOKG w RAMMacros.none sEnc (auCpaAns w hw0) (authM5CpaTrans S b hw64 n).handlePostP
      (stepFuel w (authM5CpaTrans S b hw64 n).tPost (authM5CpaTrans S b hw64 n).tPostK (authGame S) t) _ _ _ _ _ _ ∧
    (_ → ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := auCpaJ w hw0) (auCpaAns w hw0))
        (ramRunPhase (spec := wireSpec (auCpaJ w hw0)) w RAMMacros.none
          (authM5CpaTrans S b hw64 n).handlePostP
          (stepFuel w (authM5CpaTrans S b hw64 n).tPost (authM5CpaTrans S b hw64 n).tPostK (authGame S) t) _ _) → _)
  rw [hRcpa.2.2.2.2.2.2.2.2.2.2.1, hRcpa.2.2.2.2.2.2.2.2.2.2.2.1, hRcpa.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have htS_max : tS ≤ pqCanonTSMax nIO := by
    have hts := cpaM5TS_all_le_max n
    dsimp only [tS]; split_ifs <;> [exact hts.2.2.2.1; exact hts.2.1]
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have hW := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hSide.2.2.2
  have hL := (auCpaM5_layoutOK S b hw64 hw0 nIO).2.2.2.2.1
  have hHm : hp_next ≤ auCpaM5Hm S b n :=
    Nat.le_of_add_right_le (auCpaM5Hp_le_hm (hw0 := hw0) hSide hc0_next hc1_next).2
  have hlen_n : ((authGame S).encQ t).length ≤ n := le_trans hlen hqn
  have hlen_nIO : ((authGame S).encQ t).length ≤ nIO := le_trans hlen_n (authNIO_ge_n n)
  have hin := inOK_pqCanonHB_of_len hw0 hSide.2.2.2 hlen_nIO
  have hqFit := authQ_valFitsW_of_fits hSide.2.2.1 hw64 t hin.1
  have htD : ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ tD :=
    le_trans (authQ_ndesSlopeTD_le (w := w) t hlen_n) (by dsimp only [tD]; omega)
  have hGen := cpaM5G_redGenOK2HT S b hw64 hw192 hw0
  have hg := hGen.handlePostAt (auCpa_compXB_exactX w hw0 R.handlePost)
  have hCostUnif := Nat.mul_le_mul_left 35 (costAtS_le_cost R.handlePost ρ)
  have hXB := D.xPost hc0 hc1 hsum hk0 hk1 hlen hs
  have htB_ok : 35 * costAtS R.handlePost ρ + exactX (auCpaAns w hw0) E EC R.handlePost ρ ≤ tB := by
    dsimp only [tB]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte] at hXB ⊢
      have hk_on : authQueryKind t = 0 := (authGame_kind_Zero_or_One S t).1.mp h0
      exact auCpaM5_tB_on_arith hCostUnif (canonAuCpaM5_costAtS_on_le S b w hw0 s t hk_on).2 hXB
    · simp only [h0, ↓reduceIte] at hXB ⊢
      have hk_off : authQueryKind t = 1 := ((authGame_kind_Zero_or_One S t).2.mp h0).2
      exact auCpaM5_tB_off_arith hCostUnif (canonAuCpaM5_costAtS_off_le S b w hw0 s t hk_off).2 hXB
  have hΔ : hp_cur + (tD + tB) ≤ hp_next := by
    dsimp only [hp_cur, hp_next, c0', c1', auCpaM5Hp2, auCpaM5Hp1]
    by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte]
      refine hp2_add_c0 ?_
      dsimp only [tD, tB]; simp only [h0, ↓reduceIte]
      refine le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _) ?_
      dsimp only [auCpaM5Delta0, pqCanonDelta, m0, sp]; omega
    · simp only [h0, ↓reduceIte]
      refine hp2_add_c1 ?_
      dsimp only [tD, tB]; simp only [h0, ↓reduceIte]
      refine le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _) ?_
      dsimp only [auCpaM5Delta1, pqCanonDelta, sp]; omega
  have hfuel_ok := auCpaM5_post_stepFuel_ge S b hw64 (hw0 := hw0) n t
  have hCodeEq := cpaM5_post_compilePhase_eq S b hw64 n tD tS hw0
  have hFits := D.fitsPost hc0 hc1 hsum hk0 hk1 hlen hs
  let Pser : (authCodec S).R.denote → Prop := fun r =>
    NoDhSecretsAuth r ∧
      (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000
  have hPG : ∀ v ∈ gsupp (auCpaJ w hw0) (auCpaAns w hw0) (wireEval R.handlePost ρ), Pser v.1 :=
    fun v hv => ⟨canonAuCpaM5_handlePost_noDhSecrets S b hw0 s _ v hv,
      (D.reachPost hc0 hc1 hsum hk0 hk1 hlen hs v hv).2⟩
  have htS_ok : ∀ r, Pser r → 5 + (authRSer w []).time r + 5 ≤ tS := by
    intro r ⟨hno, hrlen⟩
    dsimp only [tS]; split_ifs with h0
    · simp only [h0, ↓reduceIte] at hrlen
      have h23 := authRSer_worstCase_ansCap23_le w (π := []) (by simp) t hno hrlen; omega
    · simp only [h0, ↓reduceIte] at hrlen
      have h24 := authRSer_tS_le w t hno hrlen; omega
  have hOut_dec : ∀ r, Pser r → (authGame S).decR t ((authRSer w []).bits r) =
      (authCodec S).rdec t r := fun r ⟨hno, _⟩ => by
    rw [authRSer_bits w [] t hno, authGame_decR_encode]
  let B_any := max (canonSpace S b (b.q_ro + b.q_roRoot) nIO) (snap.touched.sup id + 1)
  have hsnap_any : ∀ a ∈ snap.touched, a < B_any := fun a ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)
  have hB_any : auCpaM5Hm S b n + tS ≤ B_any := le_trans hB (Nat.le_max_left _ _)
  let mkPost {B : ℕ} {R' : Type} (hB' : auCpaM5Hm S b n + tS ≤ B)
      (hsnap' : ∀ a ∈ snap.touched, a < B) (dec : (authCodec S).R.denote → R') (decR : List Bool → R')
      (hOut : ∀ r, Pser r → decR ((authRSer w []).bits r) = dec r) :=
    natPost_phaseOKG_and_touched_at (I := auCpaJ w hw0) (B := B) hw0 RAMMacros.none sEnc (auCpaAns w hw0) E EC
      (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.handlePost)
      hp_cur hp_next (auCpaM5Hm S b n) 0 tB tD tS
      (stepFuel w (phaseFuel 35 rc.post R.handlePost) (authM5CpaKs S b n) (authGame S) t)
      hB' authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w [])
      R.handlePost hg le_rfl dec decR Pser hPG hW hL hΔ hHm htS_ok hOut
      snap hsnap' hInv ((authGame S).encQ t) hin (authQ_layEnc S t) (authQ_layOK S t) hqFit htD htB_ok hfuel_ok hFits
  refine ⟨by rw [hCodeEq]; exact (mkPost hB_any hsnap_any ((authCodec S).rdec t) ((authGame S).decR t) hOut_dec).1,
    fun hsnap_tch out c_end ho => ?_⟩
  rw [hCodeEq] at ho
  refine ⟨(mkPost hB hsnap_tch ((authCodec S).rdec t) ((authGame S).decR t) hOut_dec).2 ho, ?_⟩
  obtain ⟨out', c', hsome, -, -, v, -, hvg, hrel⟩ :=
    phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auCpaAns w hw0) (fun _ _ => True) _ _
      snap ((authGame S).encQ t) R.handlePost ρ (fun p => ((authRSer w []).bits p.1, p.2)) _
      (mkPost hB_any hsnap_any (fun r => (authRSer w []).bits r) id (fun _ _ => rfl)).1
      (compQFit_true _ _ _) (wireAnsPred (auCpaAns w hw0)) (fun _ _ _ _ hy0 => hy0) (some (out, c_end)) ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
  have hout_eq : out = (authRSer w []).bits v.1 := hrel.1
  rw [hout_eq, authRSer_bits w [] t (canonAuCpaM5_handlePost_noDhSecrets S b hw0 s _ v hvg),
    authGame_decR_encode]

end OpaquePhaseClosers

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaCore
