/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCoreStatic
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegime2Stage
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalAtBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalHooks
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach

/-!
# Unified Audit-M5 PRF Word-RAM Simulation, Domain, & Honest-Response Exports (`AuthM5WPrfShapeBase`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Certifies all 4 Audit-M5 PRF arms (`ckSend`, `mkSend`, `ckRecv`, `mkRecv`) directly via the shared
relational abstract interpreter `PqAuthRegimeArms` (`evalCompR`) and exports the `Reach`, `HonSt`,
`init`/`handle`/`finish` fits/domain/short-query/`exactX`, and honest-run preservation obligations
for `AuthM5WPrfCert`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase

open Classical (propDecidable)
open _root_.MainSecurity (BitCodec Fits ShortAnsAt)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface PB Sig Ty Var bits bundleV drKeyT
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyBundleInput PreKeyMsg QueryBudget Setup authSpec
  primSpec prfMsgKeysSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec msgKeyPrfOracle pqAuthPrimIface pqPrfMkIface
  preKeyMsgV)
open _root_.SignalPqxdh.LegacyCosted (B PSamp pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin ckWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT authRespTy bindV caseOptV
  idealShadowTy letV liftPrimComp queryDeriveMk queryPrim recvQTy sendQTy)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift aiAuthPrim aiPrfMk
  compRename embedCtx embedTy embedVar mapComp mapExpr mapSamp tlAuthPrim tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aNoneAtomicE aRootKdfAtomicE authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy
  authSendQAtomicTy dispatchAuthQ emptyRoBothAvlE roAvlTy roBothAvlTy roListAtomicTy roRootAvlTy
  roRootListAtomicTy roRootShadowStepC roShadowStepC syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
  (ofBudget_bits_K_cap_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5AtomicTy authM5ShadowStTy authM5StateTy finalizeAuthM5ClosedKC liftM5Comp1
  liftM5PrimChal1 m5CorruptB m5GenOpkB m5GenSpkB m5HasWonE m5InitPrin1KeyB m5RegisterB m5RoCacheE
  m5RootRoCacheE m5SetRoCacheE m5SetRootRoCacheE roM5ShadowArmC roRootM5ShadowArmC
  syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA
  prepareAuthM5RecvHC prepareAuthM5SendHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (ckAtomMstE
  ckAtomRebuildShadowE ckSendInitDslK ckSendShadowStTy ckSendStTy mkSendInitDslK mkSendShadowStTy
  mkSendStTy slotOfSidTy syncMkSendShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH (ckSendArm_recvH
  ckSendArm_sendH ckSendKindHandleCH ckSendLegRecvHC ckSendLegSendHC mkSendArm_recvH mkSendArm_sendH
  mkSendKindHandleCH mkSendLegRecvHC mkSendLegSendHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot
  (evalSlotTargetForgedChalKC evalSlotTargetForgedPrimKC isTargetB2RootKeyAtomE m5SlotMetaAtomTy
  m5SlotMetaTy m5SlotResLegTy m5SlotShadowStTy prfCkRecvInitLegC prfMkRecvInitLegC
  slotConsNonB2AtomE slotForgedAtomE slotHaltedAtomE slotRoArmC slotRoRootArmC slotSetHaltedAtomE
  slotSyncMetaC slotTargetKeyAtomE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH
  (m5SlotRecvChalClosedHC m5SlotRecvChalHC m5SlotRecvPrimClosedHC m5SlotRecvPrimHC
  m5SlotSendClosedHC m5SlotSendHC m5SlotShadowStHTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop
  avlHeightCap avlInsertAtPathC avlSearchB192C avlSearchPair32C)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_nat_len_le)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BoolAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.BlobAIQ (mem_gsupp_pure_self)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOps_of_compOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW
  gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs (canonM5CkRecvR canonM5CkSendR
  canonM5MkRecvR canonM5MkSendR m5CkRecvSplitNums m5CkRecvSplitNums_cOff m5CkRecvSplitNums_cOn
  m5CkSendSplitNums m5CkSendSplitNums_cOff m5CkSendSplitNums_cOn m5MkRecvSplitNums
  m5MkRecvSplitNums_cOff m5MkRecvSplitNums_cOn m5MkSendSplitNums m5MkSendSplitNums_cOff
  m5MkSendSplitNums_cOn)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend (ckSendH_pqAuthMFOpB
  mkSendH_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot (ckRecvH_inRange
  ckRecvH_pqAuthMFOpB mkRecvH_inRange mkRecvH_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (gsupp_query_iff)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore (AuCkShortDom M5PrfFlavor
  M5PrfShapePack auCkAns auMkAns ckFlavor compQFit_mono_ans_dom ge6_of_ge64 mkFlavor pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCoreStatic (capsOk_ckSendRecv
  capsOk_ckSendSend capsOk_finTrue capsOk_mkSendRecv capsOk_mkSendSend capsOk_o1_hm_hr
  capsOk_slotSend ckSend_inRange_all ckShadowStW ck_inRange_all_of
  compLitsLeBI_embedPrim compLoopCaps_embedPrim env1 eval_ckSendInit_dom eval_ckSendInit_hon
  eval_ckSendRecv_dom eval_ckSendRecv_hon eval_ckSendRecv_honSt eval_ckSendRecv_short32
  eval_ckSendRecv_shortKem eval_ckSendSend_dom eval_ckSendSend_hon eval_ckSendSend_short
  eval_finTrue_dom eval_finTrue_short eval_mkSendInit_dom eval_mkSendInit_hon eval_mkSendRecv_dom
  eval_mkSendRecv_hon eval_mkSendRecv_honSt eval_mkSendRecv_short32 eval_mkSendRecv_shortKem
  eval_mkSendSend_dom eval_mkSendSend_hon eval_mkSendSend_short eval_slotSend_dom
  eval_slotSend_hon eval_slotSend_short lits_ckSendInit lits_ckSendRecv lits_ckSendSend
  lits_finTrue lits_mkSendInit lits_mkSendRecv lits_mkSendSend lits_slotSend mkSend_inRange_all
  mkStShpH mkStShpW mk_inRange_all_of o4 prfIdealShpH prfIdealShpW prfM5ShadowStShpH
  prfM5ShadowStShpW prfM5StShpH prfM5StShpW prfRespOnOutW prfRespSendOutH rawMkLift1
  rawMkPrimLift1 recvShLen32 sendShadowShp sendShadowStHTy sendShadowStTy sendStShp sendStTy
  slotMetaShpH slotMetaShpW slotShadowStH slotShadowStW slotStHH slotStHW tsCkRecv tsFin tsMkRecv
  tsSend tsSlotRecv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (AuMkShortDom AuShortPTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen (envReindex wireEval_compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPTagQuery canonAuthPrimC
  canonPrfMkC canonPrfMkQuery mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (CompSim gsupp_coins_eq
  gsupp_foldML_mono gsupp_iterM_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthMkDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegime2Stage (authDomShort_canon auth_q_fit
  compOkAt_syncRoBoth compQFit_syncRoBoth gsupp_dispatchAuthQ sat_rshp_le sat_rshp_step
  sat_rshp_step_sameM valFitsW_of_sat_rshp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (CompOkAt SyncInTy authPTagInRangeB
  avlHeightCap_le_two_bits_add_two b32 bC bW c1 cK checkHon1 checkHon2 checkShort checkWp1
  checkWp2 compLitsLeBI compNatLitsOk_of_leBI compOkAt_bind compOkAt_canonAuthPrimC_dom
  compOkAt_canonPrfMkC_dom compOkAt_clampPhase1_pbPair32 compOkAt_compRename_eq
  compOkAt_dispatchAuthQ compOkAt_liftM5Comp1_raw compOkAt_mono compOkAt_of_checkFin
  compOkAt_of_checkHon1 compOkAt_of_checkHon2 compOkAt_of_checkShort compOkAt_of_checkWp1
  compOkAt_of_checkWp2 compOkAt_reSampMk_transport compOkAt_reSamp_transport compOkAt_ret
  compOkAt_shadowArmC compOkAt_shadowBindC compOkAt_shadowFstC compOkAt_shadowInitC
  compQFit_canonPrfMkC_reSamp_short compQFit_compRename_eq compQFit_dispatchAuthQ
  compQFit_of_noQueriesB compQPred drKeyShpW embedPrim gsupp_canonAuthPrimC_reSamp_honest
  gsupp_canonPrfMkC_reSamp_honest mapComp_tlPrfMk_liftPrimComp n0N nNext o1 prfMkTagInRangeB
  pullEnv_of_get r1 rawPrimLift1 recvShH recvShShortH recvShW renHead renHead2 respOffOutW
  respOffOutW_noDh_and_len roBothAvlShpW sendShH sendShW sidShp syncBodyC tsSync)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk RIfHooks
  RIfHooksSound compLoopCaps evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (BaseShp FuelTag LinB NatB REnv
  RShp WorkP pbDom pqBaseAbs pqLevPred sat_pbDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (CapsOk RegimeCtx TagsSmall
  regimeCtx_of_unboundedAuthSide_step)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (AuthAtomicSmpOk AuthPTagDomSmall
  HonestMkAnsR HonestPrimAnsR PrfMkDomSmall authAtomicSmpEval authQueryOffShpC
  authQueryOffShpC_sat authQueryOnShp_sat authQueryRecvShortKemShpH_sat authQueryRecvShpH_sat authQuerySendShpH_sat
  auth_recvQ_ct_le auth_sendQ_len_le bMaxM encode_rdec_le_of_respFitR
  encode_rdec_le_of_respRecvOutH pqBaseSampFn_support_eq pqMkBitsQ pqMkCanonExtra
  pqMkHonestSiteD pqMkHooksDom pqMkHooksDom_sound_plus pqMkHooksHonest pqMkHooksHonest_sound
  pqMkHooksShort pqMkHooksShort_sound pqMkRawAns pqMkRawSiteDPlus pqMkShortRawAns
  pqPrimBitsQ pqPrimHonestSiteD pqPrimHooksDom pqPrimHooksDom_sound_plus
  pqPrimHooksHonest pqPrimHooksHonest_sound pqPrimRawAns pqPrimRawSiteDPlus pqPrimShortRawAns
  pqPrimShortReSampAns respBaseOutH respBaseOutH_to_respFitR respRecvOutH respRecvShortKemOutH
  respRecvShortKemOutH_to_respFitR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampPhase1
  redOpsB_pqAuthMFOpB_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auMkWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonPrfMkC_pqAuthMFOpB
  redOpsB_canonAuthPrimR_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalAtBase (checkHon2_at_of_fast
  checkWp1_at_of_fast checkWp2_at_of_fast compLitsLeBAtFast compLitsLeBI_eq_fast compLoopCapsAtAcc
  compLoopCaps_eq_acc evalAtCompFast)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalBase (REnvP checkHon1L checkHon2A
  checkShortL checkWp1A checkWp1L checkWp2A fAtEnvOfREnv lOfR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalHooks (checkHon1_mapMk_hon
  checkHon1_mapPrim_hon checkHon2_mapMkPrim_hon checkShort_mapMkPrim_short
  checkShort_mapMk_short checkWp1_mapMk_dom checkWp1_mapPrim_dom checkWp2_mapMkPrim_dom
  fAuthPrimQryDom fMkPrimQryShort fMkQryDom fPrimQryHon mkI0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqFastEvalLegBase (chalToPrimHooks
  compLitsLeBI_mapMk compLitsLeBI_mapPrim compLitsLeBPq compLitsLeBPqFast compLitsLeBPq_eq_fast
  compLitsLeBPq_liftPrim compLoopCapsPq compLoopCapsPqAcc compLoopCapsPq_eq_acc
  compLoopCapsPq_liftPrim compLoopCaps_mapMk compLoopCaps_mapPrim compQPred_eq_fast
  evalCompRPq evalCompRPq_liftPrim evalCompR_embedPrim evalCompR_mapMk evalCompR_mapMkPrim
  evalCompR_mapPrim evalExprRPq evalLegCompFast evalQryMk evalSampAtomic legSmpEval psampLitsLeB
  psampLitsLeBFast psampLitsLeB_eq_fast)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPrfMkCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (compQFit_reSampC_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO
  pqChalAnsBudget pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)

attribute [local instance] propDecidable

/-! ## §1. Shared PRF Budgets, Shapes, Encoding Bounds, & Query Satisfaction -/

section SharedBase

private def prfN0 (b : QueryBudget) (k : ℕ) : ℕ :=
  max (2 ^ 32) (b.q_total + 2 ^ 20) + 1560 * (k + b.q_total / 500 + 1)

private theorem prfN0_ge32 (b : QueryBudget) (k : ℕ) : 2 ^ 32 ≤ prfN0 b k := by
  unfold prfN0
  omega

private theorem prfN0_ge_three_q (b : QueryBudget) : 3 * b.q_total ≤ prfN0 b 0 := by
  unfold prfN0
  omega

private theorem prfN0_step (b : QueryBudget) (k : ℕ) : prfN0 b k + 1560 ≤ prfN0 b (k + 1) := by
  unfold prfN0
  omega

private theorem prf_n_div18_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : n / 18 ≤ 116508 ∧ n / 18 ≤ 2 ^ 17 := by
  have hn : n ≤ 2 ^ 20 := hs.2.2.1
  omega

private theorem prf_ctx {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {M k : ℕ} (hM : M ≤ 2 ^ 17) (hk : k ≤ b.q_total + 1) :
    RegimeCtx w M (prfN0 b k) (AuthKindFuels.ofBudget S b) :=
  regimeCtx_of_unboundedAuthSide_step hs (hM.trans (by decide)) (by omega)

private theorem rshp_toAbsVal_mono_M {M₁ M₂ idx N0 : ℕ} (hM : M₁ ≤ M₂) :
    ∀ (t : Ty pqAtomicSig) (s : RShp t),
      AbsVal.Le pqBaseAbs t (RShp.toAbsVal M₁ idx N0 t s) (RShp.toAbsVal M₂ idx N0 t s)
  | .base b₀, a => by
      cases b₀ with
      | pbytes _ | bytes _ =>
          have h1 : a.eval M₁ ≤ a.eval M₂ := by
            simp only [LinB.eval]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left a.aM hM) a.c
          exact ⟨h1, h1, show 9 * a.eval M₁ + 1 ≤ 9 * a.eval M₂ + 1 by omega⟩
      | _ => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | .unit, _ => trivial
  | .bool, _ => BoolAbs.le_refl _
  | .nat, _ => ⟨le_rfl, id⟩
  | .opt t, (_, a) => ⟨OptTag.le_refl _, rshp_toAbsVal_mono_M hM t a⟩
  | .prod t u, (a, b) => ⟨rshp_toAbsVal_mono_M hM t a, rshp_toAbsVal_mono_M hM u b⟩
  | .sum t u, (_, a, b) =>
      ⟨SumTag.le_refl _, rshp_toAbsVal_mono_M hM t a, rshp_toAbsVal_mono_M hM u b⟩
  | .list t, (_, a) => ⟨le_rfl, rshp_toAbsVal_mono_M hM t a⟩
  | .tbl t, a => rshp_toAbsVal_mono_M hM t a

private theorem sat_rshp_mono_M {w M₁ M₂ N0 : ℕ} {t : Ty pqAtomicSig} {s : RShp t}
    (h : M₁ ≤ M₂) {v : t.denote}
    (hv : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M₁ 0 N0 t s) v) :
    AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M₂ 0 N0 t s) v :=
  AbsVal.sat_mono pqBaseAbs w t _ _ v (rshp_toAbsVal_mono_M h t s) hv

private def rshpNatLeB : (t : Ty pqAtomicSig) → RShp t → RShp t → Bool
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => true
  | .nat, a, b => NatB.le a b
  | .opt t, (_, a), (_, b) => rshpNatLeB t a b
  | .prod t u, (a1, a2), (b1, b2) => rshpNatLeB t a1 b1 && rshpNatLeB u a2 b2
  | .sum t u, (_, a1, a2), (_, b1, b2) => rshpNatLeB t a1 b1 && rshpNatLeB u a2 b2
  | .list t, (l1, a), (l2, b) => NatB.le l1 l2 && rshpNatLeB t a b
  | .tbl t, a, b => rshpNatLeB t a b

private theorem sat_replace_N0_of_natLeB {w M1 M2 idx N1 N2 : ℕ} :
    ∀ (t : Ty pqAtomicSig) (sW sH : RShp t), rshpNatLeB t sW sH = true →
      ∀ (v : t.denote),
        AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M1 idx N2 t sW) v →
        AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M2 idx N1 t sH) v →
        AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M2 idx N2 t sH) v
  | .base _, _, _, _, _, _, hH | .unit, _, _, _, _, _, hH | .bool, _, _, _, _, _, hH => hH
  | .nat, _, _, h, _, hW, _ => Nat.le_trans hW (NatB.le_eval h)
  | .opt t, (tgW, aW), (tgH, aH), h, v, hW, hH => by
      cases v with
      | none =>
          cases tgH
          all_goals exact hH
      | some x =>
          cases tgW
          all_goals cases tgH
          all_goals
            first
            | exact False.elim hW
            | exact False.elim hH
            | exact sat_replace_N0_of_natLeB t aW aH h x hW hH
  | .prod t u, (a1, a2), (b1, b2), h, v, hW, hH => by
      simp only [rshpNatLeB, Bool.and_eq_true] at h
      exact ⟨sat_replace_N0_of_natLeB t a1 b1 h.1 v.1 hW.1 hH.1,
        sat_replace_N0_of_natLeB u a2 b2 h.2 v.2 hW.2 hH.2⟩
  | .sum t u, (tgW, a1, a2), (tgH, b1, b2), h, v, hW, hH => by
      simp only [rshpNatLeB, Bool.and_eq_true] at h
      cases v with
      | inl x =>
          cases tgW
          all_goals cases tgH
          all_goals
            first
            | exact False.elim hW
            | exact False.elim hH
            | exact sat_replace_N0_of_natLeB t a1 b1 h.1 x hW hH
      | inr y =>
          cases tgW
          all_goals cases tgH
          all_goals
            first
            | exact False.elim hW
            | exact False.elim hH
            | exact sat_replace_N0_of_natLeB u a2 b2 h.2 y hW hH
  | .list t, (l1, a), (l2, b), h, v, hW, hH => by
      simp only [rshpNatLeB, Bool.and_eq_true] at h
      exact ⟨Nat.le_trans hW.1 (NatB.le_eval h.1),
        fun x hx => sat_replace_N0_of_natLeB t a b h.2 x (hW.2 x hx) (hH.2 x hx)⟩
  | .tbl t, a, b, h, v, hW, hH =>
      fun i hi => sat_replace_N0_of_natLeB t a b h (v i) (hW i hi) (hH i hi)

private theorem encode_nat_le12 {k : ℕ} (hk : k < 31) : (BitCodec.encode k).length ≤ 12 := by
  have := encode_nat_len_le k
  have := Nat.log_lt_of_lt_pow (by positivity) (by omega : k + 1 < 2 ^ 5)
  omega

private theorem bEnc_le {bs : Bytes} {L : ℕ} (h : bs.length ≤ L) :
    (BitCodec.encode bs).length ≤ 9 * L + 2 := by
  rw [encode_bytes_len]
  omega

private theorem pbLen_const {w M idx N0 : ℕ} {k : ℕ+} {c : ℕ} {bs : Bytes}
    (h : AbsVal.Sat pqBaseAbs w (PB k) (RShp.toAbsVal M idx N0 (PB k) (bC c)) bs) :
    bs.length ≤ c := by
  simpa [bC, LinB.const, LinB.eval, RShp.toAbsVal, BaseShp.toAbsVal, pbDom, pqLevPred] using h.1

private theorem bEnc_pb {w M idx N0 : ℕ} {k : ℕ+} {c : ℕ} {bs : Bytes}
    (h : AbsVal.Sat pqBaseAbs w (PB k) (RShp.toAbsVal M idx N0 (PB k) (bC c)) bs) :
    (BitCodec.encode bs).length ≤ 9 * c + 2 :=
  bEnc_le (pbLen_const h)

private theorem enc_pkm_le {ik ek kct eph pqm act : Bytes} {k1 k2 k3 k4 k5 k6 : ℕ}
    (spkId : UInt32) (opk? : Option UInt32) (pqId : UInt32)
    (h1 : ik.length ≤ k1) (h2 : ek.length ≤ k2) (h3 : kct.length ≤ k3)
    (h4 : eph.length ≤ k4) (h5 : pqm.length ≤ k5) (h6 : act.length ≤ k6) :
    (BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ :
      PreKeyMsg)).length ≤
      9 * (k1 + k2 + k3 + k4 + k5 + k6) + 200 := by
  have hu32 : ∀ u : UInt32, (BitCodec.encode u).length = 32 := fun _ => List.length_ofFn
  have hopk : (BitCodec.encode opk?).length ≤ 33 := by
    cases opk? with
    | none => decide
    | some u =>
      change 1 + (BitCodec.encode u).length ≤ 33
      rw [hu32]
  have hL : (BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ :
      PreKeyMsg)).length =
      (BitCodec.encode ik).length + (BitCodec.encode ek).length + (BitCodec.encode spkId).length +
      (BitCodec.encode opk?).length + (BitCodec.encode pqId).length + (BitCodec.encode kct).length +
      (BitCodec.encode eph).length + (BitCodec.encode pqm).length + (BitCodec.encode act).length := by
    change ((BitCodec.encode ik ++ BitCodec.encode ek ++ BitCodec.encode spkId ++
      BitCodec.encode opk? ++ BitCodec.encode pqId ++ BitCodec.encode kct) ++
      BitCodec.encode eph ++ BitCodec.encode pqm ++ BitCodec.encode act).length = _
    simp only [List.length_append]
  have e1 := bEnc_le h1
  have e2 := bEnc_le h2
  have e3 := bEnc_le h3
  have e4 := bEnc_le h4
  have e5 := bEnc_le h5
  have e6 := bEnc_le h6
  rw [hL, hu32, hu32]
  omega

private theorem prfRespOnOutW_noDh_and_len {S : Setup} {w M idx N0 : ℕ} (t : AuthQuery S)
    {v : (authCodec S).R.denote}
    (hv : AbsVal.Sat pqBaseAbs w (authCodec S).R
      (RShp.toAbsVal M idx N0 (authCodec S).R prfRespOnOutW) v) :
    NoDhSecretsAuth v ∧ (BitCodec.encode ((authCodec S).rdec t v)).length ≤ 20000000 := by
  have hb := @pbLen_const w M idx N0
  have he := @bEnc_pb w M idx N0
  have ht : ∀ k, k < 31 → (BitCodec.encode k).length ≤ 12 := fun _ hk => encode_nat_le12 hk
  have hu32 : ∀ u : UInt32, (BitCodec.encode u).length = 32 := fun _ => List.length_ofFn
  have hPair : ∀ k (_ : k < 31) (a b : Bytes) {c1 c2 : ℕ},
      (BitCodec.encode a).length ≤ 9 * c1 + 2 → (BitCodec.encode b).length ≤ 9 * c2 + 2 →
      c1 ≤ 14563 → c2 ≤ 14563 →
      (BitCodec.encode k ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ 20000000 := by
    intro k hk _ _ _ _ ha hb' _ _
    have := ht k hk
    simp only [List.length_append]
    omega
  have hDr : ∀ (d1 d2 d3 : Bytes),
      AbsVal.Sat pqBaseAbs w (PB 32) (RShp.toAbsVal M idx N0 _ b32) d1 →
      AbsVal.Sat pqBaseAbs w (PB 32) (RShp.toAbsVal M idx N0 _ b32) d2 →
      AbsVal.Sat pqBaseAbs w (PB 32) (RShp.toAbsVal M idx N0 _ b32) d3 →
      (BitCodec.encode d1 ++ BitCodec.encode d2 ++ BitCodec.encode d3).length ≤ 900 := by
    intro d1 d2 d3 h1 h2 h3
    have := he h1
    have := he h2
    have := he h3
    simp only [List.length_append]
    omega
  have hTag : ∀ k (_ : k < 31) (bs : List Bool), bs.length ≤ 19999980 →
      (BitCodec.encode k ++ bs).length ≤ 20000000 := by
    intro k hk bs hbs
    have := ht k hk
    simp only [List.length_append]
    omega
  have hDrRkCk : ∀ k (_ : k < 31) (d1 d2 d3 rk ck : Bytes) (rest : List Bool),
      AbsVal.Sat pqBaseAbs w (PB 32) (RShp.toAbsVal M idx N0 _ b32) d1 →
      AbsVal.Sat pqBaseAbs w (PB 32) (RShp.toAbsVal M idx N0 _ b32) d2 →
      AbsVal.Sat pqBaseAbs w (PB 32) (RShp.toAbsVal M idx N0 _ b32) d3 →
      AbsVal.Sat pqBaseAbs w (PB 32) (RShp.toAbsVal M idx N0 _ b32) rk →
      AbsVal.Sat pqBaseAbs w (PB 32) (RShp.toAbsVal M idx N0 _ bW) ck →
      rest.length ≤ 19800000 →
      (BitCodec.encode k ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++ BitCodec.encode d3) ++
        BitCodec.encode rk ++ BitCodec.encode ck ++ rest).length ≤ 20000000 := by
    intro k hk d1 d2 d3 rk ck rest h1 h2 h3 hrk hck hrest
    have := hDr d1 d2 d3 h1 h2 h3
    have := he hrk
    have := he hck
    have := ht k hk
    simp only [List.length_append] at *
    omega
  rcases v with ⟨⟩ | ⟨a, b⟩ | a | ⟨a, b⟩ | ⟨ik, spkId, spk, spkSig, opk?, pqId, pq, pqSig⟩ |
    ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ |
    ⟨⟨d1, d2, d3⟩, rk, ck, ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩⟩ |
    ⟨⟩ | ⟨⟨d1, d2, d3⟩, rk, ck, pt⟩ | ⟨d1, d2, d3⟩ | ⟨a, b⟩ | v
  · exact ⟨trivial, (ht 0 (by decide)).trans (by decide)⟩
  · exact ⟨trivial, hPair 1 (by decide) a b (he hv.1) (he hv.2) le_rfl le_rfl⟩
  · exact ⟨trivial, hTag 2 (by decide) (BitCodec.encode a) ((he hv).trans (by decide))⟩
  · exact ⟨trivial, hPair 3 (by decide) a b (he hv.1) (he hv.2) le_rfl le_rfl⟩
  · obtain ⟨h1, -, h2, h3, h4, -, h5, h6⟩ := hv
    have hopk : (BitCodec.encode opk?).length ≤ 9 * 14563 + 45 := by
      cases opk? with
      | none => simp [BitCodec.encode]
      | some p =>
          have := he h4.2
          change (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length ≤ _
          dsimp only at *
          simp only [List.length_cons, List.length_append, hu32]
          omega
    have := he h1
    have := he h2
    have := he h3
    have := he h5
    have := he h6
    exact ⟨trivial, hTag 4 (by decide)
      (BitCodec.encode ik ++ BitCodec.encode spkId ++ BitCodec.encode spk ++ BitCodec.encode spkSig ++
        BitCodec.encode opk? ++ BitCodec.encode pqId ++ BitCodec.encode pq ++ BitCodec.encode pqSig)
      (by
        dsimp only at *
        simp only [List.length_append, hu32]
        omega)⟩
  · obtain ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩ := hv
    have hm := enc_pkm_le spkId opk? pqId (hb s1) (hb s2) (hb s3) (hb s4) (hb s5) (hb s6)
    exact ⟨trivial, hTag 5 (by decide)
      (BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ : PreKeyMsg)) (by
        dsimp only at hm
        omega)⟩
  · obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩⟩ := hv
    have hm := enc_pkm_le spkId opk? pqId (hb s1) (hb s2) (hb s3) (hb s4) (hb s5) (hb s6)
    exact ⟨trivial, hDrRkCk 6 (by decide) d1 d2 d3 rk ck
      (BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ : PreKeyMsg))
      hd1 hd2 hd3 hrk hck (by
        dsimp only at hm
        omega)⟩
  · exact ⟨trivial, (ht 7 (by decide)).trans (by decide)⟩
  · obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, hpt⟩ := hv
    exact ⟨trivial, hDrRkCk 8 (by decide) d1 d2 d3 rk ck _ hd1 hd2 hd3 hrk hck
      ((he hpt).trans (by decide))⟩
  · exact ⟨trivial, hTag 9 (by decide) _ ((hDr d1 d2 d3 hv.1 hv.2.1 hv.2.2).trans (by decide))⟩
  · exact ⟨trivial, hPair 10 (by decide) a b (he hv.1) (he hv.2) (by decide) (by decide)⟩
  · cases hv

private theorem encode_rdec_le_of_prfRespSendOutH {S : Setup} {w idx N0 n : ℕ}
    (hn : authWireMin ≤ n) (t : AuthQuery S) {rv : (authCodec S).R.denote}
    (hr : AbsVal.Sat pqBaseAbs w (authCodec S).R
      (RShp.toAbsVal (n / 18) idx N0 (authCodec S).R (prfRespSendOutH S)) rv) :
    (BitCodec.encode ((authCodec S).rdec t rv)).length ≤ n := by
  have hMin : 400000 ≤ n := le_trans (by decide : 400000 ≤ authWireMin) hn
  have hb := @pbLen_const w (n / 18) idx N0
  have he := @bEnc_pb w (n / 18) idx N0
  match rv with
  | .inl () =>
      have := encode_nat_le12 (k := 0) (by decide)
      change (BitCodec.encode (0 : ℕ)).length ≤ n
      omega
  | .inr (.inr (.inr (.inr (.inr (.inl ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩))))) =>
      obtain ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩ := hr
      have h6 : act.length ≤ 32 + 1 * (n / 18) := s6.1
      have hm := enc_pkm_le spkId opk? pqId (hb s1) (hb s2) (hb s3) (hb s4) (hb s5) h6
      have := encode_nat_le12 (k := 5) (by decide)
      change (BitCodec.encode (5 : ℕ) ++
        BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ : PreKeyMsg)).length ≤ n
      simp only [List.length_append]
      dsimp only at hm
      omega
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟨d1, d2, d3⟩, rk, ck,
        ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩⟩)))))) =>
      obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩⟩ := hr
      have h6 : act.length ≤ 32 + 1 * (n / 18) := s6.1
      have hm := enc_pkm_le spkId opk? pqId (hb s1) (hb s2) (hb s3) (hb s4) (hb s5) h6
      have h1 := he hd1
      have h2 := he hd2
      have h3 := he hd3
      have h4 := he hrk
      have h5 := he hck
      have := encode_nat_le12 (k := 6) (by decide)
      change (BitCodec.encode (6 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++ BitCodec.encode d3) ++
        BitCodec.encode rk ++ BitCodec.encode ck ++
        BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ : PreKeyMsg)).length ≤ n
      simp only [List.length_append]
      dsimp only at hm h1 h2 h3 h4 h5
      omega
  | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inl _)))
  | .inr (.inr (.inr (.inr (.inl _)))) | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))))))) => cases hr

private theorem aNone_rdec_le12 {S : Setup} (t : AuthQuery S) :
    (BitCodec.encode ((authCodec S).rdec t (.inl ()))).length ≤ 12 :=
  encode_nat_le12 (k := 0) (by decide)

private theorem aNone_rdec_le {S : Setup} {n : ℕ} (hMin : authWireMin ≤ n) (t : AuthQuery S) :
    (BitCodec.encode ((authCodec S).rdec t (.inl ()))).length ≤ n := by
  have := aNone_rdec_le12 t
  have h400 : 400000 ≤ n := le_trans (by decide : 400000 ≤ authWireMin) hMin
  omega

private theorem work0_le {c0 cap k1 k2 k3 : ℕ} (h : c0 ≤ cap) :
    c0 + 0 * k1 + 0 * k2 + 0 * k3 ≤ cap := by
  simp only [Nat.zero_mul, Nat.add_zero]
  exact h

private theorem sat_n0N_nNext {w N0 x : ℕ}
    (h : AbsVal.Sat pqBaseAbs w .nat (RShp.toAbsVal 0 0 N0 .nat n0N) x) :
    AbsVal.Sat pqBaseAbs w .nat (RShp.toAbsVal 0 0 N0 .nat nNext) x :=
  sat_rshp_le (M := 0) (by krfl : RShp.le .nat n0N nNext = true) h
private theorem le_roBoth_nNext : RShp.le roBothAvlTy (roBothAvlShpW n0N) (roBothAvlShpW nNext) = true := by krfl
private theorem le_idealW_nNext : RShp.le shA (prfIdealShpW n0N) (prfIdealShpW nNext) = true := by krfl
private theorem le_idealH_nNext : RShp.le shA (prfIdealShpH n0N) (prfIdealShpH nNext) = true := by krfl
private theorem le_m5H_nNext : RShp.le authM5AtomicTy (prfM5StShpH n0N) (prfM5StShpH nNext) = true := by krfl
private theorem le_slotMetaW_nNext : RShp.le m5SlotMetaAtomTy (slotMetaShpW n0N) (slotMetaShpW nNext) = true := by krfl
private theorem le_slotMetaH_nNext : RShp.le m5SlotMetaAtomTy (slotMetaShpH n0N) (slotMetaShpH nNext) = true := by krfl

private theorem prf_on_work_le (S : Setup) (b : QueryBudget) (n cOnNum : ℕ)
    (hcOn :
      let F := AuthKindFuels.ofBudget S b
      180000 + 825 * F.K_ro + 8500 * bits F.K_cap ≤ cOnNum)
    {c0 cOn cRo cCap : ℕ} (h0 : c0 ≤ 4500000000) (hOn : cOn ≤ 900000000)
    (hRo : cRo ≤ 250000) (hCap : cCap ≤ 25000000) :
    let F := AuthKindFuels.ofBudget S b
    let m0 := authKindCounts b 0
    c0 + cOn * F.K_on + cRo * F.K_ro + cCap * (2 * bits F.K_cap + 2) ≤
      min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
        (8800 * cOnNum + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1)) := by
  dsimp only at hcOn ⊢
  set F := AuthKindFuels.ofBudget S b
  have hKon : F.K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
  have hKon_q : F.K_on ≤ b.q_total := hKon ▸ Nat.min_le_right _ _
  have hKro_q : F.K_ro ≤ b.q_total := by
    dsimp [F, AuthKindFuels.ofBudget]
    exact Nat.min_le_left _ _
  have hB : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have h1 : cOn * F.K_on ≤ 900000000 * F.K_on := Nat.mul_le_mul_right _ hOn
  have h2 : cRo * F.K_ro ≤ 250000 * F.K_ro := Nat.mul_le_mul_right _ hRo
  have h3 : cCap * (2 * bits F.K_cap + 2) ≤ 25000000 * (2 * bits F.K_cap + 2) :=
    Nat.mul_le_mul_right _ hCap
  rw [hKon] at h1 hKon_q ⊢
  exact le_min (by omega) (by omega)

private theorem prf_off_work_le (S : Setup) (b : QueryBudget) (n cOffNum : ℕ)
    (hcOff :
      let F := AuthKindFuels.ofBudget S b
      4420 * bits F.K_cap + 1750 ≤ cOffNum)
    {c0 cCap : ℕ} (h0 : c0 ≤ 1000000) (hCap : cCap ≤ 16000000) :
    let F := AuthKindFuels.ofBudget S b
    c0 + cCap * (2 * bits F.K_cap + 2) ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (10800 * cOffNum + 30 * (n + 1) + 400000000) := by
  dsimp only at hcOff ⊢
  set F := AuthKindFuels.ofBudget S b
  have hB : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have h3 : cCap * (2 * bits F.K_cap + 2) ≤ 16000000 * (2 * bits F.K_cap + 2) :=
    Nat.mul_le_mul_right _ hCap
  exact le_min (by omega) (by omega)

private theorem prf_fin_work_le (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let m0 := authKindCounts b 0
    1000 + 72000000 * F.K_on + 1000000 * (F.K_on * F.K_on) ≤
      1000000000 + 500000000 * (m0 * (m0 + 1)) := by
  dsimp only
  have hKon : (AuthKindFuels.ofBudget S b).K_on = authKindCounts b 0 :=
    AuthKindFuels.K_on_eq_M_on S b
  rw [hKon]
  have hsq : authKindCounts b 0 * (authKindCounts b 0 + 1) =
      authKindCounts b 0 * authKindCounts b 0 + authKindCounts b 0 := by ring
  rw [hsq]
  omega

private theorem auth_recvQ_sat_hon {S : Setup} {b : QueryBudget} {w n N0 : ℕ}
    (hs : UnboundedAuthSide S b w n) (hN32 : 2 ^ 32 ≤ N0)
    {k' : Fin S.N_id} {j : Fin S.N_recv} {msg : PreKeyMsg}
    {t : AuthQuery S} (ht : ((authGame S).encQ t).length ≤ n)
    {xv : authRecvQAtomicTy.denote}
    (hCase : (∃ o, t = .recvOPK k' j o msg ∧ xv = (k'.val, (j.val, (o.val, preKeyMsgV msg)))) ∨
      (∃ l, t = .recvNoOPK k' j l msg ∧ xv = (k'.val, (j.val, (l.val, preKeyMsgV msg))))) :
    AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal (n / 18) 0 N0 _ recvShW) xv ∧
    msg.aeadCt.length ≤ n / 9 ∧
    (∀ M', msg.aeadCt.length ≤ M' → 165 ≤ msg.hdr.kemCt.length →
      AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal M' 0 N0 _ recvShH) xv) ∧
    (msg.hdr.kemCt.length < 165 →
      AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal (n / 18) 0 N0 _ recvShShortH) xv) ∧
    (165 ≤ msg.hdr.kemCt.length → ∀ (M' : ℕ) (rv : (authCodec S).R.denote),
      M' = max (n / 18) msg.aeadCt.length →
      AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal M' 0 N0 _ (respRecvOutH S)) rv →
      (BitCodec.encode ((authCodec S).rdec t rv)).length ≤ n) := by
  have hNoM : RShp.noM authRecvQAtomicTy recvShW = true := by krfl
  rcases hCase with ⟨o, rfl, rfl⟩ | ⟨l, rfl, rfl⟩
  all_goals
    refine ⟨by
        rw [RShp.toAbsVal_noM (M1 := n / 18) (M2 := 0) _ recvShW hNoM]
        exact authQueryOnShp_sat (w := w) (nQ := 2 ^ 20) (idx := 0) hs.2.2.2.1 hN32 _ rfl (ht.trans hs.2.2.1),
      ?_,
      fun M' hM' _ => authQueryRecvShpH_sat (w := w) (nQ := 2 ^ 20) (M := M') (idx := 0) (N0 := N0)
        hs.2.2.2.1 hN32 le_rfl _ ?_ (ht.trans hs.2.2.1),
      fun hlt => authQueryRecvShortKemShpH_sat (w := w) (nQ := 2 ^ 20) (M := n / 18) (idx := 0)
        (N0 := N0) hs.2.2.2.1 hN32 le_rfl _ ?_ (ht.trans hs.2.2.1),
      fun hkem M' rv hMeq hr =>
        encode_rdec_le_of_respRecvOutH (k' := k') (j := j) hs.2.1 ht hkem ?_ (hMeq ▸ hr)⟩
  · exact (auth_recvQ_ct_le ht).1 k' j o msg rfl
  · exact Or.inl ⟨k', j, o, msg, rfl, hM'⟩
  · exact Or.inl ⟨k', j, o, msg, rfl, by omega⟩
  · exact Or.inl ⟨o, rfl⟩
  · exact (auth_recvQ_ct_le ht).2 k' j l msg rfl
  · exact Or.inr ⟨k', j, l, msg, rfl, hM'⟩
  · exact Or.inr ⟨k', j, l, msg, rfl, by omega⟩
  · exact Or.inr ⟨l, rfl⟩

private theorem auth_sendQ_sat_hon {S : Setup} {b : QueryBudget} {w n N0 : ℕ}
    (hs : UnboundedAuthSide S b w n) (hN32 : 2 ^ 32 ≤ N0)
    {u' : Fin S.N_id} {bu : PreKeyBundleInput} {m0 m1 : Bytes}
    {t : AuthQuery S} (ht : ((authGame S).encQ t).length ≤ n)
    {xv : authSendQAtomicTy.denote}
    (hCase : (∃ i : Fin S.N_send_opk,
        t = .sendOPK u' i bu m0 m1 ∧ xv = (u'.val, (i.val, (bundleV bu, (m0, m1))))) ∨
      (∃ i : Fin S.N_send_no_opk,
        t = .sendNoOPK u' i bu m0 m1 ∧ xv = (u'.val, (i.val, (bundleV bu, (m0, m1))))))
    (hm : m0.length = m1.length) :
    AbsVal.Sat pqBaseAbs w authSendQAtomicTy (RShp.toAbsVal (n / 18) 0 N0 _ sendShH) xv := by
  rcases hCase with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  all_goals
    refine authQuerySendShpH_sat (w := w) (nQ := 2 ^ 20) (M := n / 18) (idx := 0) (N0 := N0)
      hs.2.2.2.1 hN32 le_rfl _ ?_ (ht.trans hs.2.2.1)
  · have hL := (auth_sendQ_len_le ht).1 u' i bu m0 m1 rfl hm
    exact Or.inl ⟨u', i, bu, m0, m1, rfl, hL, hm ▸ hL⟩
  · have hL := (auth_sendQ_len_le ht).2 u' i bu m0 m1 rfl hm
    exact Or.inr ⟨u', i, bu, m0, m1, rfl, hL, hm ▸ hL⟩

private theorem recvShLen32_sat {w N0 : ℕ} {xv : authRecvQAtomicTy.denote}
    (hxv : AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal 0 0 N0 _ recvShW) xv)
    (h1 : xv.2.2.2.1.1.length = 32) (h2 : xv.2.2.2.1.2.1.length = 32)
    (h3 : xv.2.2.2.2.1.length = 32) :
    AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal 0 0 N0 _ recvShLen32) xv :=
  ⟨hxv.1, hxv.2.1, hxv.2.2.1,
   ⟨sat_pbDom h1.le, sat_pbDom h2.le,
    hxv.2.2.2.1.2.2.1, hxv.2.2.2.1.2.2.2.1, hxv.2.2.2.1.2.2.2.2.1, hxv.2.2.2.1.2.2.2.2.2⟩,
   sat_pbDom h3.le, hxv.2.2.2.2.2.1, hxv.2.2.2.2.2.2⟩

private theorem fin_sat_n0N {N0 k : ℕ} (hk : k ≤ 2 ^ 32) (hN32 : 2 ^ 32 ≤ N0) (x : Fin k) :
    x.val ≤ n0N.eval 0 N0 := by
  have := x.isLt
  dsimp [n0N, NatB.ofN, NatB.eval]
  omega

private theorem registerKey_sat_bMaxM {S : Setup} {w M N0 : ℕ} (sk : Bytes)
    (h : ((authGame S).encQ (.registerKey sk)).length ≤ 2 ^ 20) :
    AbsVal.Sat pqBaseAbs w (PB 32) (RShp.toAbsVal M 0 N0 (PB 32) bMaxM) sk := by
  have hL : (BitCodec.encode (11 : ℕ) ++ BitCodec.encode sk).length ≤ 2 ^ 20 := h
  rw [List.length_append, encode_bytes_len] at hL
  refine sat_pbDom (?_ : sk.length ≤ bMaxM.eval M)
  dsimp [bMaxM, LinB.const, LinB.eval]
  omega

private theorem ck_pbPair32_fits {w : ℕ} (hw64 : 64 ≤ w) (x : Bytes × Bytes)
    (hx1 : x.1.length ≤ 2 ^ 20) (hx2 : x.2.length ≤ 2 ^ 20) :
    EnvFitsW w sEnc (.cons (t := (.prod (PB 32) (PB 32) : Ty pqAtomicSig)) x .nil) := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hF : ∀ bs : Bytes, bs.length ≤ 2 ^ 20 → ValFitsW w sEnc (t := (PB 32 : Ty pqAtomicSig)) bs := by
    intro bs hbs
    have := encode_bytes_len bs
    change (BitCodec.encode bs).length < 2 ^ w
    omega
  exact ⟨⟨hF x.1 hx1, hF x.2 hx2⟩, trivial⟩

private theorem ck_pbPair32_take_sat {w M N0 : ℕ} (x : Bytes × Bytes) :
    AbsVal.Sat pqBaseAbs w (.prod (PB 32) (PB 32))
      (RShp.toAbsVal M 0 N0 _ (b32, b32)) (x.1.take 32, x.2.take 32) := by
  have hT : ∀ bs : Bytes, (bs.take 32).length ≤ b32.eval M := fun bs => by
    rw [List.length_take]
    dsimp [b32, bC, LinB.const, LinB.eval]
    simp only [Nat.zero_mul, Nat.add_zero]
    exact Nat.min_le_left _ _
  exact ⟨sat_pbDom (hT x.1), sat_pbDom (hT x.2)⟩

private theorem ck_inLen_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (x : Bytes × Bytes)
    (hx : ((ckWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    x.1.length ≤ 2 ^ 20 ∧ x.2.length ≤ 2 ^ 20 := by
  have henc : (ckWire (authGame S)).cIn.encode x = BitCodec.encode x.1 ++ BitCodec.encode x.2 := rfl
  rw [henc, List.length_append, encode_bytes_len, encode_bytes_len] at hx
  have hn20 : n ≤ 2 ^ 20 := hs.2.2.1
  unfold authNIO at hx
  omega

end SharedBase

/-! ## §2. Hook Pullbacks, `AuShortPTag` Transport, & `EarlyDet` Early-Return Lemmas -/

section PullbackAndEarly

private theorem pqMkRawAns_inl_iff (g : AuthPTag) (x : g.dom.denote) (y : g.cod.denote) :
    pqMkRawAns (.inl g) x y ↔ pqPrimRawAns g x y := by
  rcases g with g | g
  · cases g
    all_goals exact Iff.rfl
  · cases g
    all_goals exact Iff.rfl

private theorem shortAnsAt_mk_inl_iff (g : AuthPTag) (x : g.dom.denote) (y : g.cod.denote) :
    ShortAnsAt (primSpec + prfMsgKeysSpec) pqChalAnsBudget
      (pqPrfMkAnsBridge.toQ (.inl g) x) (pqPrfMkAnsBridge.ansFwd (.inl g) x y) ↔
    ShortAnsAt primSpec pqPrimAnsBudget
      (pqAuthPrimAnsBridge.toQ g x) (pqAuthPrimAnsBridge.ansFwd g x y) := by
  unfold ShortAnsAt
  rw [pqPrfMkAnsBridge.sigma_split, pqAuthPrimAnsBridge.sigma_split,
    List.length_append, List.length_append]
  have hEnc : pqPrfMkAnsBridge.ansEnc (pqPrfMkAnsBridge.toQ (.inl g) x)
      (pqPrfMkAnsBridge.ansFwd (.inl g) x y) =
    pqAuthPrimAnsBridge.ansEnc (pqAuthPrimAnsBridge.toQ g x)
      (pqAuthPrimAnsBridge.ansFwd g x y) := rfl
  have hBud : pqChalAnsBudget (pqPrfMkAnsBridge.toQ (.inl g) x) =
      pqPrimAnsBudget (pqAuthPrimAnsBridge.toQ g x) := rfl
  rw [hEnc, hBud]
  exact Nat.add_le_add_iff_left.trans Nat.add_le_add_iff_left.symm

private theorem pqMkShortRawAns_inl_iff (g : AuthPTag) (x : g.dom.denote) (y : g.cod.denote) :
    pqMkShortRawAns (.inl g) x y ↔ pqPrimShortRawAns g x y :=
  and_congr (shortAnsAt_mk_inl_iff g x y) (pqMkRawAns_inl_iff g x y)

private theorem chalToPrim_pqMkHooksDom_sound_plus {w M N0 : ℕ} {F : AuthKindFuels}
    (hw192 : w ≤ 192) (hM : M ≤ 116508) :
    RIfHooksSound pqAuthPrimIface (chalToPrimHooks msgKeyPrfOracle pqMkHooksDom) w M N0 F
      pqPrimRawAns (fun g x => AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ AuthPTagDomSmall g x)
      (pqPrimRawSiteDPlus w) (AuthAtomicSmpOk N0) := by
  have hMk := pqMkHooksDom_sound_plus (w := w) (M := M) (N0 := N0) (F := F) hw192 hM
  refine ⟨hMk.smpOk, fun g a out wp idx hidx he x hF hx => ?_⟩
  obtain ⟨hCap, hDom, hAns, hW⟩ := hMk.qryOk (.inl g) a out wp idx hidx he x hF hx
  refine ⟨hCap, hDom, fun y hy => hAns y ((pqMkRawAns_inl_iff g x y).mpr hy), le_trans ?_ hW⟩
  dsimp only [pqPrimRawSiteDPlus, pqMkRawSiteDPlus, pqPrimBitsQ, pqMkBitsQ, pqMkCanonExtra]
  have hEnc : BitCodec.encode (pqPrfMkAnsBridge.toQ (.inl g) x) =
      false :: BitCodec.encode (pqAuthPrimAnsBridge.toQ g x) := rfl
  have hCapG : auPrfMkCapG authAnsCap (.inl g) = auAuthPrimCapG authAnsCap g := rfl
  rw [hEnc, List.length_cons, hCapG]
  omega

private theorem chalToPrim_pqMkHooksShort_sound {w M N0 : ℕ} {F : AuthKindFuels}
    (hM : M ≤ 116508) :
    RIfHooksSound pqAuthPrimIface (chalToPrimHooks msgKeyPrfOracle pqMkHooksShort) w M N0 F
      pqPrimShortRawAns AuShortPTag (pqPrimHonestSiteD w) (AuthAtomicSmpOk N0) := by
  have hMk := pqMkHooksShort_sound (w := w) (M := M) (N0 := N0) (F := F) hM
  refine ⟨hMk.smpOk, fun g a out wp idx hidx he x hF hx => ?_⟩
  obtain ⟨hCap, hDom, hAns, hW⟩ := hMk.qryOk (.inl g) a out wp idx hidx he x hF hx
  exact ⟨hCap, hDom, fun y hy => hAns y ((pqMkShortRawAns_inl_iff g x y).mpr hy), hW⟩

private theorem chalToPrim_pqMkHooksHonest_eq :
    chalToPrimHooks msgKeyPrfOracle pqMkHooksHonest = pqPrimHooksHonest := rfl

private theorem gsupp_embedPrim_eq {A2 : AnsPred pqPrfMkIface} {A1 : AnsPred pqAuthPrimIface}
    (hA : ∀ g x y, A2 (.inl g) x y ↔ A1 g x y) {Γ t}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) :
    gsupp pqPrfMkIface A2 (wireEval (embedPrim msgKeyPrfOracle c) ρ) =
      gsupp pqAuthPrimIface A1 (wireEval c ρ) := by
  let L1 : ∀ {Δ u}, Comp pqAtomicOps pqAuthPrimIface Δ u → Comp pqAtomicOps pqPrfMkIface Δ u → Prop :=
    fun d d' => ∀ ρ', gsupp pqPrfMkIface A2 (wireEval d' ρ') ⊆ gsupp pqAuthPrimIface A1 (wireEval d ρ')
  let L2 : ∀ {Δ u}, Comp pqAtomicOps pqPrfMkIface Δ u → Comp pqAtomicOps pqAuthPrimIface Δ u → Prop :=
    fun d' d => ∀ ρ', gsupp pqAuthPrimIface A1 (wireEval d ρ') ⊆ gsupp pqPrfMkIface A2 (wireEval d' ρ')
  have hSim : ∀ {Δ u} (d : Comp pqAtomicOps pqAuthPrimIface Δ u),
      CompSim L1 d (embedPrim msgKeyPrfOracle d) ∧ CompSim L2 (embedPrim msgKeyPrfOracle d) d := by
    intro Δ u d
    induction d with
    | ret _ => exact ⟨.ret _, .ret _⟩
    | sample _ _ =>
        exact ⟨.leaf fun _ _ hy => ((gsupp_coins_eq A2 _).trans (gsupp_coins_eq A1 _).symm).subset hy,
          .leaf fun _ _ hy => ((gsupp_coins_eq A1 _).trans (gsupp_coins_eq A2 _).symm).subset hy⟩
    | query g _ =>
        exact ⟨.leaf fun _ y hy =>
            (gsupp_query_iff A1 g _ y).mpr ((hA g _ y).mp ((gsupp_query_iff A2 (.inl g) _ y).mp hy)),
          .leaf fun _ y hy =>
            (gsupp_query_iff A2 (.inl g) _ y).mpr ((hA g _ y).mpr ((gsupp_query_iff A1 g _ y).mp hy))⟩
    | bind _ _ ih1 ih2 => exact ⟨.bind ih1.1 ih2.1, .bind ih1.2 ih2.2⟩
    | ite _ _ _ ih1 ih2 => exact ⟨.ite _ ih1.1 ih2.1, .ite _ ih1.2 ih2.2⟩
    | caseOpt _ _ _ ih1 ih2 => exact ⟨.caseOpt _ ih1.1 ih2.1, .caseOpt _ ih1.2 ih2.2⟩
    | caseSum _ _ _ ih1 ih2 => exact ⟨.caseSum _ ih1.1 ih2.1, .caseSum _ ih1.2 ih2.2⟩
    | iter _ _ _ ih => exact ⟨.iter _ _ ih.1, .iter _ _ ih.2⟩
    | findM _ _ _ ih => exact ⟨.findM _ _ ih.1, .findM _ _ ih.2⟩
    | anyM _ _ _ ih => exact ⟨.anyM _ _ ih.1, .anyM _ _ ih.2⟩
    | mapM _ _ _ ih => exact ⟨.mapM _ _ ih.1, .mapM _ _ ih.2⟩
    | consumeFirstM _ _ _ _ ih => exact ⟨.consumeFirstM _ _ _ ih.1, .consumeFirstM _ _ _ ih.2⟩
    | foldM _ _ _ _ ih => exact ⟨.foldM _ _ _ ih.1, .foldM _ _ _ ih.2⟩
  exact Set.Subset.antisymm
    (CompSim.gsupp_subset A1 A2 (fun _ _ h => h) (hSim c).1 ρ)
    (CompSim.gsupp_subset A2 A1 (fun _ _ h => h) (hSim c).2 ρ)

private theorem compQFit_embedPrim_iff {A2 : AnsPred pqPrfMkIface} {A1 : AnsPred pqAuthPrimIface}
    {Q2 : ∀ g : pqPrfMkIface.Tag, (pqPrfMkIface.dom g).denote → Prop}
    {Q1 : ∀ g : AuthPTag, g.dom.denote → Prop}
    (hA : ∀ g x y, A2 (.inl g) x y ↔ A1 g x y) (hQ : ∀ g x, Q2 (.inl g) x ↔ Q1 g x) :
    ∀ {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ),
      compQFit A2 Q2 (embedPrim msgKeyPrfOracle c) ρ ↔ compQFit A1 Q1 c ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ => Iff.rfl
  | _, _, .query g e, ρ => hQ g (e.eval ρ)
  | _, _, .bind c k, ρ =>
      and_congr (compQFit_embedPrim_iff hA hQ c ρ) (forall_congr' fun x => by
        rw [gsupp_embedPrim_eq hA]
        exact imp_congr Iff.rfl (compQFit_embedPrim_iff hA hQ k (.cons x ρ)))
  | _, _, .ite _ c d, ρ => by
      dsimp only [embedPrim, compQFit]
      split_ifs
      · exact compQFit_embedPrim_iff hA hQ c ρ
      · exact compQFit_embedPrim_iff hA hQ d ρ
  | _, _, .caseOpt e cn cs, ρ => by
      dsimp only [embedPrim, compQFit]
      cases e.eval ρ with
      | none => exact compQFit_embedPrim_iff hA hQ cn ρ
      | some _ => exact compQFit_embedPrim_iff hA hQ cs _
  | _, _, .caseSum e cl cr, ρ => by
      dsimp only [embedPrim, compQFit]
      cases e.eval ρ with
      | inl _ => exact compQFit_embedPrim_iff hA hQ cl _
      | inr _ => exact compQFit_embedPrim_iff hA hQ cr _
  | _, _, .iter _ _ b, ρ =>
      forall_congr' fun _ => imp_congr Iff.rfl (forall_congr' fun a => by
        rw [Set.Subset.antisymm
          (gsupp_iterM_mono A1 A2 (fun a' => (gsupp_embedPrim_eq hA b (.cons a' ρ)).subset) _ _)
          (gsupp_iterM_mono A2 A1 (fun a' => (gsupp_embedPrim_eq hA b (.cons a' ρ)).symm.subset) _ _)]
        exact imp_congr Iff.rfl (compQFit_embedPrim_iff hA hQ b (.cons a ρ)))
  | _, _, .findM _ _ b, ρ | _, _, .anyM _ _ b, ρ | _, _, .mapM _ _ b, ρ | _, _, .consumeFirstM _ _ b _, ρ =>
      forall_congr' fun x => imp_congr Iff.rfl (compQFit_embedPrim_iff hA hQ b (.cons x ρ))
  | _, _, .foldM _ _ _ f, ρ =>
      forall_congr' fun _ => imp_congr Iff.rfl (forall_congr' fun x =>
        imp_congr Iff.rfl (forall_congr' fun a => by
          rw [Set.Subset.antisymm
            (gsupp_foldML_mono A1 A2 (fun x' a' => (gsupp_embedPrim_eq hA f (.cons x' (.cons a' ρ))).subset) _ _)
            (gsupp_foldML_mono A2 A1 (fun x' a' => (gsupp_embedPrim_eq hA f (.cons x' (.cons a' ρ))).symm.subset) _ _)]
          exact imp_congr Iff.rfl (compQFit_embedPrim_iff hA hQ f (.cons x (.cons a ρ)))))

private theorem embedPrim_canonAuthPrimC {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    embedPrim msgKeyPrfOracle (canonAuthPrimC tightWidths c) =
      canonPrfMkC tightWidths (embedPrim msgKeyPrfOracle c) := by
  dsimp only [canonAuthPrimC, canonPrfMkC]
  induction c with
  | query g e =>
      simp only [mapQueryComp, embedPrim,
        canonPrfMkQuery]
      rcases g with g | g
      · cases g
        all_goals rfl
      · cases g with
        | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => rfl
        | spqrInitSend _ _ =>
            dsimp only [canonAuthPTagQuery]
            split_ifs with h
            · rcases h with ⟨rfl, rfl⟩
              rfl
            · rfl
        | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
            dsimp only [canonAuthPTagQuery]
            split_ifs with h
            · subst h
              rfl
            · rfl
  | ret _ | sample _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [mapQueryComp, embedPrim]
      rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [mapQueryComp, embedPrim]
      rw [ih]

private theorem compQPred_prfMk_embedPrim {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    compQPred (prfMkTagInRangeB tightWidths) (embedPrim msgKeyPrfOracle c) =
      compQPred (authPTagInRangeB tightWidths) c := by
  induction c
  all_goals simp [compQPred, embedPrim, prfMkTagInRangeB, *]

private theorem compQFit_canonAuthPrimC_reSamp_auShort {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hRng : compQPred (authPTagInRangeB tightWidths) c = true) {ρ : Env Γ}
    (hq : compQFit pqPrimShortRawAns AuShortPTag c ρ) :
    compQFit (I := kiPrJ w hw0) (pqPrimShortReSampAns w hw0) AuShortPTag
      (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c)) ρ := by
  have hSupp := pqBaseSampFn_support_eq w hw0
  have hRng' : compQPred (prfMkTagInRangeB tightWidths) (embedPrim msgKeyPrfOracle c) = true :=
    (compQPred_prfMk_embedPrim c).trans hRng
  have hRes := compQFit_canonPrfMkC_reSamp_short hw0 (embedPrim msgKeyPrfOracle c) hRng'
    ((compQFit_embedPrim_iff pqMkShortRawAns_inl_iff (fun _ _ => Iff.rfl) c ρ).mpr hq)
  have hRes' := (compQFit_reSampC_iff (I := pqPrfMkIface) (pqBaseSampFn w hw0) hSupp
    pqMkShortRawAns AuMkShortDom _ ρ).mp hRes
  rw [← embedPrim_canonAuthPrimC] at hRes'
  exact (compQFit_reSampC_iff (I := pqAuthPrimIface) (pqBaseSampFn w hw0) hSupp
    pqPrimShortRawAns AuShortPTag _ ρ).mpr
    ((compQFit_embedPrim_iff pqMkShortRawAns_inl_iff (fun _ _ => Iff.rfl) _ ρ).mp hRes')

set_option linter.style.haveILetI false in
private theorem compQFit_short_to_wire {ιW ιT : Type} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {T : OracleSpec.{0, 0} ιT} {I : Iface pqAtomicSig T}
    (ws : WireSec W T I) (bud : W.Domain → ℕ) (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (ansFwd : ∀ g (x : (I.dom g).denote), (I.cod g).denote → W.Range (ws.toQ g x))
    (hBack : ∀ g x y, ws.ansBack g x (ansFwd g x y) = y)
    {Γ t} (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ)
    (h : compQFit (I := I)
      (fun g x y => ShortAnsAt W bud (ws.toQ g x) (ansFwd g x y) ∧ A g x y) Q c ρ) :
    letI := ws.domCodec
    letI := ws.pairCodec
    compQFit (fun g x y => ShortAnsAt (wireSpec I) (bud ∘ ws.wireIso.toQ) ⟨g, x⟩ y ∧ A g x y) Q c ρ :=
  letI := ws.domCodec
  letI := ws.pairCodec
  compQFit_mono_ans_dom (I := I)
    (fun g x y ⟨hS, hA⟩ =>
      ⟨(shortAnsAt_wireIso_iff ws.wireIso bud ⟨g, x⟩ (ansFwd g x y)).mpr (by
          rw [show ws.wireIso.ansBack ⟨g, x⟩ (ansFwd g x y) = y from hBack g x y]
          exact hS), hA⟩)
    (fun _ _ hq => hq) c ρ h

private def DetPure {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ) (v : t.denote) : Prop :=
  (∀ A Q, compQFit A Q c ρ) ∧ wireEval c ρ = pure v

private inductive EarlyDet :
    ∀ {Γ : List PT} {a : PT}, Comp pqxdhOps pqPrimIface Γ a → Env (embedCtx Γ) → (embedTy a).denote → Prop
  | ret {Γ a} (e : Expr pqxdhOps Γ a) (ρ) : EarlyDet (.ret e) ρ ((mapExpr e).eval ρ)
  | letV {Γ a b} (e : Expr pqxdhOps Γ b)
      (k : Var (b :: Γ) b → Comp pqxdhOps pqPrimIface (b :: Γ) a) (ρ v) :
      EarlyDet (k .zero) (.cons ((mapExpr e).eval ρ) ρ) v → EarlyDet (letV e k) ρ v
  | iteT {Γ a} (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps pqPrimIface Γ a) (ρ v) :
      (mapExpr b).eval ρ = true → EarlyDet c ρ v → EarlyDet (.ite b c d) ρ v
  | iteB {Γ a} (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps pqPrimIface Γ a) (ρ v) :
      EarlyDet c ρ v → EarlyDet d ρ v → EarlyDet (.ite b c d) ρ v

private theorem EarlyDet.toDet {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fC : ∀ {Γ a}, Comp pqxdhOps pqPrimIface Γ a → Comp pqAtomicOps I (embedCtx Γ) (embedTy a))
    (hRet : ∀ {Γ a} (e : Expr pqxdhOps Γ a), fC (.ret e) = .ret (mapExpr e))
    (hBind : ∀ {Γ a b} (c : Comp pqxdhOps pqPrimIface Γ b) (k : Comp pqxdhOps pqPrimIface (b :: Γ) a),
      fC (.bind c k) = .bind (fC c) (fC k))
    (hIte : ∀ {Γ a} (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps pqPrimIface Γ a),
      fC (.ite b c d) = .ite (mapExpr b) (fC c) (fC d))
    {Γ a} {c : Comp pqxdhOps pqPrimIface Γ a} {ρ : Env (embedCtx Γ)} {v : (embedTy a).denote}
    (h : EarlyDet c ρ v) : DetPure I (fC c) ρ v := by
  induction h with
  | ret e ρ =>
      rw [hRet]
      exact ⟨fun _ _ => trivial, rfl⟩
  | letV e k ρ v _ ih =>
      change DetPure I (fC (.bind (.ret e) (k .zero))) ρ v
      rw [hBind, hRet]
      refine ⟨fun A Q => ⟨trivial, fun x hx => (mem_gsupp_pure hx).symm ▸ ih.1 A Q⟩, ?_⟩
      change pure ((mapExpr e).eval ρ) >>= _ = pure v
      rw [pure_bind]
      exact ih.2
  | iteT b c d ρ v hb _ ih =>
      rw [hIte]
      refine ⟨fun A Q => ?_, ?_⟩
      · dsimp only [compQFit]
        rw [hb]
        exact ih.1 A Q
      · dsimp only [wireEval]
        rw [hb]
        exact ih.2
  | iteB b c d ρ v _ _ ih1 ih2 =>
      rw [hIte]
      refine ⟨fun A Q => ?_, ?_⟩
      · dsimp only [compQFit]
        split_ifs
        · exact ih1.1 A Q
        · exact ih2.1 A Q
      · dsimp only [wireEval]
        split_ifs
        · exact ih1.2
        · exact ih2.2

private theorem EarlyDet.toPrim {Γ a} {c : Comp pqxdhOps pqPrimIface Γ a}
    {ρ : Env (embedCtx Γ)} {v : (embedTy a).denote} (h : EarlyDet c ρ v) :
    DetPure pqAuthPrimIface (mapComp tlAuthPrim c) ρ v :=
  h.toDet (fun c => mapComp tlAuthPrim c) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)

private theorem EarlyDet.toMk {Γ a} {c : Comp pqxdhOps pqPrimIface Γ a}
    {ρ : Env (embedCtx Γ)} {v : (embedTy a).denote} (h : EarlyDet c ρ v) :
    DetPure pqPrfMkIface
      (mapComp tlPrfMk (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c)) ρ v :=
  h.toDet (fun c => mapComp tlPrfMk (liftPrimComp c)) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)

private theorem prepareAuthM5RecvHC_early_ne32 (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    (ρ : Env (embedCtx Δ))
    (hne : ¬((ρ.get (embedVar (Ext.wk x))).2.2.2.1.1.length = 32 ∧
      (ρ.get (embedVar (Ext.wk x))).2.2.2.1.2.1.length = 32 ∧
      (ρ.get (embedVar (Ext.wk x))).2.2.2.2.1.length = 32)) :
    EarlyDet (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh) ρ none := by
  have hFalse : ∀ (b1 b2 b3 : Bool) (h1 h2 e1 : Bytes),
      ¬(h1.length = 32 ∧ h2.length = 32 ∧ e1.length = 32) →
      (!(((((b1 && b2) && b3) && decide (h1.length = 32)) && decide (h2.length = 32)) &&
        decide (e1.length = 32))) = true := by
    intro _ _ _ h1 h2 e1 h
    by_cases c1 : h1.length = 32
    · by_cases c2 : h2.length = 32
      · simp [decide_eq_false (fun c3 => h ⟨c1, c2, c3⟩)]
      · simp [decide_eq_false c2]
    · simp [decide_eq_false c1]
  unfold prepareAuthM5RecvHC
  refine .letV _ _ _ _ (.letV _ _ _ _ ?_)
  cases checkAuth with
  | false =>
      rw [ite_eq_right Bool.false_ne_true]
      dsimp only [id]
      exact .letV _ _ _ _ (.letV _ _ _ _ (.letV _ _ _ _
        (.iteT _ _ _ _ _ (hFalse _ _ _ _ _ _ hne) (.ret _ _))))
  | true =>
      rw [ite_eq_left rfl]
      exact .iteB _ _ _ _ _ (.ret _ _)
        (.letV _ _ _ _ (.letV _ _ _ _ (.letV _ _ _ _
          (.iteT _ _ _ _ _ (hFalse _ _ _ _ _ _ hne) (.ret _ _)))))

private theorem prepareAuthM5SendHC_early_neLen (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ)
    (opk : Bool) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (skip : Expr pqxdhOps Δ .bool) (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy)
    (ρ : Env (embedCtx Δ))
    (hne : (ρ.get (embedVar (Ext.wk x))).2.2.2.1.length ≠
      (ρ.get (embedVar (Ext.wk x))).2.2.2.2.length) :
    EarlyDet (prepareAuthM5SendHC checkAuth S K_on K_ro opk skip mst x) ρ none := by
  have hD : ∀ (m0 m1 : Bytes), m0.length ≠ m1.length → (!decide (m0.length = m1.length)) = true :=
    fun _ _ h => by simp [decide_eq_false h]
  unfold prepareAuthM5SendHC
  refine .letV _ _ _ _ (.letV _ _ _ _ ?_)
  cases checkAuth with
  | false =>
      rw [ite_eq_right Bool.false_ne_true]
      dsimp only [id]
      exact .letV _ _ _ _ (.letV _ _ _ _ (.letV _ _ _ _ (.letV _ _ _ _ (.letV _ _ _ _
        (.letV _ _ _ _ (.iteT _ _ _ _ _ (hD _ _ hne) (.ret _ _)))))))
  | true =>
      rw [ite_eq_left rfl]
      exact .iteB _ _ _ _ _ (.ret _ _)
        (.letV _ _ _ _ (.letV _ _ _ _ (.letV _ _ _ _ (.letV _ _ _ _ (.letV _ _ _ _
          (.letV _ _ _ _ (.iteT _ _ _ _ _ (hD _ _ hne) (.ret _ _))))))))

private theorem compQFit_bind_let {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {Γ a b}
    {e : Expr pqAtomicOps Γ a} {k : Comp pqAtomicOps I (a :: Γ) b} {ρ : Env Γ}
    (hk : compQFit A Q k (.cons (e.eval ρ) ρ)) :
    compQFit A Q (.bind (.ret e) k) ρ :=
  ⟨trivial, fun _ hx => (mem_gsupp_pure hx).symm ▸ hk⟩

private theorem compQFit_bind_detNone {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {Γ a b}
    {p : Comp pqAtomicOps I Γ (.opt a)} {n : Comp pqAtomicOps I (.opt a :: Γ) b}
    {s : Comp pqAtomicOps I (a :: .opt a :: Γ) b} {ρ : Env Γ}
    (hp : DetPure I p ρ none) (hn : compQFit A Q n (.cons (t := .opt a) none ρ)) :
    compQFit A Q (.bind p (.caseOpt (.var .zero) n s)) ρ := by
  refine ⟨hp.1 A Q, fun x hx => ?_⟩
  rw [hp.2] at hx
  have hxEq := mem_gsupp_pure hx
  dsimp only [compQFit, Expr.eval, Env.get]
  rw [hxEq]
  exact hn

private theorem gsupp_let_elim {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ a b} {e : Expr pqAtomicOps Γ a} {k : Comp pqAtomicOps I (a :: Γ) b}
    {ρ : Env Γ} {v : b.denote}
    (h : v ∈ gsupp I A (wireEval (.bind (.ret e) k) ρ)) :
    v ∈ gsupp I A (wireEval k (.cons (e.eval ρ) ρ)) := by
  obtain ⟨x, hx, hk⟩ := mem_gsupp_bind h
  rwa [mem_gsupp_pure hx] at hk

private theorem gsupp_sendLeg_neLen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ a b} {cond : Expr pqAtomicOps Γ .bool}
    {eRet1 : Expr pqAtomicOps Γ b} {eRet2 : Expr pqAtomicOps (.opt a :: Γ) b}
    {p : Comp pqAtomicOps I Γ (.opt a)}
    {s : Comp pqAtomicOps I (a :: .opt a :: Γ) b} {ρ : Env Γ} {v : b.denote}
    (hRet : eRet2.eval (.cons (t := .opt a) none ρ) = eRet1.eval ρ)
    (hp : DetPure I p ρ none)
    (hv : v ∈ gsupp I A (wireEval (.ite cond (.ret eRet1)
      (.bind p (.caseOpt (.var .zero) (.ret eRet2) s))) ρ)) :
    v = eRet1.eval ρ := by
  dsimp only [wireEval] at hv
  split_ifs at hv
  · exact mem_gsupp_pure hv
  · obtain ⟨x, hx, hk⟩ := mem_gsupp_bind hv
    rw [hp.2] at hx
    have hxEq := mem_gsupp_pure hx
    dsimp only [wireEval, Expr.eval, Env.get] at hk
    rw [hxEq] at hk
    exact (mem_gsupp_pure hk).trans hRet

end PullbackAndEarly

attribute [local irreducible] gsupp

/-! ## §3. Shared & Per-Arm `krfl` Certificates -/

section KrflCerts

private abbrev roStepInTy : Ty pqAtomicSig :=
  .prod roListAtomicTy (.prod roAvlTy (.prod (PB 192) (_root_.ReductionDsl.B 192)))
private abbrev roStepOutTy : Ty pqAtomicSig :=
  .prod (drKeyT (ℓ := 0) (Pt := Empty)) (.prod roListAtomicTy roAvlTy)
private abbrev roStepBodyC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps A.toIface (roStepInTy :: Γ) roStepOutTy :=
  .bind (avlSearchB192C cap (.fst (.snd .v0)) (.snd (.snd (.snd .v0))))
    (.caseOpt (.fst .v0)
      (.bind (mapSamp A .drKey96)
        (.bind (avlInsertAtPathC cap
            (.fst (.snd .v2))
            (.snd .v1)
            (.snd (.snd (.snd .v2)))
            .v0)
          (.ret (.pair .v1
            (.pair (.cons (.pair (.fst (.snd (.snd .v3))) .v1) (.fst .v3)) .v0)))))
      (.ret (.pair .v0 (.pair (.fst .v2) (.fst (.snd .v2))))))

private abbrev roRootStepInTy : Ty pqAtomicSig :=
  .prod roRootListAtomicTy (.prod roRootAvlTy (.prod (.prod (PB 32) (PB 32)) (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))))
private abbrev roRootStepOutTy : Ty pqAtomicSig :=
  .prod (.prod (PB 32) (PB 32)) (.prod roRootListAtomicTy roRootAvlTy)
private abbrev roRootStepBodyC {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    Comp pqAtomicOps A.toIface (roRootStepInTy :: Γ) roRootStepOutTy :=
  .bind (avlSearchPair32C cap (.fst (.snd .v0)) (.snd (.snd (.snd .v0))))
    (.caseOpt (.fst .v0)
      (.bind (.bind (mapSamp A .bytes32) (.bind (mapSamp A .bytes32) (.ret (.pair .v1 .v0))))
        (.bind (avlInsertAtPathC cap
            (.fst (.snd .v2))
            (.snd .v1)
            (.snd (.snd (.snd .v2)))
            .v0)
          (.ret (.pair .v1
            (.pair (.cons (.pair (.fst (.snd (.snd .v3))) .v1) (.fst .v3)) .v0)))))
      (.ret (.pair .v0 (.pair (.fst .v2) (.fst (.snd .v2))))))

private def wk0 {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} : ∀ {a}, Var [t] a → Var (t :: Γ) a
  | _, .zero => .zero

private theorem roStepBodyC_eq_rename {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    roStepBodyC A cap (Γ := Γ) = compRename wk0 (roStepBodyC A cap (Γ := [])) := by
  dsimp only [roStepBodyC, compRename, wk0]; rfl

private theorem roRootStepBodyC_eq_rename {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    roRootStepBodyC A cap (Γ := Γ) = compRename wk0 (roRootStepBodyC A cap (Γ := [])) := by
  dsimp only [roRootStepBodyC, compRename, wk0]; rfl

private def roStepInS : RShp roStepInTy :=
  ((n0N, (bMaxM, drKeyShpW)), ((roBothAvlShpW n0N).1, (bMaxM, bMaxM)))
private def roStepOutS : RShp roStepOutTy :=
  (drKeyShpW, ((nNext, (bMaxM, drKeyShpW)), (roBothAvlShpW nNext).1))
private def roRootStepInS : RShp roRootStepInTy :=
  ((n0N, ((bMaxM, bMaxM), (b32, b32))), ((roBothAvlShpW n0N).2, ((bMaxM, bMaxM), (bMaxM, bMaxM))))
private def roRootStepOutS : RShp roRootStepOutTy :=
  ((b32, b32), ((nNext, ((bMaxM, bMaxM), (b32, b32))), (roBothAvlShpW nNext).2))

private abbrev BaseStep (arg : PT) :=
  ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
    Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5

private abbrev m5Step1 {arg : PT} (step : BaseStep arg) :
    Comp pqxdhOps pqPrimIface [.prod authM5StateTy arg] RSM5 :=
  letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => step mst x

private theorem eval_emptyRoBothAvl_dom :
    checkWp1 (roBothAvlShpW n0N) 700000 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksDom true [] .nil
        (.ret (I := pqPrfMkIface) emptyRoBothAvlE)) = true := by krfl

private theorem lits_emptyRoBothAvl :
    compLitsLeBI pqPrfMkIface rfl 4096
      (.ret (I := pqPrfMkIface) (emptyRoBothAvlE (Γ := []))) = true :=
  (compLitsLeBI_eq_fast pqPrfMkIface rfl 4096 _).trans (by krfl)

private structure CoreRoBundle (S : Setup) (F : AuthKindFuels) : Prop where
  syncDom : checkWp1 (roBothAvlShpW nNext) 1000000 0 0 25000000
    (evalCompR pqPrfMkIface pqMkHooksDom true tsSync
      (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
        ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
      (syncBodyC (I := pqPrfMkIface) F.K_cap)) = true
  syncHon : checkWp1 (roBothAvlShpW nNext) 1000000 0 0 25000000
    (evalCompR pqPrfMkIface pqMkHooksHonest true tsSync
      (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
        ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
      (syncBodyC (I := pqPrfMkIface) F.K_cap)) = true
  syncLits : compLitsLeBI pqPrfMkIface rfl 4096 (syncBodyC (I := pqPrfMkIface) F.K_cap) = true
  syncCaps : CapsOk F (compLoopCaps pqPrfMkIface (syncBodyC (I := pqPrfMkIface) F.K_cap)) tsSync
  stepDom : checkWp1 roStepOutS 500000 0 0 15000000
    (evalCompR pqPrfMkIface pqMkHooksDom true [cK, cK] (.cons roStepInS .nil)
      (roStepBodyC aiPrfMk F.K_cap (Γ := []))) = true
  stepHon : checkWp1 roStepOutS 500000 0 0 15000000
    (evalCompR pqPrfMkIface pqMkHooksHonest true [cK, cK] (.cons roStepInS .nil)
      (roStepBodyC aiPrfMk F.K_cap (Γ := []))) = true
  stepLits : compLitsLeBI pqPrfMkIface rfl 4096 (roStepBodyC aiPrfMk F.K_cap (Γ := [])) = true
  stepCaps : CapsOk F (compLoopCaps pqPrfMkIface (roStepBodyC aiPrfMk F.K_cap (Γ := []))) [cK, cK]
  rtStepDom : checkWp1 roRootStepOutS 540000 0 0 15000000
    (evalCompR pqPrfMkIface pqMkHooksDom true [cK, cK] (.cons roRootStepInS .nil)
      (roRootStepBodyC aiPrfMk F.K_cap (Γ := []))) = true
  rtStepHon : checkWp1 roRootStepOutS 540000 0 0 15000000
    (evalCompR pqPrfMkIface pqMkHooksHonest true [cK, cK] (.cons roRootStepInS .nil)
      (roRootStepBodyC aiPrfMk F.K_cap (Γ := []))) = true
  rtStepLits : compLitsLeBI pqPrfMkIface rfl 4096 (roRootStepBodyC aiPrfMk F.K_cap (Γ := [])) = true
  rtStepCaps : CapsOk F (compLoopCaps pqPrfMkIface (roRootStepBodyC aiPrfMk F.K_cap (Γ := []))) [cK, cK]

section DirectPrfCerts
attribute [local irreducible] checkWp1 checkWp2 checkShort checkHon1 checkHon2
  evalCompR compLoopCaps compLitsLeBI

private noncomputable abbrev roMetaOk {Γ t} (c : Comp pqAtomicOps pqPrfMkIface Γ t) (xs : List ℕ) : Prop :=
  compLitsLeBAtFast pqPrfMkIface rfl 4096 c = true ∧ compLoopCapsAtAcc pqPrfMkIface c [] = xs

private theorem coreRo_sync_eval (cap : ℕ) (qry) :
    checkWp1A (roBothAvlShpW nNext) 1000000 0 0 25000000
      (evalAtCompFast pqPrfMkIface authAtomicSmpEval qry true (syncBodyC (I := pqPrfMkIface) cap) tsSync
        (fAtEnvOfREnv (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil))) = true := by krfl
private theorem coreRo_sync_meta (cap : ℕ) :
    roMetaOk (syncBodyC (I := pqPrfMkIface) cap) [1, avlHeightCap cap, avlHeightCap cap, 1, avlHeightCap cap, avlHeightCap cap] := ⟨by krfl, by krfl⟩
private theorem coreRo_step_eval (cap : ℕ) (qry) :
    checkWp1A roStepOutS 500000 0 0 15000000
      (evalAtCompFast pqPrfMkIface authAtomicSmpEval qry true (roStepBodyC aiPrfMk cap (Γ := [])) [cK, cK]
        (fAtEnvOfREnv (.cons roStepInS .nil))) = true := by krfl
private theorem coreRo_step_meta (cap : ℕ) :
    roMetaOk (roStepBodyC aiPrfMk cap (Γ := [])) [avlHeightCap cap, avlHeightCap cap] := ⟨by krfl, by krfl⟩
private theorem coreRo_step_noQ {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    compQPred (fun _ => false) (roStepBodyC A cap (Γ := Γ)) = true :=
  (compQPred_eq_fast A.toIface (fun _ => rfl) _).trans (by krfl)
private theorem coreRo_rtStep_eval (cap : ℕ) (qry) :
    checkWp1A roRootStepOutS 540000 0 0 15000000
      (evalAtCompFast pqPrfMkIface authAtomicSmpEval qry true (roRootStepBodyC aiPrfMk cap (Γ := [])) [cK, cK]
        (fAtEnvOfREnv (.cons roRootStepInS .nil))) = true := by krfl
private theorem coreRo_rtStep_meta (cap : ℕ) :
    roMetaOk (roRootStepBodyC aiPrfMk cap (Γ := [])) [avlHeightCap cap, avlHeightCap cap] := ⟨by krfl, by krfl⟩
private theorem coreRo_rtStep_noQ {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} :
    compQPred (fun _ => false) (roRootStepBodyC A cap (Γ := Γ)) = true :=
  (compQPred_eq_fast A.toIface (fun _ => rfl) _).trans (by krfl)

private theorem coreRoBundle_ok (S : Setup) (F : AuthKindFuels) : CoreRoBundle S F := by
  let hA := avlHeightCap F.K_cap
  have h1 : 1 ≤ c1.eval F := by simp [c1, FuelTag.eval]
  have hk : hA ≤ cK.eval F := by
    have h := avlHeightCap_le_two_bits_add_two F.K_cap; dsimp only [hA, cK, FuelTag.eval]; omega
  have hSM := coreRo_sync_meta F.K_cap
  have hStM := coreRo_step_meta F.K_cap
  have hRtM := coreRo_rtStep_meta F.K_cap
  refine ⟨checkWp1_at_of_fast pqPrfMkIface pqMkHooksDom authAtomicSmpEval (fun _ _ => rfl) _ _ _ _ _ _ _ _ (coreRo_sync_eval F.K_cap _),
    checkWp1_at_of_fast pqPrfMkIface pqMkHooksHonest authAtomicSmpEval (fun _ _ => rfl) _ _ _ _ _ _ _ _ (coreRo_sync_eval F.K_cap _),
    (compLitsLeBI_eq_fast pqPrfMkIface rfl 4096 _).trans hSM.1,
    by rw [compLoopCaps_eq_acc pqPrfMkIface _, hSM.2]; exact ⟨h1, hk, hk, h1, hk, hk, trivial⟩,
    checkWp1_at_of_fast pqPrfMkIface pqMkHooksDom authAtomicSmpEval (fun _ _ => rfl) _ _ _ _ _ _ _ _ (coreRo_step_eval F.K_cap _),
    checkWp1_at_of_fast pqPrfMkIface pqMkHooksHonest authAtomicSmpEval (fun _ _ => rfl) _ _ _ _ _ _ _ _ (coreRo_step_eval F.K_cap _),
    (compLitsLeBI_eq_fast pqPrfMkIface rfl 4096 _).trans hStM.1,
    by rw [compLoopCaps_eq_acc pqPrfMkIface (roStepBodyC aiPrfMk F.K_cap (Γ := [])), hStM.2]; exact ⟨hk, hk, trivial⟩,
    checkWp1_at_of_fast pqPrfMkIface pqMkHooksDom authAtomicSmpEval (fun _ _ => rfl) _ _ _ _ _ _ _ _ (coreRo_rtStep_eval F.K_cap _),
    checkWp1_at_of_fast pqPrfMkIface pqMkHooksHonest authAtomicSmpEval (fun _ _ => rfl) _ _ _ _ _ _ _ _ (coreRo_rtStep_eval F.K_cap _),
    (compLitsLeBI_eq_fast pqPrfMkIface rfl 4096 _).trans hRtM.1,
    by rw [compLoopCaps_eq_acc pqPrfMkIface (roRootStepBodyC aiPrfMk F.K_cap (Γ := [])), hRtM.2]; exact ⟨hk, hk, trivial⟩⟩

private structure BaseStepCert (S : Setup) (F : AuthKindFuels) (arg : PT) (step : BaseStep arg)
    (ts : List FuelTag) (argS : RShp (embedTy arg)) (c0 : ℕ) : Prop where
  dom : checkWp2 prfRespOnOutW (prfM5StShpW nNext) c0 0 0 0
    (evalCompR pqPrfMkIface pqMkHooksDom true ts (.cons (prfM5StShpW n0N, argS) .nil)
      (rawMkPrimLift1 (m5Step1 step))) = true
  short : checkShort
    (evalCompR pqPrfMkIface pqMkHooksShort true ts (.cons (prfM5StShpW n0N, argS) .nil)
      (rawMkPrimLift1 (m5Step1 step))) = true
  hon : checkHon2 (respBaseOutH S) (prfM5StShpH nNext)
    (evalCompR pqPrfMkIface pqMkHooksHonest true ts (.cons (prfM5StShpH n0N, argS) .nil)
      (rawMkPrimLift1 (m5Step1 step))) = true
  caps : CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 step))) ts
  lits : compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (m5Step1 step)) = true

private theorem baseStepCerts_ok (S : Setup) (F : AuthKindFuels) (checkAuth : Bool) :
    BaseStepCert S F .nat (fun mst x => m5InitPrin1KeyB checkAuth F.K_on mst x) [o1] n0N 20000000 ∧
    BaseStepCert S F .nat (fun mst x => m5CorruptB checkAuth F.K_on mst x) [o1, o1] n0N 1000000 ∧
    BaseStepCert S F (.prod .nat .nat) (fun mst x => m5GenSpkB checkAuth F.K_on mst x)
      [o1, o1] (n0N, n0N) 85000000 ∧
    BaseStepCert S F (.prod .nat (.prod .nat .nat)) (fun mst x => m5GenOpkB checkAuth F.K_on mst x)
      [o1] (n0N, (n0N, n0N)) 20000000 ∧
    BaseStepCert S F (B 32) (fun mst x => m5RegisterB checkAuth mst x) [] bMaxM 80000000 := by
  have h1 : F.K_on ≤ o1.eval F := by simp [o1, FuelTag.eval]
  have mkCaps : ∀ {arg : PT} (step : BaseStep arg) (xs : List ℕ) (ts : List FuelTag),
      compLoopCapsPqAcc pqPrimIface (m5Step1 step) [] = xs → CapsOk F xs ts →
      CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5Step1 step))) ts := by
    intro arg step xs ts hEq hOk
    change CapsOk F (compLoopCaps pqPrfMkIface (embedPrim msgKeyPrfOracle (mapComp tlAuthPrim (m5Step1 step)))) ts
    rw [(compLoopCaps_embedPrim _).trans ((compLoopCaps_mapPrim _).trans
      ((compLoopCapsPq_eq_acc pqPrimIface _).trans hEq))]
    exact hOk
  have mkLits : ∀ {arg : PT} (step : BaseStep arg),
      compLitsLeBPqFast pqPrimIface (psampLitsLeBFast 4096) 4096 (m5Step1 step) = true →
      compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (m5Step1 step)) = true := fun step h =>
    (compLitsLeBI_embedPrim _).trans ((compLitsLeBI_mapPrim 4096 _).trans
      ((compLitsLeBPq_eq_fast pqPrimIface (psampLitsLeB_eq_fast 4096) 4096 _).trans h))
  cases checkAuth
  all_goals
    refine ⟨
      ⟨checkWp2_mapMkPrim_dom (m5Step1 (fun mst x => m5InitPrin1KeyB _ F.K_on mst x)) _ _ _ _ _ _ _ _ ?_,
       checkShort_mapMkPrim_short (m5Step1 (fun mst x => m5InitPrin1KeyB _ F.K_on mst x)) _ _ ?_,
       checkHon2_mapMkPrim_hon (m5Step1 (fun mst x => m5InitPrin1KeyB _ F.K_on mst x)) _ _ _ _ ?_,
       mkCaps _ [F.K_on] [o1] (by krfl) ⟨h1, trivial⟩, mkLits _ (by krfl)⟩,
      ⟨checkWp2_mapMkPrim_dom (m5Step1 (fun mst x => m5CorruptB _ F.K_on mst x)) _ _ _ _ _ _ _ _ ?_,
       checkShort_mapMkPrim_short (m5Step1 (fun mst x => m5CorruptB _ F.K_on mst x)) _ _ ?_,
       checkHon2_mapMkPrim_hon (m5Step1 (fun mst x => m5CorruptB _ F.K_on mst x)) _ _ _ _ ?_,
       mkCaps _ [F.K_on, F.K_on] [o1, o1] (by krfl) ⟨h1, h1, trivial⟩, mkLits _ (by krfl)⟩,
      ⟨checkWp2_mapMkPrim_dom (m5Step1 (fun mst x => m5GenSpkB _ F.K_on mst x)) _ _ _ _ _ _ _ _ ?_,
       checkShort_mapMkPrim_short (m5Step1 (fun mst x => m5GenSpkB _ F.K_on mst x)) _ _ ?_,
       checkHon2_mapMkPrim_hon (m5Step1 (fun mst x => m5GenSpkB _ F.K_on mst x)) _ _ _ _ ?_,
       mkCaps _ [F.K_on, F.K_on] [o1, o1] (by krfl) ⟨h1, h1, trivial⟩, mkLits _ (by krfl)⟩,
      ⟨checkWp2_mapMkPrim_dom (m5Step1 (fun mst x => m5GenOpkB _ F.K_on mst x)) _ _ _ _ _ _ _ _ ?_,
       checkShort_mapMkPrim_short (m5Step1 (fun mst x => m5GenOpkB _ F.K_on mst x)) _ _ ?_,
       checkHon2_mapMkPrim_hon (m5Step1 (fun mst x => m5GenOpkB _ F.K_on mst x)) _ _ _ _ ?_,
       mkCaps _ [F.K_on] [o1] (by krfl) ⟨h1, trivial⟩, mkLits _ (by krfl)⟩,
      ⟨checkWp2_mapMkPrim_dom (m5Step1 (fun mst x => m5RegisterB _ mst x)) _ _ _ _ _ _ _ _ ?_,
       checkShort_mapMkPrim_short (m5Step1 (fun mst x => m5RegisterB _ mst x)) _ _ ?_,
       checkHon2_mapMkPrim_hon (m5Step1 (fun mst x => m5RegisterB _ mst x)) _ _ _ _ ?_,
       mkCaps _ [] [] (by krfl) trivial, mkLits _ (by krfl)⟩⟩
    all_goals krfl

private theorem eval_ckRecvInit_ok (S : Setup) (b : QueryBudget) :
    checkWp1 (prfM5StShpW n0N, slotMetaShpW n0N) 60000 0 0 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [] (.cons (b32, b32) .nil)
        (rawPrimLift1 (prfCkRecvInitLegC S b))) = true ∧
    checkHon1 (prfM5StShpH n0N, slotMetaShpH n0N)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true [] (.cons (b32, b32) .nil)
        (rawPrimLift1 (prfCkRecvInitLegC S b))) = true :=
  ⟨checkWp1_mapPrim_dom (prfCkRecvInitLegC S b) _ _ _ _ _ _ _ (by krfl),
   checkHon1_mapPrim_hon (prfCkRecvInitLegC S b) _ _ _ (by krfl)⟩

private theorem eval_mkRecvInit_ok (S : Setup) (b : QueryBudget) :
    checkWp1 (prfM5StShpW n0N, slotMetaShpW n0N) 60000 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksDom true [] (.cons () .nil)
        (rawMkLift1 (prfMkRecvInitLegC S b))) = true ∧
    checkHon1 (prfM5StShpH n0N, slotMetaShpH n0N)
      (evalCompR pqPrfMkIface pqMkHooksHonest true [] (.cons () .nil)
        (rawMkLift1 (prfMkRecvInitLegC S b))) = true :=
  ⟨checkWp1_mapMk_dom (prfMkRecvInitLegC S b) _ _ _ _ _ _ _ (by krfl),
   checkHon1_mapMk_hon (prfMkRecvInitLegC S b) _ _ _ (by krfl)⟩

private abbrev slotRecvCapsL (S : Setup) (F : AuthKindFuels) (opk : Bool) : List ℕ :=
  let m := min F.K_on S.N_dh
  [F.K_on, m] ++ List.replicate (if opk then 5 else 4) F.K_on ++
    [m, m, F.K_ro, F.K_ro, F.K_ro, F.K_on, F.K_ro, F.K_ro, F.K_ro,
     F.K_on, F.K_on, F.K_on, F.K_on, m, m, m, m]

private theorem capsOk_slotRecvL (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (slotRecvCapsL S F opk) (tsSlotRecv opk) := by
  obtain ⟨h1, hm, hr⟩ := capsOk_o1_hm_hr S F
  cases opk with
  | false =>
      exact ⟨h1, hm, h1, h1, h1, h1, hm, hm, hr, hr, hr, h1, hr, hr, hr,
        h1, h1, h1, h1, hm, hm, hm, hm, trivial⟩
  | true =>
      exact ⟨h1, hm, h1, h1, h1, h1, h1, hm, hm, hr, hr, hr, h1, hr, hr, hr,
        h1, h1, h1, h1, hm, hm, hm, hm, trivial⟩

private structure SlotRecvCert {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (hooksDom hooksHon : RIfHooks A.toIface) (S : Setup) (F : AuthKindFuels) (opk : Bool) (c0 : ℕ)
    (cRaw : Comp pqAtomicOps A.toIface [embedTy (.prod (.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy)
      idealShadowTy)] (embedTy (.prod m5SlotResLegTy idealShadowTy)))
    (cMk : Comp pqAtomicOps pqPrfMkIface [embedTy (.prod (.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy)
      idealShadowTy)] (embedTy (.prod m5SlotResLegTy idealShadowTy))) : Prop where
  dom : checkWp1 (((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext), prfIdealShpW nNext)
    c0 900000000 200000 0 (evalCompR A.toIface hooksDom true (tsSlotRecv opk)
      (env1 (((prfM5StShpW n0N, slotMetaShpW n0N), recvShW), prfIdealShpW n0N)) cRaw) = true
  short32 : checkShort (evalCompR pqPrfMkIface pqMkHooksShort true (tsSlotRecv opk)
    (env1 (((prfM5StShpW n0N, slotMetaShpW n0N), recvShLen32), prfIdealShpW n0N)) cMk) = true
  hon : checkHon1 (t := embedTy _)
    (((respRecvOutH S, prfM5StShpH nNext), slotMetaShpH nNext), prfIdealShpH nNext)
    (evalCompR A.toIface hooksHon true (tsSlotRecv opk)
      (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShH), prfIdealShpH n0N)) cRaw) = true
  honSt : checkHon1 (t := embedTy _)
    (((RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), prfM5StShpH nNext),
      slotMetaShpH nNext), prfIdealShpH nNext)
    (evalCompR A.toIface hooksHon true (tsSlotRecv opk)
      (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShW), prfIdealShpH n0N)) cRaw) = true
  shortKem : checkHon1 (t := embedTy _)
    (((respRecvShortKemOutH S, prfM5StShpH nNext), slotMetaShpH nNext), prfIdealShpH nNext)
    (evalCompR A.toIface hooksHon true (tsSlotRecv opk)
      (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), recvShShortH), prfIdealShpH n0N)) cRaw) = true
  caps : CapsOk F (compLoopCaps A.toIface cRaw) (tsSlotRecv opk)
  lits : compLitsLeBI A.toIface rfl 4096 cRaw = true

private abbrev sRecvInTy : PT := .prod (.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy) idealShadowTy

private theorem evalCompRPq_slotRecvChal_eq
    (evalS : (s : PSamp) → Option (RShp (embedTy s.ty) × WorkP))
    (evalQ : (g : mkI0.Tag) → RShp (embedTy (mkI0.dom g)) → Option (RShp (embedTy (mkI0.cod g)) × WorkP))
    (hMk : ∀ a b, evalQ (.inr (32 : ℕ+)) a = evalQ (.inl (.deriveMsgKeys 32)) b)
    (S : Setup) (K_on K_ro : ℕ) (opk : Bool) (ts : List FuelTag) (ε : REnvP [sRecvInTy]) :
    evalCompRPq mkI0 evalS evalQ true ts ε (m5SlotRecvChalClosedHC S K_on K_ro opk) =
      evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) true ts ε (m5SlotRecvPrimClosedHC S K_on K_ro opk) := by
  have hB {Γ₁ Γ₂ t u} {c₁ : Comp pqxdhOps mkI0 Γ₁ t} {c₂ : Comp pqxdhOps pqPrimIface Γ₂ t}
      {k₁ : Comp pqxdhOps mkI0 (t :: Γ₁) u} {k₂ : Comp pqxdhOps pqPrimIface (t :: Γ₂) u} {ts ε₁ ε₂}
      (hc : evalCompRPq mkI0 evalS evalQ true ts ε₁ c₁ = evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) true ts ε₂ c₂)
      (hk : ∀ sc t', evalCompRPq mkI0 evalS evalQ true t' (.cons sc ε₁) k₁ = evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) true t' (.cons sc ε₂) k₂) :
      evalCompRPq mkI0 evalS evalQ true ts ε₁ (.bind c₁ k₁) = evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) true ts ε₂ (.bind c₂ k₂) := by
    dsimp only [evalCompRPq, bind, Option.bind]; rw [hc]
    cases evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) true ts ε₂ c₂ with | none => rfl | some _ => dsimp only [Option.bind]; rw [hk]
  have hO {Γ₁ Γ₂ t u} {e₁ : Expr pqxdhOps Γ₁ (.opt t)} {e₂ : Expr pqxdhOps Γ₂ (.opt t)}
      {n₁ : Comp pqxdhOps mkI0 Γ₁ u} {n₂ : Comp pqxdhOps pqPrimIface Γ₂ u}
      {s₁ : Comp pqxdhOps mkI0 (t :: Γ₁) u} {s₂ : Comp pqxdhOps pqPrimIface (t :: Γ₂) u} {ts ε₁ ε₂}
      (he : evalExprRPq true ts ε₁ e₁ = evalExprRPq true ts ε₂ e₂)
      (hn : ∀ t', evalCompRPq mkI0 evalS evalQ true t' ε₁ n₁ = evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) true t' ε₂ n₂)
      (hs : ∀ sc t', evalCompRPq mkI0 evalS evalQ true t' (.cons sc ε₁) s₁ = evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) true t' (.cons sc ε₂) s₂) :
      evalCompRPq mkI0 evalS evalQ true ts ε₁ (.caseOpt e₁ n₁ s₁) = evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) true ts ε₂ (.caseOpt e₂ n₂ s₂) := by
    dsimp only [evalCompRPq, bind, Option.bind]; rw [he]
    cases evalExprRPq true ts ε₂ e₂ with
    | none => rfl | some pe =>
      dsimp only [Option.bind]; rw [hn]
      cases evalCompRPq pqPrimIface evalS (fun g a => evalQ (.inl g) a) true pe.2.2 ε₂ n₂ with | none => rfl | some _ => dsimp only [Option.bind]; rw [hs]
  have hL {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {eS eQ ts Γ t u} {e : Expr pqxdhOps Γ t}
      {k : Comp pqxdhOps I (t :: Γ) u} {ε : REnvP Γ} {s : RShp (embedTy t)} (he : evalExprRPq true ts ε e = some (s, WorkP.zero, ts)) :
      evalCompRPq I eS eQ true ts ε (.bind (.ret e) k) = evalCompRPq I eS eQ true ts (.cons s ε) k := by
    dsimp only [evalCompRPq, bind, Option.bind]; rw [he]; dsimp only [Option.bind]
    cases evalCompRPq I eS eQ true ts (.cons s ε) k with
    | none => rfl | some r => rcases r with ⟨_, ⟨_, _, _, _⟩, _⟩; simp only [WorkP.add, WorkP.zero, Nat.zero_add]
  unfold m5SlotRecvChalClosedHC m5SlotRecvPrimClosedHC m5SlotRecvChalHC m5SlotRecvPrimHC
    letV _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC bindV caseOptV
  refine hB rfl fun _ _ => hB rfl fun _ _ => hB rfl fun _ _ => hB rfl fun _ _ =>
    hB (evalCompRPq_liftPrim _ _ _ _ _ _ _) fun _ _ => hO rfl (fun _ => rfl) fun _ _ =>
    hB (evalCompRPq_liftPrim _ _ _ _ _ _ _) fun _ _ => hO rfl (fun _ => rfl) fun _ _ =>
    hB rfl fun _ _ => hB rfl fun _ _ => hB rfl fun _ _ =>
    hB (hO rfl (fun _ => rfl) fun _ _ => by
      unfold evalSlotTargetForgedChalKC evalSlotTargetForgedPrimKC letV
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC bindV caseOptV queryPrim queryDeriveMk
      refine (hL rfl).trans ((hL rfl).trans ((hL rfl).trans (Eq.trans ?_
        ((hL rfl).symm.trans ((hL rfl).symm.trans ((hL rfl).symm.trans (hL rfl).symm))))))
      exact hB (evalCompRPq_liftPrim _ _ _ _ _ _ _) fun _ _ => hO rfl (fun _ => rfl) fun _ _ =>
        hB (by dsimp only [evalCompRPq, evalExprRPq, bind, Option.bind, Ext.wk, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v, REnvP.get]
               exact congrArg (Option.bind · _) (hMk _ _)) fun _ _ =>
        hB (evalCompRPq_liftPrim _ _ _ _ _ _ _) fun _ _ => rfl) fun _ _ =>
    hB rfl fun _ _ => hB (evalCompRPq_liftPrim _ _ _ _ _ _ _) fun _ _ => rfl

private theorem slotRecvChal_meta_eq (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLoopCapsPq (m5SlotRecvChalClosedHC S K_on K_ro opk) = compLoopCapsPq (m5SlotRecvPrimClosedHC S K_on K_ro opk) ∧
    compLitsLeBPq (psampLitsLeB 4096) 4096 (m5SlotRecvChalClosedHC S K_on K_ro opk) =
      compLitsLeBPq (psampLitsLeB 4096) 4096 (m5SlotRecvPrimClosedHC S K_on K_ro opk) := by
  constructor
  all_goals
    dsimp only [m5SlotRecvChalClosedHC, m5SlotRecvPrimClosedHC, m5SlotRecvChalHC, m5SlotRecvPrimHC,
      letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV, compLoopCapsPq, compLitsLeBPq]
    simp only [compLoopCapsPq_liftPrim, compLitsLeBPq_liftPrim]; rfl

private noncomputable abbrev sRecvEnv (mS : RShp authM5AtomicTy) (mtS : RShp m5SlotMetaAtomTy)
    (qS : RShp authRecvQAtomicTy) (shS : RShp shA) := (lOfR sRecvInTy (((mS, mtS), qS), shS), ())
private noncomputable abbrev sRecvDomB (S : Setup) (F : AuthKindFuels) (opk : Bool) : Bool :=
  checkWp1L (lOfR (.prod m5SlotResLegTy idealShadowTy) (((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext), prfIdealShpW nNext))
    4450000000 900000000 200000 0 (evalLegCompFast pqPrimIface legSmpEval fAuthPrimQryDom true
      (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk) (tsSlotRecv opk) (sRecvEnv (prfM5StShpW n0N) (slotMetaShpW n0N) recvShW (prfIdealShpW n0N)))
private noncomputable abbrev sRecvDomCB (S : Setup) (F : AuthKindFuels) (opk : Bool) : Bool :=
  checkWp1L (lOfR (.prod m5SlotResLegTy idealShadowTy) (((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext), prfIdealShpW nNext))
    4150000000 900000000 200000 0 (evalLegCompFast mkI0 legSmpEval fMkQryDom true
      (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk) (tsSlotRecv opk) (sRecvEnv (prfM5StShpW n0N) (slotMetaShpW n0N) recvShW (prfIdealShpW n0N)))
private noncomputable abbrev sRecvHonPB (S : Setup) (F : AuthKindFuels) (outR : RShp authRespAtomicTy)
    (qS : RShp authRecvQAtomicTy) (opk : Bool) : Bool :=
  checkHon1L (lOfR (.prod m5SlotResLegTy idealShadowTy) (((outR, prfM5StShpH nNext), slotMetaShpH nNext), prfIdealShpH nNext))
    (evalLegCompFast pqPrimIface legSmpEval fPrimQryHon true (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk)
      (tsSlotRecv opk) (sRecvEnv (prfM5StShpH n0N) (slotMetaShpH n0N) qS (prfIdealShpH n0N)))

private theorem slotRecvP_dom_f (S F) : sRecvDomB S F false = true := by krfl
private theorem slotRecvP_dom_t (S F) : sRecvDomB S F true = true := by krfl
private theorem slotRecvP_short32_f (S : Setup) (F : AuthKindFuels) : checkShortL (evalLegCompFast pqPrimIface legSmpEval fMkPrimQryShort true (m5SlotRecvPrimClosedHC S F.K_on F.K_ro false) (tsSlotRecv false) (sRecvEnv (prfM5StShpW n0N) (slotMetaShpW n0N) recvShLen32 (prfIdealShpW n0N))) = true := by krfl
private theorem slotRecvP_short32_t (S : Setup) (F : AuthKindFuels) : checkShortL (evalLegCompFast pqPrimIface legSmpEval fMkPrimQryShort true (m5SlotRecvPrimClosedHC S F.K_on F.K_ro true) (tsSlotRecv true) (sRecvEnv (prfM5StShpW n0N) (slotMetaShpW n0N) recvShLen32 (prfIdealShpW n0N))) = true := by krfl
private theorem slotRecvP_hon_f (S F) : sRecvHonPB S F (respRecvOutH S) recvShH false = true := by krfl
private theorem slotRecvP_hon_t (S F) : sRecvHonPB S F (respRecvOutH S) recvShH true = true := by krfl
private theorem slotRecvP_honSt_f (S F) : sRecvHonPB S F (RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S)) recvShW false = true := by krfl
private theorem slotRecvP_honSt_t (S F) : sRecvHonPB S F (RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S)) recvShW true = true := by krfl
private theorem slotRecvP_shortKem_f (S F) : sRecvHonPB S F (respRecvShortKemOutH S) recvShShortH false = true := by krfl
private theorem slotRecvP_shortKem_t (S F) : sRecvHonPB S F (respRecvShortKemOutH S) recvShShortH true = true := by krfl
private theorem slotRecvC_dom_f (S F) : sRecvDomCB S F false = true := by krfl
private theorem slotRecvC_dom_t (S F) : sRecvDomCB S F true = true := by krfl
private theorem slotRecvP_caps_pq (S : Setup) (F : AuthKindFuels) (opk : Bool) : compLoopCapsPq (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk) = slotRecvCapsL S F opk :=
  (compLoopCapsPq_eq_acc pqPrimIface _).trans (by cases opk <;> krfl)
private theorem slotRecvP_lits_pq (S : Setup) (F : AuthKindFuels) (opk : Bool) : compLitsLeBPq (psampLitsLeB 4096) 4096 (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk) = true :=
  (compLitsLeBPq_eq_fast pqPrimIface (psampLitsLeB_eq_fast 4096) 4096 _).trans (by cases opk <;> krfl)

private theorem slotRecvP_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    SlotRecvCert aiAuthPrim pqPrimHooksDom pqPrimHooksHonest S F opk 4450000000
      (rawPrimLift1 (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk))
      (rawMkPrimLift1 (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk)) := by
  refine ⟨
    checkWp1_mapPrim_dom _ _ _ _ _ _ _ _ (by cases opk; exact slotRecvP_dom_f S F; exact slotRecvP_dom_t S F),
    checkShort_mapMkPrim_short _ _ _ (by cases opk; exact slotRecvP_short32_f S F; exact slotRecvP_short32_t S F),
    checkHon1_mapPrim_hon _ _ _ _ (by cases opk; exact slotRecvP_hon_f S F; exact slotRecvP_hon_t S F),
    checkHon1_mapPrim_hon _ _ _ _ (by cases opk; exact slotRecvP_honSt_f S F; exact slotRecvP_honSt_t S F),
    checkHon1_mapPrim_hon _ _ _ _ (by cases opk; exact slotRecvP_shortKem_f S F; exact slotRecvP_shortKem_t S F), ?_,
    (compLitsLeBI_mapPrim 4096 _).trans (slotRecvP_lits_pq S F opk)⟩
  change CapsOk F (compLoopCaps pqAuthPrimIface (mapComp tlAuthPrim _)) _
  rw [compLoopCaps_mapPrim, slotRecvP_caps_pq]; exact capsOk_slotRecvL S F opk

private theorem slotRecvC_cert (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    SlotRecvCert aiPrfMk pqMkHooksDom pqMkHooksHonest S F opk 4150000000
      (rawMkLift1 (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk))
      (rawMkLift1 (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk)) := by
  have hP := slotRecvP_cert S F opk
  have hM := slotRecvChal_meta_eq S F.K_on F.K_ro opk
  have hLift {H : RIfHooks pqPrfMkIface} {eS' eQ'}
      (hMk : ∀ a b, evalQryMk H (.inr (32 : ℕ+)) a = evalQryMk H (.inl (.deriveMsgKeys 32)) b)
      (hS : evalSampAtomic aiPrfMk H = eS') (hQ : (fun g a => evalQryMk H (.inl g) a) = eQ') (s) :=
    (evalCompR_mapMk H true (tsSlotRecv opk) (.cons s .nil) (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk)).trans
      ((evalCompRPq_slotRecvChal_eq _ _ hMk S F.K_on F.K_ro opk _ (.cons s .nil)).trans
        (congrArg₂ (fun eS eQ => evalCompRPq pqPrimIface eS eQ true (tsSlotRecv opk) (.cons s .nil)
          (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk)) hS hQ))
  have hSh : ∀ s, evalCompR pqPrfMkIface pqMkHooksShort true (tsSlotRecv opk) (.cons s .nil) (rawMkLift1 (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk)) =
      evalCompR pqPrfMkIface pqMkHooksShort true (tsSlotRecv opk) (.cons s .nil) (rawMkPrimLift1 (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk)) := fun s =>
    (hLift (H := pqMkHooksShort) (fun _ _ => rfl) rfl rfl s).trans (evalCompR_mapMkPrim pqMkHooksShort true (tsSlotRecv opk) (.cons s .nil) _).symm
  have hHon : ∀ s, evalCompR pqPrfMkIface pqMkHooksHonest true (tsSlotRecv opk) (.cons s .nil) (rawMkLift1 (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk)) =
      evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsSlotRecv opk) (.cons s .nil) (rawPrimLift1 (m5SlotRecvPrimClosedHC S F.K_on F.K_ro opk)) := fun s =>
    (hLift (H := pqMkHooksHonest) (fun _ _ => rfl) rfl rfl s).trans (evalCompR_mapPrim pqPrimHooksHonest true (tsSlotRecv opk) (.cons s .nil) _).symm
  refine ⟨checkWp1_mapMk_dom (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk) _ _ _ _ _ _ _ (by cases opk; exact slotRecvC_dom_f S F; exact slotRecvC_dom_t S F),
    (congrArg checkShort (hSh _)).trans hP.short32, (congrArg (checkHon1 _) (hHon _)).trans hP.hon,
    (congrArg (checkHon1 _) (hHon _)).trans hP.honSt, (congrArg (checkHon1 _) (hHon _)).trans hP.shortKem, ?_,
    (compLitsLeBI_mapMk 4096 _).trans (hM.2.trans (slotRecvP_lits_pq S F opk))⟩
  change CapsOk F (compLoopCaps pqPrfMkIface (mapComp tlPrfMk _)) _
  rw [compLoopCaps_mapMk, hM.1, slotRecvP_caps_pq]; exact capsOk_slotRecvL S F opk

end DirectPrfCerts

private theorem lits_ckRecvInit (S : Setup) (b : QueryBudget) {N0 : ℕ} (hK : b.q_total ≤ N0) :
    CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (rawPrimLift1 (prfCkRecvInitLegC S b)) :=
  ⟨⟨(Nat.min_le_left _ _).trans hK, trivial⟩,
    ⟨⟨trivial, trivial⟩, compNatLitsOk_of_leBI _ rfl (Nat.zero_le N0) _ (by krfl)⟩⟩

private theorem lits_mkRecvInit (S : Setup) (b : QueryBudget) {N0 : ℕ} (hK : b.q_total ≤ N0) :
    CompNatLitsOk pqPrfMkIface N0 (AuthAtomicSmpOk N0) (rawMkLift1 (prfMkRecvInitLegC S b)) :=
  ⟨⟨(Nat.min_le_left _ _).trans hK, trivial⟩,
    ⟨⟨trivial, trivial⟩, compNatLitsOk_of_leBI _ rfl (Nat.zero_le N0) _ (by krfl)⟩⟩

private theorem tagsSmall_prf {N0 : ℕ} (hN : 4 ≤ N0) (opk : Bool) :
    TagsSmall N0 tsFin ∧ TagsSmall N0 tsSend ∧ TagsSmall N0 (tsCkRecv opk) ∧
      TagsSmall N0 (tsMkRecv opk) ∧ TagsSmall N0 (tsSlotRecv opk) ∧
      TagsSmall N0 tsSync ∧ TagsSmall N0 [cK, cK] ∧ TagsSmall N0 [o1] ∧ TagsSmall N0 [o1, o1] := by
  refine ⟨by simp [tsFin, TagsSmall, FuelTag.small, o1, o4],
    by simp [tsSend, TagsSmall, FuelTag.small, o1, r1],
    by
      cases opk
      all_goals simp [tsCkRecv, TagsSmall, FuelTag.small, o1, r1],
    by
      cases opk
      all_goals simp [tsMkRecv, TagsSmall, FuelTag.small, o1, r1],
    by
      cases opk
      all_goals simp [tsSlotRecv, TagsSmall, FuelTag.small, o1, r1],
    by
      simp [tsSync, TagsSmall, FuelTag.small, c1, cK]
      omega,
    by simp [TagsSmall, FuelTag.small, cK],
    by simp [TagsSmall, FuelTag.small, o1],
    by simp [TagsSmall, FuelTag.small, o1]⟩

end KrflCerts

/-! ## §4. Unified `PrfMode`, Polymorphic Combinators, & Unified `PrfFamily` Dispatch -/

section SharedCombinators

set_option linter.style.haveILetI false in
private structure PrfMode (F : M5PrfFlavor) where
  AI : AtomicIface F.T
  hAI : AI.toIface = F.I
  rawAns : AnsPred AI.toIface
  domQ : ∀ g : AI.toIface.Tag, (AI.toIface.dom g).denote → Prop
  siteD : ℕ → SiteD pqAtomicOps AI.toIface
  shortAns : AnsPred AI.toIface
  shortQ : ∀ g : AI.toIface.Tag, (AI.toIface.dom g).denote → Prop
  honAns : AnsPred AI.toIface
  honSiteD : ℕ → SiteD pqAtomicOps AI.toIface
  hooksDom : RIfHooks AI.toIface
  hooksHon : RIfHooks AI.toIface
  hooksDom_sound : ∀ {w M N0} {Fu : AuthKindFuels}, w ≤ 192 → M ≤ 116508 →
    RIfHooksSound AI.toIface hooksDom w M N0 Fu rawAns domQ (siteD w) (AuthAtomicSmpOk N0)
  hooksHon_sound : ∀ {w M N0} {Fu : AuthKindFuels},
    RIfHooksSound AI.toIface hooksHon w M N0 Fu honAns (fun _ _ => True) (honSiteD w) (AuthAtomicSmpOk N0)
  pullHooks : RIfHooks pqPrfMkIface → RIfHooks AI.toIface
  pullDom_sound : ∀ {w M N0} {Fu : AuthKindFuels}, w ≤ 192 → M ≤ 116508 →
    RIfHooksSound AI.toIface (pullHooks pqMkHooksDom) w M N0 Fu rawAns domQ (siteD w) (AuthAtomicSmpOk N0)
  pullShort_sound : ∀ {w M N0} {Fu : AuthKindFuels}, M ≤ 116508 →
    RIfHooksSound AI.toIface (pullHooks pqMkHooksShort) w M N0 Fu shortAns shortQ (honSiteD w) (AuthAtomicSmpOk N0)
  pullHon_sound : ∀ {w M N0} {Fu : AuthKindFuels},
    RIfHooksSound AI.toIface (pullHooks pqMkHooksHonest) w M N0 Fu honAns (fun _ _ => True)
      (honSiteD w) (AuthAtomicSmpOk N0)
  toMk : ∀ {Γ t}, Comp pqAtomicOps AI.toIface Γ t → Comp pqAtomicOps pqPrfMkIface Γ t
  eval_toMk : ∀ {Γ t} (H : RIfHooks pqPrfMkIface) (ts : List FuelTag) (ε : REnv Γ)
    (c : Comp pqAtomicOps AI.toIface Γ t),
    evalCompR AI.toIface (pullHooks H) true ts ε c = evalCompR pqPrfMkIface H true ts ε (toMk c)
  caps_toMk : ∀ {Γ t} (c : Comp pqAtomicOps AI.toIface Γ t),
    compLoopCaps AI.toIface c = compLoopCaps pqPrfMkIface (toMk c)
  lits_toMk : ∀ {Γ t} (c : Comp pqAtomicOps AI.toIface Γ t),
    compLitsLeBI AI.toIface rfl 4096 c = compLitsLeBI pqPrfMkIface rfl 4096 (toMk c)
  siteD_opX : ∀ w, (siteD w).f = (pqAuthEMF w).opX
  honSiteD_opX : ∀ w, (honSiteD w).f = (pqAuthEMF w).opX
  liftPrim1 : ∀ {a b : PT} {Γ : List (Ty pqAtomicSig)},
    Comp pqxdhOps pqPrimIface [a] b → Expr pqAtomicOps Γ (embedTy a) →
    Comp pqAtomicOps AI.toIface Γ (embedTy b)
  rawLiftPrim1 : ∀ {a b : PT}, Comp pqxdhOps pqPrimIface [a] b →
    Comp pqAtomicOps AI.toIface [embedTy a] (embedTy b)
  toMk_rawLiftPrim1 : ∀ {a b : PT} (c : Comp pqxdhOps pqPrimIface [a] b),
    toMk (rawLiftPrim1 c) = rawMkPrimLift1 c
  liftPrim1_ok : ∀ {w a b Γ} {A : AnsPred AI.toIface}
    {Q : ∀ g : AI.toIface.Tag, (AI.toIface.dom g).denote → Prop} {W : SiteD pqAtomicOps AI.toIface}
    {P : (embedTy b).denote → Prop} {cap : ℕ}
    (c : Comp pqxdhOps pqPrimIface [a] b) (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ),
    EnvFitsW w sEnc ρ → exprFitsW w sEnc e ρ → exprWork W.f e ρ = 0 →
    CompOkAt AI.toIface w A Q W (rawLiftPrim1 c) (.cons (e.eval ρ) .nil) P cap →
    CompOkAt AI.toIface w A Q W (liftPrim1 c e) ρ P cap
  liftPrim1_qfit : ∀ {a b Γ} {A : AnsPred AI.toIface}
    {Q : ∀ g : AI.toIface.Tag, (AI.toIface.dom g).denote → Prop}
    (c : Comp pqxdhOps pqPrimIface [a] b) (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ),
    compQFit A Q (rawLiftPrim1 c) (.cons (e.eval ρ) .nil) → compQFit A Q (liftPrim1 c e) ρ
  liftPrim1_gsupp : ∀ {a b Γ} {A : AnsPred AI.toIface} {v : (embedTy b).denote}
    (c : Comp pqxdhOps pqPrimIface [a] b) (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ),
    v ∈ gsupp AI.toIface A (wireEval (liftPrim1 c e) ρ) →
    v ∈ gsupp AI.toIface A (wireEval (rawLiftPrim1 c) (.cons (e.eval ρ) .nil))
  toMk_syncBody : ∀ cap, toMk (syncBodyC (I := AI.toIface) cap) = syncBodyC (I := pqPrfMkIface) cap
  toMk_roStepBody : ∀ cap, toMk (roStepBodyC AI cap (Γ := [])) = roStepBodyC aiPrfMk cap (Γ := [])
  toMk_roRootStepBody : ∀ cap, toMk (roRootStepBodyC AI cap (Γ := [])) = roRootStepBodyC aiPrfMk cap (Γ := [])
  inShp : RShp F.X
  inShp_caps : RShp.capsOk F.X inShp = true
  inMap : F.X.denote → F.X.denote
  inMap_sat : ∀ {w M N0} (x : F.X.denote),
    AbsVal.Sat pqBaseAbs w F.X (RShp.toAbsVal M 0 N0 F.X inShp) (inMap x)
  tagInRange : F.I.Tag → Bool
  initClamp : ∀ {σ : Ty pqAtomicSig}, Comp pqAtomicOps F.I [F.X] (.prod .unit σ) →
    Comp pqAtomicOps F.I [F.X] (.prod .unit σ)
  canonC : ∀ {Γ t}, Comp pqAtomicOps F.I Γ t → Comp pqAtomicOps F.I Γ t
  opsSplit : ∀ {S : Setup} {σ : Ty pqAtomicSig}
    (initC : Comp pqAtomicOps AI.toIface [F.X] (.prod .unit σ))
    (handleC : Comp pqAtomicOps AI.toIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (finishC : Comp pqAtomicOps AI.toIface [σ, .bool] .bool),
    redOpsB pqAuthMFOpB ({ σ := σ, init := hAI ▸ initC, handle := hAI ▸ handleC, finish := hAI ▸ finishC } :
      CostedReduction pqAtomicOps F.I (authSpec S) (authCodec S) F.X .unit .bool .bool) = true →
    CompOps (fun o => pqAuthMFOpB o = true) (canonC (initClamp (hAI ▸ initC))) ∧
    CompOps (fun o => pqAuthMFOpB o = true) (canonC (hAI ▸ handleC)) ∧
    CompOps (fun o => pqAuthMFOpB o = true) (canonC (hAI ▸ finishC))
  initTrans : ∀ {S : Setup} {σ : Ty pqAtomicSig} {b w n} {P : (Ty.prod .unit σ).denote → Prop}
    (hs : UnboundedAuthSide S b w n) (initC : Comp pqAtomicOps AI.toIface [F.X] (.prod .unit σ))
    (_hOps : CompOps (fun o => pqAuthMFOpB o = true) (canonC (initClamp (hAI ▸ initC))))
    (_hInR : compQPred tagInRange (initClamp (hAI ▸ initC)) = true)
    (x : F.X.denote) (_hx : (F.cIn.encode x).length ≤ authNIO n)
    (_hDom : CompOkAt AI.toIface w rawAns domQ (siteD w) initC (.cons (inMap x) .nil)
      P (60000 + 700000)),
    let hw0 := pos64 hs.1.1
    let cI := reSampC (F.sampFn w hw0) (canonC (initClamp (hAI ▸ initC)))
    compFitsW w sEnc (F.Ans w hw0) cI (.cons x .nil) ∧
    (∀ v ∈ gsupp (reSampI F.I (F.sampFn w hw0)) (F.Ans w hw0) (wireEval cI (.cons x .nil)), P v) ∧
    exactX (F.Ans w hw0) (pqAuthEMF w) (F.EC w hs.1.1) cI (.cons x .nil) ≤ 1000000000
  compTrans : ∀ {S : Setup} {Γ t} {b w n} {P : t.denote → Prop} {cap : ℕ}
    (hs : UnboundedAuthSide S b w n) (c : Comp pqAtomicOps AI.toIface Γ t)
    (_hOps : CompOps (fun o => pqAuthMFOpB o = true) (canonC (hAI ▸ c)))
    (_hInR : compQPred tagInRange (hAI ▸ c) = true) (ρ : Env Γ) (_hF : EnvFitsW w sEnc ρ)
    (_hDom : CompOkAt AI.toIface w rawAns domQ (siteD w) c ρ P cap)
    (_hSh : compQFit shortAns shortQ c ρ),
    let hw0 := pos64 hs.1.1
    letI := F.hDomC
    letI := F.hPairC
    let ws := F.B_ws.reSamp (F.sampFn w hw0)
    letI := ws.domCodec
    letI := ws.pairCodec
    let cR := reSampC (F.sampFn w hw0) (canonC (hAI ▸ c))
    compFitsW w sEnc (F.Ans w hw0) cR ρ ∧
    (∀ v ∈ gsupp (reSampI F.I (F.sampFn w hw0)) (F.Ans w hw0) (wireEval cR ρ), P v) ∧
    compQFit (F.Ans w hw0) F.Dom217 cR ρ ∧
    compQFit (fun g x y => ShortAnsAt (wireSpec (reSampI F.I (F.sampFn w hw0)))
        (F.ansBud ∘ ws.wireIso.toQ) ⟨g, x⟩ y ∧ F.Ans w hw0 g x y) F.ShortDom cR ρ ∧
    exactX (F.Ans w hw0) (pqAuthEMF w) (F.EC w hs.1.1) cR ρ ≤ cap
  honInitTrans : ∀ {S : Setup} {σ : Ty pqAtomicSig} {b w n} {P : σ.denote → Prop}
    (hs : UnboundedAuthSide S b w n) (initC : Comp pqAtomicOps AI.toIface [F.X] (.prod .unit σ))
    (_hInR : compQPred tagInRange (initClamp (hAI ▸ initC)) = true)
    (x : F.X.denote) (_hHon : F.InHon x)
    (_hDom : ∃ cap, CompOkAt AI.toIface w honAns (fun _ _ => True) (honSiteD w)
      initC (.cons (inMap x) .nil) (fun (p : (Ty.prod .unit σ).denote) => P p.2) cap),
    let hw0 := pos64 hs.1.1
    ∀ v ∈ gsupp (reSampI F.I (F.sampFn w hw0)) F.HonAnsR
      (wireEval (reSampC (F.sampFn w hw0) (canonC (initClamp (hAI ▸ initC)))) (.cons x .nil)), P v.2
  honStepTrans : ∀ {S : Setup} {σ : Ty pqAtomicSig} {b w n}
    {P : (Ty.prod (authCodec S).R σ).denote → Prop}
    (hs : UnboundedAuthSide S b w n)
    (handleC : Comp pqAtomicOps AI.toIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (_hInR : compQPred tagInRange (hAI ▸ handleC) = true) (ρ : Env [σ, (authCodec S).Q])
    (_hStep : ∀ v ∈ gsupp AI.toIface honAns (wireEval handleC ρ), P v),
    let hw0 := pos64 hs.1.1
    ∀ v ∈ gsupp (reSampI F.I (F.sampFn w hw0)) F.HonAnsR
      (wireEval (reSampC (F.sampFn w hw0) (canonC (hAI ▸ handleC))) ρ), P v

private theorem PrfMode.certDom1 {F : M5PrfFlavor} (m : PrfMode F) {w M N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w M N0 Fu) (hM : M ≤ 116508)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps m.AI.toIface Γ t}
    {outS : RShp t} {c0 c1 c2 c3 : ℕ}
    (hE : checkWp1 outS c0 c1 c2 c3 (evalCompR m.AI.toIface m.hooksDom true ts ε c) = true)
    (hCaps : CapsOk Fu (compLoopCaps m.AI.toIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk m.AI.toIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {P : t.denote → Prop} {cap : ℕ}
    (hP : ∀ y, AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) y → P y)
    (hCap : c0 + c1 * Fu.K_on + c2 * Fu.K_ro + c3 * (2 * bits Fu.K_cap + 2) ≤ cap) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) c ρ P cap :=
  compOkAt_of_checkWp1 m.AI.toIface (m.siteD_opX w) hCtx (m.hooksDom_sound hCtx.hw192 hM)
    hE hCaps hSm hLits ρ hF hρ hP hCap

private theorem PrfMode.certHon1 {F : M5PrfFlavor} (m : PrfMode F) {w M N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w M N0 Fu)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps m.AI.toIface Γ t}
    {outS : RShp t}
    (hE : checkHon1 outS (evalCompR m.AI.toIface m.hooksHon true ts ε c) = true)
    (hCaps : CapsOk Fu (compLoopCaps m.AI.toIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk m.AI.toIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    ∃ cap, CompOkAt m.AI.toIface w m.honAns (fun _ _ => True) (m.honSiteD w) c ρ
      (fun y => AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) y) cap :=
  compOkAt_of_checkHon1 m.AI.toIface (m.honSiteD_opX w) hCtx m.hooksHon_sound
    hE hCaps hSm hLits ρ hF hρ fun _ h => h

private theorem PrfMode.mkLits {F : M5PrfFlavor} (m : PrfMode F) {N0 : ℕ} (hN : 4096 ≤ N0)
    {Γ t} {c : Comp pqAtomicOps m.AI.toIface Γ t} {cMk : Comp pqAtomicOps pqPrfMkIface Γ t}
    (hMk : m.toMk c = cMk) (hLits : compLitsLeBI pqPrfMkIface rfl 4096 cMk = true) :
    CompNatLitsOk m.AI.toIface N0 (AuthAtomicSmpOk N0) c := by
  subst hMk
  exact compNatLitsOk_of_leBI _ rfl hN _ ((m.lits_toMk c).trans hLits)

private theorem PrfMode.certMkDom1 {F : M5PrfFlavor} (m : PrfMode F) {w M N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w M N0 Fu) (hM : M ≤ 116508) (hN : 4096 ≤ N0)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps m.AI.toIface Γ t}
    {cMk : Comp pqAtomicOps pqPrfMkIface Γ t} (hMk : m.toMk c = cMk)
    {outS : RShp t} {c0 c1 c2 c3 : ℕ}
    (hE : checkWp1 outS c0 c1 c2 c3 (evalCompR pqPrfMkIface pqMkHooksDom true ts ε cMk) = true)
    (hCaps : CapsOk Fu (compLoopCaps pqPrfMkIface cMk) ts) (hSm : TagsSmall N0 ts)
    (hLits : compLitsLeBI pqPrfMkIface rfl 4096 cMk = true)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {P : t.denote → Prop} {cap : ℕ}
    (hP : ∀ y, AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) y → P y)
    (hCap : c0 + c1 * Fu.K_on + c2 * Fu.K_ro + c3 * (2 * bits Fu.K_cap + 2) ≤ cap) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) c ρ P cap := by
  subst hMk
  exact compOkAt_of_checkWp1 m.AI.toIface (m.siteD_opX w) hCtx (m.pullDom_sound hCtx.hw192 hM)
    ((m.eval_toMk _ _ _ _).symm ▸ hE) ((m.caps_toMk _).symm ▸ hCaps) hSm
    (m.mkLits hN rfl hLits) ρ hF hρ hP hCap

private theorem PrfMode.certMkDom2 {F : M5PrfFlavor} (m : PrfMode F) {w M N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w M N0 Fu) (hM : M ≤ 116508) (hN : 4096 ≤ N0)
    {Γ t1 t2} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps m.AI.toIface Γ (.prod t1 t2)}
    {cMk : Comp pqAtomicOps pqPrfMkIface Γ (.prod t1 t2)} (hMk : m.toMk c = cMk)
    {out1 : RShp t1} {out2 : RShp t2} {c0 c1 c2 c3 : ℕ}
    (hE : checkWp2 out1 out2 c0 c1 c2 c3 (evalCompR pqPrfMkIface pqMkHooksDom true ts ε cMk) = true)
    (hCaps : CapsOk Fu (compLoopCaps pqPrfMkIface cMk) ts) (hSm : TagsSmall N0 ts)
    (hLits : compLitsLeBI pqPrfMkIface rfl 4096 cMk = true)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {cap : ℕ} (hCap : c0 + c1 * Fu.K_on + c2 * Fu.K_ro + c3 * (2 * bits Fu.K_cap + 2) ≤ cap) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) c ρ
      (fun y => AbsVal.Sat pqBaseAbs w t1 (RShp.toAbsVal M 0 N0 t1 out1) y.1 ∧
        AbsVal.Sat pqBaseAbs w t2 (RShp.toAbsVal M 0 N0 t2 out2) y.2) cap := by
  subst hMk
  exact compOkAt_of_checkWp2 m.AI.toIface (m.siteD_opX w) hCtx (m.pullDom_sound hCtx.hw192 hM)
    ((m.eval_toMk _ _ _ _).symm ▸ hE) ((m.caps_toMk _).symm ▸ hCaps) hSm
    (m.mkLits hN rfl hLits) ρ hF hρ (fun _ h1 h2 => ⟨h1, h2⟩) hCap

private theorem PrfMode.certMkShort {F : M5PrfFlavor} (m : PrfMode F) {w M N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w M N0 Fu) (hM : M ≤ 116508) (hN : 4096 ≤ N0)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps m.AI.toIface Γ t}
    {cMk : Comp pqAtomicOps pqPrfMkIface Γ t} (hMk : m.toMk c = cMk)
    (hE : checkShort (evalCompR pqPrfMkIface pqMkHooksShort true ts ε cMk) = true)
    (hCaps : CapsOk Fu (compLoopCaps pqPrfMkIface cMk) ts) (hSm : TagsSmall N0 ts)
    (hLits : compLitsLeBI pqPrfMkIface rfl 4096 cMk = true)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    compQFit m.shortAns m.shortQ c ρ := by
  subst hMk
  exact (compOkAt_of_checkShort m.AI.toIface (m.honSiteD_opX w) hCtx (m.pullShort_sound hM)
    ((m.eval_toMk _ _ _ _).symm ▸ hE) ((m.caps_toMk _).symm ▸ hCaps) hSm
    (m.mkLits hN rfl hLits) ρ hF hρ).choose_spec.2.2.1

private theorem PrfMode.certMkHon2 {F : M5PrfFlavor} (m : PrfMode F) {w M N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w M N0 Fu) (hN : 4096 ≤ N0)
    {Γ t1 t2} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps m.AI.toIface Γ (.prod t1 t2)}
    {cMk : Comp pqAtomicOps pqPrfMkIface Γ (.prod t1 t2)} (hMk : m.toMk c = cMk)
    {out1 : RShp t1} {out2 : RShp t2}
    (hE : checkHon2 out1 out2 (evalCompR pqPrfMkIface pqMkHooksHonest true ts ε cMk) = true)
    (hCaps : CapsOk Fu (compLoopCaps pqPrfMkIface cMk) ts) (hSm : TagsSmall N0 ts)
    (hLits : compLitsLeBI pqPrfMkIface rfl 4096 cMk = true)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    ∃ cap, CompOkAt m.AI.toIface w m.honAns (fun _ _ => True) (m.honSiteD w) c ρ
      (fun y => AbsVal.Sat pqBaseAbs w t1 (RShp.toAbsVal M 0 N0 t1 out1) y.1 ∧
        AbsVal.Sat pqBaseAbs w t2 (RShp.toAbsVal M 0 N0 t2 out2) y.2) cap := by
  subst hMk
  exact compOkAt_of_checkHon2 m.AI.toIface (m.honSiteD_opX w) hCtx m.pullHon_sound
    ((m.eval_toMk _ _ _ _).symm ▸ hE) ((m.caps_toMk _).symm ▸ hCaps) hSm
    (m.mkLits hN rfl hLits) ρ hF hρ fun _ h1 h2 => ⟨h1, h2⟩

private theorem var_get_3 {S₀ : Sig} {a b c : Ty S₀} {Γ Δ : List (Ty S₀)}
    {ξ : ∀ {u}, Var (a :: b :: c :: Γ) u → Var Δ u} {ρ₁ : Env Δ}
    {x : a.denote} {y : b.denote} {z : c.denote} {ρ₂ : Env Γ}
    (h0 : ρ₁.get (ξ .zero) = x) (h1 : ρ₁.get (ξ (.succ .zero)) = y)
    (h2 : ρ₁.get (ξ (.succ (.succ .zero))) = z)
    (h3 : ∀ {u} (v : Var Γ u), ρ₁.get (ξ (.succ (.succ (.succ v)))) = ρ₂.get v) :
    ∀ {u} (v : Var (a :: b :: c :: Γ) u), ρ₁.get (ξ v) = (Env.cons x (.cons y (.cons z ρ₂))).get v
  | _, .zero => h0
  | _, .succ .zero => h1
  | _, .succ (.succ .zero) => h2
  | _, .succ (.succ (.succ v)) => h3 v

private theorem compQFit_shadowBindC_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ)
    (hPre : compQFit A Q pre (.cons av (.cons sR (.cons sH ρ))))
    (hPost : ∀ z, compQFit A Q post (.cons z (.cons av (.cons sR ρ)))) :
    compQFit A Q (shadowBindC pre post) (.cons av (.cons (t := .prod σR sh) (sR, sH) ρ)) := by
  unfold shadowBindC
  refine ⟨trivial, fun _ h1 => ⟨trivial, fun _ h2 => ?_⟩⟩
  cases mem_gsupp_pure h1
  cases mem_gsupp_pure h2
  refine ⟨compQFit_compRename_eq _
      (pullEnv_of_get _ _ (.cons av (.cons sR (.cons sH ρ)))
        fun {_} v => var_get_3 rfl rfl rfl (fun _ => rfl) v) hPre,
    fun z _ => ⟨⟨trivial, fun _ ht1 => ?_⟩, fun _ _ => trivial⟩⟩
  cases mem_gsupp_pure ht1
  exact compQFit_compRename_eq _
    (pullEnv_of_get _ _ (.cons z.1 (.cons av (.cons sR ρ)))
      fun {_} v => var_get_3 rfl rfl rfl (fun _ => rfl) v)
    (hPost z.1)

private theorem compQFit_shadowArmC_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ)
    (hArm : compQFit A Q arm (.cons av (.cons sR ρ))) :
    compQFit A Q (shadowArmC (sh := sh) arm) (.cons av (.cons (t := .prod σR sh) (sR, sH) ρ)) := by
  unfold shadowArmC
  refine ⟨trivial, fun _ h1 => ⟨?_, fun _ _ => trivial⟩⟩
  cases mem_gsupp_pure h1
  exact compQFit_compRename_eq _
    (pullEnv_of_get _ _ (.cons av (.cons sR ρ)) fun _ v => by
      cases v with
      | zero => rfl
      | succ v =>
          cases v
          all_goals rfl) hArm

private theorem compQFit_shadowFstC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps I (σR :: Γ) r)
    (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ)
    (hC : compQFit A Q c (.cons sR ρ)) :
    compQFit A Q (shadowFstC (sh := sh) c) (.cons (t := .prod σR sh) (sR, sH) ρ) := by
  unfold shadowFstC
  refine ⟨trivial, fun _ h1 => ?_⟩
  cases mem_gsupp_pure h1
  exact compQFit_compRename_eq _
    (pullEnv_of_get _ _ (.cons sR ρ) fun _ v => by
      cases v
      all_goals rfl) hC

private theorem compQFit_liftM5Comp1_gen {ι : Type} {T : OracleSpec ι}
    {I : AtomicIface T}
    {J : Iface pqSig T}
    (tl : TagLift J I)
    {A : AnsPred I.toIface} {Q : ∀ g : I.toIface.Tag, (I.toIface.dom g).denote → Prop}
    {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps J [a] b) (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    (hQ : compQFit A Q (mapComp tl c) (.cons (e.eval ρ) .nil)) :
    compQFit A Q (liftM5Comp1 tl c e) ρ := by
  unfold liftM5Comp1
  refine ⟨trivial, fun _ hx => ?_⟩
  cases mem_gsupp_pure hx
  exact compQFit_compRename_eq
    (fun {u} (v : Var [embedTy a] u) =>
      match v with
      | .zero => .zero)
    (pullEnv_of_get _ _ (.cons (e.eval ρ) .nil) fun _ v => by
      cases v with
      | zero => rfl
      | succ u => nomatch u) hQ

private theorem envReindex_eq {S₀ : Sig} :
    ∀ {Γ Δ : List (Ty S₀)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ₁ : Env Δ) (ρ₂ : Env Γ),
      (∀ {a} (v : Var Γ a), ρ₁.get (ξ v) = ρ₂.get v) → envReindex ξ ρ₁ = ρ₂
  | [], _, _, _, .nil, _ => rfl
  | _ :: _, _, ξ, ρ₁, .cons _ ρ₂, h =>
      congrArg₂ Env.cons (h .zero) (envReindex_eq (fun v => ξ (.succ v)) ρ₁ ρ₂ fun v => h (.succ v))

private theorem gsupp_shadowBindC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ)
    {v : r.denote × (σR.denote × sh.denote)}
    (hv : v ∈ gsupp I A (wireEval (shadowBindC pre post) (.cons av (.cons (sR, sH) ρ)))) :
    ∃ tv : t.denote × sh.denote,
      tv ∈ gsupp I A (wireEval pre (.cons av (.cons sR (.cons sH ρ)))) ∧
      (v.1, v.2.1) ∈ gsupp I A (wireEval post (.cons tv.1 (.cons av (.cons sR ρ)))) ∧
      v.2.2 = tv.2 := by
  unfold shadowBindC at hv
  have hv := gsupp_let_elim (gsupp_let_elim hv)
  obtain ⟨tv, htv, hv⟩ := mem_gsupp_bind hv
  rw [wireEval_compRename, envReindex_eq _ _ (.cons av (.cons sR (.cons sH ρ)))
    (var_get_3 rfl rfl rfl fun _ => rfl)] at htv
  obtain ⟨⟨p1, p2⟩, hp, hv⟩ := mem_gsupp_bind hv
  have hvEq := mem_gsupp_pure hv
  simp only [Expr.eval, Env.get] at hvEq
  have hp := gsupp_let_elim hp
  rw [wireEval_compRename, envReindex_eq _ _ (.cons tv.1 (.cons av (.cons sR ρ)))
    (var_get_3 rfl rfl rfl fun _ => rfl)] at hp
  subst hvEq
  exact ⟨tv, htv, hp, rfl⟩

private theorem gsupp_liftM5Comp1 {ι : Type} {T : OracleSpec ι} {I : AtomicIface T}
    {J : Iface pqSig T} (tl : TagLift J I) {A : AnsPred I.toIface} {a b : PT}
    {Γ : List (Ty pqAtomicSig)} (c : Comp pqxdhOps J [a] b) (e : Expr pqAtomicOps Γ (embedTy a))
    (ρ : Env Γ) {v : (embedTy b).denote}
    (hv : v ∈ gsupp I.toIface A (wireEval (liftM5Comp1 tl c e) ρ)) :
    v ∈ gsupp I.toIface A (wireEval (mapComp tl c) (.cons (e.eval ρ) .nil)) := by
  unfold liftM5Comp1 at hv
  have hv := gsupp_let_elim hv
  rwa [wireEval_compRename] at hv

set_option linter.style.haveILetI false in
private noncomputable def ckMode : PrfMode ckFlavor where
  AI := aiAuthPrim
  hAI := rfl
  rawAns := pqPrimRawAns
  domQ := fun g x => AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ AuthPTagDomSmall g x
  siteD := pqPrimRawSiteDPlus
  shortAns := pqPrimShortRawAns
  shortQ := AuShortPTag
  honAns := HonestPrimAnsR
  honSiteD := pqPrimHonestSiteD
  hooksDom := pqPrimHooksDom
  hooksHon := pqPrimHooksHonest
  hooksDom_sound := pqPrimHooksDom_sound_plus
  hooksHon_sound := pqPrimHooksHonest_sound
  pullHooks := chalToPrimHooks msgKeyPrfOracle
  pullDom_sound := chalToPrim_pqMkHooksDom_sound_plus
  pullShort_sound := chalToPrim_pqMkHooksShort_sound
  pullHon_sound := chalToPrim_pqMkHooksHonest_eq.symm ▸ pqPrimHooksHonest_sound
  toMk := embedPrim msgKeyPrfOracle
  eval_toMk H ts ε c := (evalCompR_embedPrim msgKeyPrfOracle H true ts ε c).symm
  caps_toMk c := (compLoopCaps_embedPrim c).symm
  lits_toMk c := (compLitsLeBI_embedPrim c).symm
  siteD_opX _ := rfl
  honSiteD_opX _ := rfl
  liftPrim1 c e := liftM5Comp1 tlAuthPrim c e
  rawLiftPrim1 c := rawPrimLift1 c
  toMk_rawLiftPrim1 _ := rfl
  liftPrim1_ok c e ρ hF hfe hwe hc := compOkAt_liftM5Comp1_raw tlAuthPrim c e ρ hF hfe hwe hc
  liftPrim1_qfit c e ρ hQ := compQFit_liftM5Comp1_gen tlAuthPrim c e ρ hQ
  liftPrim1_gsupp c e ρ hv := gsupp_liftM5Comp1 tlAuthPrim c e ρ hv
  toMk_syncBody _ := by krfl
  toMk_roStepBody _ := by krfl
  toMk_roRootStepBody _ := by krfl
  inShp := (b32, b32)
  inShp_caps := by krfl
  inMap x := (x.1.take 32, x.2.take 32)
  inMap_sat := ck_pbPair32_take_sat
  tagInRange := authPTagInRangeB tightWidths
  initClamp := clampPhase1
  canonC := canonAuthPrimC tightWidths
  opsSplit initC handleC finishC hOps := by
    dsimp only [ckFlavor] at hOps ⊢
    rw [← redOpsB_pqAuthMFOpB_clampIn1, ← redOpsB_canonAuthPrimR_pqAuthMFOpB tightWidths] at hOps
    simp only [redOpsB, Bool.and_eq_true] at hOps
    exact ⟨compOps_of_compOpsB _ _ hOps.1, compOps_of_compOpsB _ _ hOps.2.1,
      compOps_of_compOpsB _ _ hOps.2.2⟩
  initTrans hs initC hOps hInR x hx hDom := by
    have hlen := ck_inLen_le hs x hx
    have hT := compOkAt_reSamp_transport (pos64 hs.1.1) _ hOps
      (compOkAt_canonAuthPrimC_dom hs.1.1 hs.1.2 (Q := AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        authDomShort_canon (clampPhase1 initC) hInR
        (ck_pbPair32_fits hs.1.1 x hlen.1 hlen.2)
        (compOkAt_clampPhase1_pbPair32 hs.1.1 hs.1.2 rfl initC x hlen.1 hlen.2 hDom))
    exact ⟨hT.1, hT.2.1, hT.2.2.2.trans (by omega)⟩
  compTrans {_ _ _ _ w _ _ _} hs c hOps hInR ρ hF hDom hSh := by
    have hT := compOkAt_reSamp_transport (pos64 hs.1.1) _ hOps
      (compOkAt_canonAuthPrimC_dom hs.1.1 hs.1.2 (Q := AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        authDomShort_canon c hInR hF hDom)
    exact ⟨hT.1, hT.2.1, hT.2.2.1, compQFit_short_to_wire (kiPrWS w (pos64 hs.1.1)) pqPrimAnsBudget
      (auCkAns w (pos64 hs.1.1)) AuCkShortDom pqAuthPrimAnsBridge.ansFwd pqAuthPrimAnsBridge.back_fwd _ _
      (compQFit_canonAuthPrimC_reSamp_auShort (pos64 hs.1.1) _ hInR hSh), hT.2.2.2⟩
  honInitTrans hs initC hInR x hHon hDom := by
    refine gsupp_canonAuthPrimC_reSamp_honest (pos64 hs.1.1) _ hInR ?_
    obtain ⟨_, hSh⟩ := hDom
    exact (compOkAt_clampPhase1_pbPair32 hs.1.1 hs.1.2 rfl initC x
      (hHon.1.trans (by decide)) (hHon.2.trans (by decide)) hSh).2.1
  honStepTrans hs _ hInR _ hStep := gsupp_canonAuthPrimC_reSamp_honest (pos64 hs.1.1) _ hInR hStep

set_option linter.style.haveILetI false in
private noncomputable def mkMode : PrfMode mkFlavor where
  AI := aiPrfMk
  hAI := rfl
  rawAns := pqMkRawAns
  domQ := fun g x => AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ PrfMkDomSmall g x
  siteD := pqMkRawSiteDPlus
  shortAns := pqMkShortRawAns
  shortQ := AuMkShortDom
  honAns := HonestMkAnsR
  honSiteD := pqMkHonestSiteD
  hooksDom := pqMkHooksDom
  hooksHon := pqMkHooksHonest
  hooksDom_sound := pqMkHooksDom_sound_plus
  hooksHon_sound := pqMkHooksHonest_sound
  pullHooks := id
  pullDom_sound := pqMkHooksDom_sound_plus
  pullShort_sound := pqMkHooksShort_sound
  pullHon_sound := pqMkHooksHonest_sound
  toMk := id
  eval_toMk _ _ _ _ := rfl
  caps_toMk _ := rfl
  lits_toMk _ := rfl
  siteD_opX _ := rfl
  honSiteD_opX _ := rfl
  liftPrim1 c e := liftM5PrimChal1 tlPrfMk c e
  rawLiftPrim1 c := rawMkPrimLift1 c
  toMk_rawLiftPrim1 _ := rfl
  liftPrim1_ok c e ρ hF hfe hwe hc := by
    unfold liftM5PrimChal1
    refine compOkAt_liftM5Comp1_raw tlPrfMk (liftPrimComp c) e ρ hF hfe hwe ?_
    rw [mapComp_tlPrfMk_liftPrimComp]
    exact hc
  liftPrim1_qfit c e ρ hQ := by
    unfold liftM5PrimChal1
    refine compQFit_liftM5Comp1_gen tlPrfMk (liftPrimComp c) e ρ ?_
    rw [mapComp_tlPrfMk_liftPrimComp]
    exact hQ
  liftPrim1_gsupp c e ρ hv := by
    unfold liftM5PrimChal1 at hv
    have hv := gsupp_liftM5Comp1 tlPrfMk (liftPrimComp c) e ρ hv
    rwa [mapComp_tlPrfMk_liftPrimComp] at hv
  toMk_syncBody _ := rfl
  toMk_roStepBody _ := rfl
  toMk_roRootStepBody _ := rfl
  inShp := ()
  inShp_caps := rfl
  inMap u := u
  inMap_sat _ := trivial
  tagInRange := prfMkTagInRangeB tightWidths
  initClamp c := c
  canonC := canonPrfMkC tightWidths
  opsSplit initC handleC finishC hOps := by
    simp only [redOpsB, Bool.and_eq_true] at hOps
    exact ⟨compOps_of_compOpsB _ _
        ((canonPrfMkC_pqAuthMFOpB tightWidths initC).trans hOps.1),
      compOps_of_compOpsB _ _
        ((canonPrfMkC_pqAuthMFOpB tightWidths handleC).trans hOps.2.1),
      compOps_of_compOpsB _ _
        ((canonPrfMkC_pqAuthMFOpB tightWidths finishC).trans hOps.2.2)⟩
  initTrans hs initC hOps hInR u _ hDom := by
    have hT := compOkAt_reSampMk_transport (ge6_of_ge64 hs.1.1) _ hOps
      (compOkAt_canonPrfMkC_dom hs.1.1 hs.1.2 (Q := AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        authDomShort_canon (fun _ _ _ => trivial) initC hInR
        (ρ := .cons (t := .unit) u .nil) ⟨trivial, trivial⟩ hDom)
    exact ⟨hT.1, hT.2.1, hT.2.2.2.trans (by omega)⟩
  compTrans {_ _ _ _ w _ _ _} hs c hOps hInR ρ hF hDom hSh := by
    have hT := compOkAt_reSampMk_transport (ge6_of_ge64 hs.1.1) _ hOps
      (compOkAt_canonPrfMkC_dom hs.1.1 hs.1.2 (Q := AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        authDomShort_canon (fun _ _ _ => trivial) c hInR hF hDom)
    exact ⟨hT.1, hT.2.1, hT.2.2.1, compQFit_short_to_wire (auMkWS w (ge6_of_ge64 hs.1.1)) pqChalAnsBudget
      (auMkAns w (pos64 hs.1.1)) AuMkShortDom pqPrfMkAnsBridge.ansFwd pqPrfMkAnsBridge.back_fwd _ _
      (compQFit_canonPrfMkC_reSamp_short (pos64 hs.1.1) _ hInR hSh), hT.2.2.2⟩
  honInitTrans hs _ hInR _ _ hDom := by
    refine gsupp_canonPrfMkC_reSamp_honest (pos64 hs.1.1) _ hInR ?_
    obtain ⟨_, hSh⟩ := hDom
    exact hSh.2.1
  honStepTrans hs _ hInR _ hStep := gsupp_canonPrfMkC_reSamp_honest (pos64 hs.1.1) _ hInR hStep

private theorem emptyRoBothAvl_ok {w M N0 : ℕ} {Fu : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 Fu) (hM : M ≤ 116508) (hN : 4096 ≤ N0)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    exprFitsW w sEnc (emptyRoBothAvlE (Γ := Γ)) ρ ∧
    AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW n0N))
      (emptyRoBothAvlE.eval ρ) ∧
    exprWork (pqAuthEMF w).opX
      (emptyRoBothAvlE (Γ := Γ)) ρ ≤ 700000 := by
  have hEmp := mkMode.certMkDom1 hCtx hM hN rfl eval_emptyRoBothAvl_dom trivial trivial
    lits_emptyRoBothAvl .nil trivial trivial (fun _ h => h) (cap := 700000) (work0_le le_rfl)
  exact ⟨hEmp.1, hEmp.2.1 _ (mem_gsupp_pure_self _ _), hEmp.2.2.2⟩

private theorem syncBody_noQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} (cap : ℕ) :
    compQPred (fun _ => false) (syncBodyC (I := I) cap) = true := by
  rw [compQPred_eq_fast I (fun _ => rfl)]
  krfl

private abbrev syncRespGenC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {stTy : Ty pqAtomicSig} (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (getMstE : Expr pqAtomicOps (.prod (.prod authRespAtomicTy stTy) roBothAvlTy :: Γ) authM5AtomicTy)
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy stTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    Comp pqAtomicOps I Γ (.prod authRespAtomicTy (.prod stTy roBothAvlTy)) :=
  .bind (.ret (.pair rsE roBothE))
    (.bind (syncRoBothC cap (m5RoCacheE getMstE) (m5RootRoCacheE getMstE) (.snd .v0))
      (.ret (.pair (.fst (.fst .v1)) (.pair (.snd (.fst .v1)) .v0))))

private theorem compOkAt_syncResp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w M N0 kCap cap : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {stTy : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (getMstE : Expr pqAtomicOps (.prod (.prod authRespAtomicTy stTy) roBothAvlTy :: Γ) authM5AtomicTy)
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy stTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy)
    (hFrs : exprFitsW w sEnc rsE ρ) (hFavl : exprFitsW w sEnc roBothE ρ)
    (hWrs : exprWork W.f rsE ρ = 0) (hWavl : exprWork W.f roBothE ρ = 0)
    (hFget : exprFitsW w sEnc getMstE (.cons (rsE.eval ρ, roBothE.eval ρ) ρ))
    (hWget : exprWork W.f getMstE (.cons (rsE.eval ρ, roBothE.eval ρ) ρ) = 0)
    (hRo1 : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (nNext, (bMaxM, (b32, (b32, b32)))))
      (getMstE.eval (.cons (rsE.eval ρ, roBothE.eval ρ) ρ)).1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hRo2 : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (nNext, ((bMaxM, bMaxM), (b32, b32))))
      (getMstE.eval (.cons (rsE.eval ρ, roBothE.eval ρ) ρ)).1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hAvl : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (roBothAvlShpW n0N)) (roBothE.eval ρ))
    (hBody : ∀ z : SyncInTy.denote, ValFitsW w sEnc SyncInTy z →
      AbsVal.Sat pqBaseAbs w SyncInTy (RShp.toAbsVal M 0 N0 SyncInTy
        ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N))) z →
      CompOkAt I w A Q W (syncBodyC (I := I) kCap) (.cons z .nil)
        (fun rb => AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (roBothAvlShpW nNext)) rb) cap) :
    CompOkAt I w A Q W (syncRespGenC (I := I) kCap getMstE rsE roBothE) ρ
      (fun p => p.1 = (rsE.eval ρ).1 ∧ p.2.1 = (rsE.eval ρ).2 ∧
        AbsVal.Sat pqBaseAbs w roBothAvlTy
          (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW nNext)) p.2.2) cap := by
  have hPairW : exprWork W.f (.pair rsE roBothE) ρ = 0 := by
    dsimp only [exprWork]
    rw [hWrs, hWavl]
  refine compOkAt_mono (cap := 0 + (cap + 0)) ?_ (fun _ h => h) (by
    rw [Nat.zero_add, Nat.add_zero])
  refine compOkAt_bind hF
    (compOkAt_ret (P := fun v => v = (rsE.eval ρ, roBothE.eval ρ)) ⟨hFrs, hFavl⟩ rfl hPairW.le)
    fun _ hfp hp => by
      subst hp
      let ρS : Env (.prod (.prod authRespAtomicTy stTy) roBothAvlTy :: Γ) :=
        .cons (rsE.eval ρ, roBothE.eval ρ) ρ
      have hW1 : exprWork W.f (m5RoCacheE getMstE) ρS = 0 := (Nat.add_zero _).trans hWget
      have hW2 : exprWork W.f (m5RootRoCacheE getMstE) ρS = 0 := (Nat.add_zero _).trans hWget
      refine compOkAt_bind ⟨hfp, hF⟩
        (compOkAt_syncRoBoth hBody ρS ⟨hfp, hF⟩ (m5RoCacheE getMstE) (m5RootRoCacheE getMstE) (.snd .v0)
          ⟨hFget, trivial⟩ ⟨hFget, trivial⟩ trivial hW1 hW2 rfl hRo1 hRo2 hAvl)
        fun _ _ hrb => compOkAt_ret ⟨trivial, trivial, trivial⟩ ⟨rfl, rfl, hrb⟩ (by rfl)

private theorem syncBody_dom {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {w N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w 0 N0 Fu) (hN : 4096 ≤ N0)
    (z : SyncInTy.denote) (hfz : ValFitsW w sEnc SyncInTy z)
    (hz : AbsVal.Sat pqBaseAbs w SyncInTy (RShp.toAbsVal 0 0 N0 SyncInTy
      ((nNext, (bMaxM, (b32, (b32, b32)))),
        ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N))) z) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (syncBodyC (I := m.AI.toIface) Fu.K_cap)
      (.cons z .nil)
      (fun rb => AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal 0 0 N0 _ (roBothAvlShpW nNext)) rb)
      (1000000 + 25000000 * (2 * bits Fu.K_cap + 2)) :=
  let hB := coreRoBundle_ok S Fu
  m.certMkDom1 hCtx (Nat.zero_le _) hN (m.toMk_syncBody _) hB.syncDom hB.syncCaps
    (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) true).2.2.2.2.2.1 hB.syncLits
    (.cons z .nil) ⟨hfz, trivial⟩ ⟨hz, trivial⟩ (fun _ h => h) (by
      simp only [Nat.zero_mul, Nat.add_zero]
      exact le_rfl)

private theorem syncBody_hon {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {w M N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w M N0 Fu) (hN : 4096 ≤ N0)
    (z : SyncInTy.denote) (hfz : ValFitsW w sEnc SyncInTy z)
    (hz : AbsVal.Sat pqBaseAbs w SyncInTy (RShp.toAbsVal M 0 N0 SyncInTy
      ((nNext, (bMaxM, (b32, (b32, b32)))),
        ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N))) z) :
    CompOkAt m.AI.toIface w m.honAns (fun _ _ => True) (m.honSiteD w)
      (syncBodyC (I := m.AI.toIface) Fu.K_cap) (.cons z .nil)
      (fun rb => AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (roBothAvlShpW nNext)) rb)
      (1000000 + 25000000 * (2 * bits Fu.K_cap + 2)) :=
  let hB := coreRoBundle_ok S Fu
  have hMk := m.toMk_syncBody Fu.K_cap
  compOkAt_of_checkWp1 m.AI.toIface (m.honSiteD_opX w) hCtx m.pullHon_sound
    (ε := .cons (t := SyncInTy) ((nNext, (bMaxM, (b32, (b32, b32)))),
      ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
    ((m.eval_toMk _ _ _ _).symm ▸ (hMk.symm ▸ hB.syncHon))
    ((m.caps_toMk _).symm ▸ (hMk.symm ▸ hB.syncCaps))
    (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) true).2.2.2.2.2.1
    (m.mkLits hN hMk hB.syncLits) (.cons z .nil) ⟨hfz, trivial⟩ ⟨hz, trivial⟩ (fun _ h => h) (by
      simp only [Nat.zero_mul, Nat.add_zero]
      exact le_rfl)

private theorem compQFit_syncResp_noQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {stTy : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)} (cap : ℕ)
    (getMstE : Expr pqAtomicOps (.prod (.prod authRespAtomicTy stTy) roBothAvlTy :: Γ) authM5AtomicTy)
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy stTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ) :
    compQFit A Q (syncRespGenC (I := I) cap getMstE rsE roBothE) ρ :=
  ⟨trivial, fun _ _ => ⟨compQFit_syncRoBoth (I := I) _ (syncBody_noQ _) _ _ _ _, fun _ _ => trivial⟩⟩

private theorem sat_r4_tail {w M N0 : ℕ} {t1 t2 t3 t4 : Ty pqAtomicSig}
    {a1 : RShp t1} {a2 : RShp t2} {a3 : RShp t3} {a4 : RShp t4}
    {x : (Ty.prod t1 (.prod t2 (.prod t3 t4))).denote}
    (h : AbsVal.Sat pqBaseAbs w (Ty.prod t1 (.prod t2 (.prod t3 t4)))
      (RShp.toAbsVal M 0 N0 (Ty.prod t1 (.prod t2 (.prod t3 t4))) (a1, (a2, (a3, a4)))) x) :
    AbsVal.Sat pqBaseAbs w t4 (RShp.toAbsVal M 0 N0 t4 a4) x.2.2.2 :=
  h.2.2.2

private theorem sat_r4_upd {w M N0 : ℕ} {t1 t2 t3 t4 : Ty pqAtomicSig}
    {a1 : RShp t1} {a2 : RShp t2} {a3 : RShp t3} {a4 : RShp t4}
    {x : (Ty.prod t1 (.prod t2 (.prod t3 t4))).denote} {y4 : t4.denote}
    (h : AbsVal.Sat pqBaseAbs w (Ty.prod t1 (.prod t2 (.prod t3 t4)))
      (RShp.toAbsVal M 0 N0 (Ty.prod t1 (.prod t2 (.prod t3 t4))) (a1, (a2, (a3, a4)))) x)
    (hy : AbsVal.Sat pqBaseAbs w t4 (RShp.toAbsVal M 0 N0 t4 a4) y4) :
    AbsVal.Sat pqBaseAbs w (Ty.prod t1 (.prod t2 (.prod t3 t4)))
      (RShp.toAbsVal M 0 N0 (Ty.prod t1 (.prod t2 (.prod t3 t4))) (a1, (a2, (a3, a4))))
      (x.1, (x.2.1, (x.2.2.1, y4))) :=
  ⟨h.1, h.2.1, h.2.2.1, hy⟩

private theorem liftExpr2_eval_v01 {a b c : PT} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c) (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr2 e arg0 arg1).eval ρ =
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr2 e
        (.v1 : Expr pqAtomicOps [embedTy b, embedTy a] (embedTy a))
        (.v0 : Expr pqAtomicOps [embedTy b, embedTy a] (embedTy b))).eval
        (.cons (arg1.eval ρ) (.cons (arg0.eval ρ) .nil)) := by
  simp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr2,
    Expr.eval, Expr.v0, Expr.v1, Env.get, Computational.Proofs.SignalPqxdh.AtomicLift.exprRename]
  rw [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval arg0 Var.succ ρ (.cons (arg1.eval ρ) ρ) (fun _ => rfl)]
  exact (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval (mapExpr e)
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2
      (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil))
      (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) ρ))
      (fun | .zero => rfl | .succ .zero => rfl)).trans
    (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval (mapExpr e)
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2
      (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil))
      (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) (.cons (arg1.eval ρ) (.cons (arg0.eval ρ) .nil))))
      (fun | .zero => rfl | .succ .zero => rfl)).symm

private theorem m5SetRoCacheE_eval_v (mst : authM5AtomicTy.denote) (roNew : roListAtomicTy.denote) :
    (m5SetRoCacheE (.v0 : Expr pqAtomicOps [authM5AtomicTy, roListAtomicTy] _) .v1).eval (.cons mst (.cons roNew .nil)) =
    let b := mst.1.1; let u1 := b.2.2.2; let u2 := u1.2.2.2; let u3 := u2.2.2.2; let u4 := u3.2.2.2
    (((b.1, (b.2.1, (b.2.2.1, (u1.1, (u1.2.1, (u1.2.2.1, (u2.1, (u2.2.1, (u2.2.2.1,
      (u3.1, (u3.2.1, (u3.2.2.1, (u4.1, (u4.2.1, (roNew, u4.2.2.2))))))))))))))), mst.1.2), mst.2) := rfl

private theorem m5SetRootRoCacheE_eval_v (mst : authM5AtomicTy.denote) (rtNew : roRootListAtomicTy.denote) :
    (m5SetRootRoCacheE (.v0 : Expr pqAtomicOps [authM5AtomicTy, roRootListAtomicTy] _) .v1).eval (.cons mst (.cons rtNew .nil)) =
    let b := mst.1.1; let u1 := b.2.2.2; let u2 := u1.2.2.2; let u3 := u2.2.2.2; let u4 := u3.2.2.2
    (((b.1, (b.2.1, (b.2.2.1, (u1.1, (u1.2.1, (u1.2.2.1, (u2.1, (u2.2.1, (u2.2.2.1,
      (u3.1, (u3.2.1, (u3.2.2.1, (u4.1, (u4.2.1, (u4.2.2.1, (rtNew, u4.2.2.2.2)))))))))))))))), mst.1.2), mst.2) := rfl

private theorem m5SetRoCacheE_eval {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy) (ρ : Env Γ) :
    (m5SetRoCacheE mstE roE).eval ρ =
    let mst := mstE.eval ρ; let b := mst.1.1; let u1 := b.2.2.2; let u2 := u1.2.2.2; let u3 := u2.2.2.2; let u4 := u3.2.2.2
    (((b.1, (b.2.1, (b.2.2.1, (u1.1, (u1.2.1, (u1.2.2.1, (u2.1, (u2.2.1, (u2.2.2.1,
      (u3.1, (u3.2.1, (u3.2.2.1, (u4.1, (u4.2.1, (roE.eval ρ, u4.2.2.2))))))))))))))), mst.1.2), mst.2) := by
  unfold m5SetRoCacheE; exact (liftExpr2_eval_v01 _ roE mstE ρ).trans (m5SetRoCacheE_eval_v _ _)

private theorem m5SetRootRoCacheE_eval {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (rtE : Expr pqAtomicOps Γ roRootListAtomicTy) (ρ : Env Γ) :
    (m5SetRootRoCacheE mstE rtE).eval ρ =
    let mst := mstE.eval ρ; let b := mst.1.1; let u1 := b.2.2.2; let u2 := u1.2.2.2; let u3 := u2.2.2.2; let u4 := u3.2.2.2
    (((b.1, (b.2.1, (b.2.2.1, (u1.1, (u1.2.1, (u1.2.2.1, (u2.1, (u2.2.1, (u2.2.2.1,
      (u3.1, (u3.2.1, (u3.2.2.1, (u4.1, (u4.2.1, (u4.2.2.1, (rtE.eval ρ, u4.2.2.2.2)))))))))))))))), mst.1.2), mst.2) := by
  unfold m5SetRootRoCacheE; exact (liftExpr2_eval_v01 _ rtE mstE ρ).trans (m5SetRootRoCacheE_eval_v _ _)

private theorem sat_prfM5StW_ro {w M N0 : ℕ} {nL : NatB} {mst : authM5AtomicTy.denote}
    (h : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpW nL)) mst) :
    AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (nL, (bMaxM, drKeyShpW)))
      mst.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
    AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (nL, ((bMaxM, bMaxM), (b32, b32))))
      mst.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 :=
  let ht := (sat_r4_tail (sat_r4_tail (sat_r4_tail (sat_r4_tail h.1.1)))).2.2
  ⟨ht.1, ht.2.1⟩

private theorem sat_prfM5StH_ro {w M N0 : ℕ} {nL : NatB} {mst : authM5AtomicTy.denote}
    (h : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpH nL)) mst) :
    AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (nL, (bMaxM, drKeyShpW)))
      mst.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
    AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (nL, ((bMaxM, bMaxM), (b32, b32))))
      mst.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 :=
  let ht := (sat_r4_tail (sat_r4_tail (sat_r4_tail (sat_r4_tail h.1.1)))).2.2
  ⟨ht.1, ht.2.1⟩

private theorem sat_prfM5StW_setRo {w M N0 : ℕ} {nL : NatB} {Γ : List (Ty pqAtomicSig)}
    {mstE : Expr pqAtomicOps Γ authM5AtomicTy} {roE : Expr pqAtomicOps Γ roListAtomicTy} {ρ : Env Γ}
    (h : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpW nL)) (mstE.eval ρ))
    (hRo' : AbsVal.Sat pqBaseAbs w roListAtomicTy (RShp.toAbsVal M 0 N0 _ (nL, (bMaxM, drKeyShpW))) (roE.eval ρ)) :
    AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpW nL))
      ((m5SetRoCacheE mstE roE).eval ρ) := by
  rw [m5SetRoCacheE_eval]
  let t1 := sat_r4_tail h.1.1
  let t2 := sat_r4_tail t1
  let t3 := sat_r4_tail t2
  let t4 := sat_r4_tail t3
  exact ⟨⟨sat_r4_upd h.1.1 (sat_r4_upd t1 (sat_r4_upd t2 (sat_r4_upd t3 ⟨t4.1, t4.2.1, hRo', t4.2.2.2⟩))), h.1.2⟩, h.2⟩

private theorem sat_prfM5StH_setRo {w M N0 : ℕ} {nL : NatB} {Γ : List (Ty pqAtomicSig)}
    {mstE : Expr pqAtomicOps Γ authM5AtomicTy} {roE : Expr pqAtomicOps Γ roListAtomicTy} {ρ : Env Γ}
    (h : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpH nL)) (mstE.eval ρ))
    (hRo' : AbsVal.Sat pqBaseAbs w roListAtomicTy (RShp.toAbsVal M 0 N0 _ (nL, (bMaxM, drKeyShpW))) (roE.eval ρ)) :
    AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpH nL))
      ((m5SetRoCacheE mstE roE).eval ρ) := by
  rw [m5SetRoCacheE_eval]
  let t1 := sat_r4_tail h.1.1
  let t2 := sat_r4_tail t1
  let t3 := sat_r4_tail t2
  let t4 := sat_r4_tail t3
  exact ⟨⟨sat_r4_upd h.1.1 (sat_r4_upd t1 (sat_r4_upd t2 (sat_r4_upd t3 ⟨t4.1, t4.2.1, hRo', t4.2.2.2⟩))), h.1.2⟩, h.2⟩

private theorem sat_prfM5StW_setRt {w M N0 : ℕ} {nL : NatB} {Γ : List (Ty pqAtomicSig)}
    {mstE : Expr pqAtomicOps Γ authM5AtomicTy} {rtE : Expr pqAtomicOps Γ roRootListAtomicTy} {ρ : Env Γ}
    (h : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpW nL)) (mstE.eval ρ))
    (hRt' : AbsVal.Sat pqBaseAbs w roRootListAtomicTy (RShp.toAbsVal M 0 N0 _ (nL, ((bMaxM, bMaxM), (b32, b32)))) (rtE.eval ρ)) :
    AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpW nL))
      ((m5SetRootRoCacheE mstE rtE).eval ρ) := by
  rw [m5SetRootRoCacheE_eval]
  let t1 := sat_r4_tail h.1.1
  let t2 := sat_r4_tail t1
  let t3 := sat_r4_tail t2
  let t4 := sat_r4_tail t3
  exact ⟨⟨sat_r4_upd h.1.1 (sat_r4_upd t1 (sat_r4_upd t2 (sat_r4_upd t3 ⟨t4.1, t4.2.1, t4.2.2.1, hRt', t4.2.2.2.2⟩))), h.1.2⟩, h.2⟩

private theorem sat_prfM5StH_setRt {w M N0 : ℕ} {nL : NatB} {Γ : List (Ty pqAtomicSig)}
    {mstE : Expr pqAtomicOps Γ authM5AtomicTy} {rtE : Expr pqAtomicOps Γ roRootListAtomicTy} {ρ : Env Γ}
    (h : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpH nL)) (mstE.eval ρ))
    (hRt' : AbsVal.Sat pqBaseAbs w roRootListAtomicTy (RShp.toAbsVal M 0 N0 _ (nL, ((bMaxM, bMaxM), (b32, b32)))) (rtE.eval ρ)) :
    AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpH nL))
      ((m5SetRootRoCacheE mstE rtE).eval ρ) := by
  rw [m5SetRootRoCacheE_eval]
  let t1 := sat_r4_tail h.1.1
  let t2 := sat_r4_tail t1
  let t3 := sat_r4_tail t2
  let t4 := sat_r4_tail t3
  exact ⟨⟨sat_r4_upd h.1.1 (sat_r4_upd t1 (sat_r4_upd t2 (sat_r4_upd t3 ⟨t4.1, t4.2.1, t4.2.2.1, hRt', t4.2.2.2.2⟩))), h.1.2⟩, h.2⟩

private theorem prfM5StShpW_le_nNext : RShp.le authM5AtomicTy (prfM5StShpW n0N) (prfM5StShpW nNext) = true := by krfl
private theorem prfM5StShpH_le_nNext : RShp.le authM5AtomicTy (prfM5StShpH n0N) (prfM5StShpH nNext) = true := by krfl

private theorem pbytes192_ret_ok (qry) :
    checkWp1A bMaxM 10000 0 0 0
      (evalAtCompFast pqPrfMkIface authAtomicSmpEval qry true
        (.ret (I := pqPrfMkIface) (aop (.pbytesToBytes 192) .v0)) []
        (fAtEnvOfREnv (.cons bMaxM .nil))) = true := by krfl

private theorem pbytesPair32_ret_ok (qry) :
    checkWp1A (bMaxM, bMaxM) 10000 0 0 0
      (evalAtCompFast pqPrfMkIface authAtomicSmpEval qry true
        (.ret (I := pqPrfMkIface) (Expr.letE (.v0 : Expr pqAtomicOps [.prod (PB 32) (PB 32)] _)
          (.pair (aop (.pbytesToBytes 32) (.fst .v0)) (aop (.pbytesToBytes 32) (.snd .v0))))) []
        (fAtEnvOfREnv (.cons (bMaxM, bMaxM) .nil))) = true := by krfl

private theorem isTargetB2_ret_ok (qry) :
    checkWp1A BoolAbs.top 50000 0 0 0
      (evalAtCompFast pqPrfMkIface authAtomicSmpEval qry true
        (.ret (I := pqPrfMkIface) (mapExpr (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.isTargetB2RootKeyE
          (Γ := [.opt Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.bKeyTy, _root_.SignalPqxdh.LegacyCosted.B 32])
          (.var .zero) (.var (.succ .zero))) :
          Expr pqAtomicOps [embedTy (.opt Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.bKeyTy), PB 32] .bool)) []
        (fAtEnvOfREnv (.cons (slotMetaShpW n0N).2.2.1 (.cons bMaxM .nil)))) = true := by krfl

private theorem aNone_ret_okW :
    checkWp1 respOffOutW 0 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksHonest true [] .nil (.ret (I := pqPrfMkIface) aNoneAtomicE)) = true := by krfl

private theorem aNone_ret_okH (S : Setup) :
    checkWp1 (respBaseOutH S) 0 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksHonest true [] .nil (.ret (I := pqPrfMkIface) aNoneAtomicE)) = true := by krfl

private theorem aDrKey_ret_okW :
    checkWp1 respOffOutW 0 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksHonest true [] (.cons drKeyShpW .nil)
        (.ret (I := pqPrfMkIface) (aDrKeyAtomicE .v0))) = true := by krfl

private theorem aDrKey_ret_okH (S : Setup) :
    checkWp1 (respBaseOutH S) 0 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksHonest true [] (.cons drKeyShpW .nil)
        (.ret (I := pqPrfMkIface) (aDrKeyAtomicE .v0))) = true := by krfl

private theorem aRootKdf_ret_okW :
    checkWp1 respOffOutW 0 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksHonest true [] (.cons (b32, b32) .nil)
        (.ret (I := pqPrfMkIface) (aRootKdfAtomicE .v0))) = true := by krfl

private theorem aRootKdf_ret_okH (S : Setup) :
    checkWp1 (respBaseOutH S) 0 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksHonest true [] (.cons (b32, b32) .nil)
        (.ret (I := pqPrfMkIface) (aRootKdfAtomicE .v0))) = true := by krfl

private theorem compOkAt_ite_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cond : Expr pqAtomicOps Γ .bool} {cT cF : Comp pqAtomicOps I Γ t} {ρ : Env Γ}
    {P : t.denote → Prop} {wC cap : ℕ}
    (hFc : exprFitsW w sEnc cond ρ) (hWc : exprWork W.f cond ρ ≤ wC)
    (hT : CompOkAt I w A Q W cT ρ P cap) (hF : CompOkAt I w A Q W cF ρ P cap) :
    CompOkAt I w A Q W (.ite cond cT cF) ρ P (wC + cap) := by
  refine ⟨⟨hFc, ?_⟩, ?_, ?_, ?_⟩
  · split_ifs; exact hT.1; exact hF.1
  · intro y hy; dsimp only [wireEval] at hy; split_ifs at hy
    · exact hT.2.1 y hy
    · exact hF.2.1 y hy
  · dsimp only [compQFit]; split_ifs; exact hT.2.2.1; exact hF.2.2.1
  · dsimp only [dynX]; split_ifs
    · exact Nat.add_le_add hWc hT.2.2.2
    · exact Nat.add_le_add hWc hF.2.2.2

private theorem roStepBody_dom {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {w N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w 0 N0 Fu) (hN : 4096 ≤ N0)
    {Γ : List (Ty pqAtomicSig)} (ρRest : Env Γ)
    (z : roStepInTy.denote) (hFz : ValFitsW w sEnc roStepInTy z)
    (hSz : AbsVal.Sat pqBaseAbs w roStepInTy (RShp.toAbsVal 0 0 N0 _ roStepInS) z) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (roStepBodyC m.AI Fu.K_cap (Γ := Γ))
      (.cons z ρRest)
      (fun u => AbsVal.Sat pqBaseAbs w roStepOutTy (RShp.toAbsVal 0 0 N0 _ roStepOutS) u)
      (500000 + 15000000 * (2 * bits Fu.K_cap + 2)) :=
  let hB := coreRoBundle_ok S Fu
  (roStepBodyC_eq_rename m.AI Fu.K_cap).symm ▸
    compOkAt_compRename_eq wk0 rfl
      (m.certMkDom1 hCtx (Nat.zero_le _) hN (m.toMk_roStepBody Fu.K_cap) hB.stepDom hB.stepCaps
        (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) true).2.2.2.2.2.2.1 hB.stepLits
        (.cons z .nil) ⟨hFz, trivial⟩ ⟨hSz, trivial⟩ (fun _ h => h) (by
          simp only [Nat.zero_mul, Nat.add_zero]; exact le_rfl))

private theorem roStepBody_hon {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {w M N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w M N0 Fu) (hN : 4096 ≤ N0)
    {Γ : List (Ty pqAtomicSig)} (ρRest : Env Γ)
    (z : roStepInTy.denote) (hFz : ValFitsW w sEnc roStepInTy z)
    (hSz : AbsVal.Sat pqBaseAbs w roStepInTy (RShp.toAbsVal M 0 N0 _ roStepInS) z) :
    CompOkAt m.AI.toIface w m.honAns (fun _ _ => True) (m.honSiteD w) (roStepBodyC m.AI Fu.K_cap (Γ := Γ))
      (.cons z ρRest)
      (fun u => AbsVal.Sat pqBaseAbs w roStepOutTy (RShp.toAbsVal M 0 N0 _ roStepOutS) u)
      (500000 + 15000000 * (2 * bits Fu.K_cap + 2)) := by
  let hB := coreRoBundle_ok S Fu
  have hMk := m.toMk_roStepBody Fu.K_cap
  rw [roStepBodyC_eq_rename]
  refine compOkAt_compRename_eq wk0 rfl
    (compOkAt_of_checkWp1 m.AI.toIface (m.honSiteD_opX w) hCtx m.pullHon_sound
      (ε := .cons roStepInS .nil)
      (by rw [m.eval_toMk, hMk]; exact hB.stepHon)
      (by rw [m.caps_toMk, hMk]; exact hB.stepCaps)
      (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) true).2.2.2.2.2.2.1
      (m.mkLits hN hMk hB.stepLits) (.cons z .nil) ⟨hFz, trivial⟩ ⟨hSz, trivial⟩ (fun _ h => h) (by
        simp only [Nat.zero_mul, Nat.add_zero]; exact le_rfl))

private theorem roRootStepBody_dom {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {w N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w 0 N0 Fu) (hN : 4096 ≤ N0)
    {Γ : List (Ty pqAtomicSig)} (ρRest : Env Γ)
    (z : roRootStepInTy.denote) (hFz : ValFitsW w sEnc roRootStepInTy z)
    (hSz : AbsVal.Sat pqBaseAbs w roRootStepInTy (RShp.toAbsVal 0 0 N0 _ roRootStepInS) z) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (roRootStepBodyC m.AI Fu.K_cap (Γ := Γ))
      (.cons z ρRest)
      (fun u => AbsVal.Sat pqBaseAbs w roRootStepOutTy (RShp.toAbsVal 0 0 N0 _ roRootStepOutS) u)
      (540000 + 15000000 * (2 * bits Fu.K_cap + 2)) :=
  let hB := coreRoBundle_ok S Fu
  (roRootStepBodyC_eq_rename m.AI Fu.K_cap).symm ▸
    compOkAt_compRename_eq wk0 rfl
      (m.certMkDom1 hCtx (Nat.zero_le _) hN (m.toMk_roRootStepBody Fu.K_cap) hB.rtStepDom hB.rtStepCaps
        (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) true).2.2.2.2.2.2.1 hB.rtStepLits
        (.cons z .nil) ⟨hFz, trivial⟩ ⟨hSz, trivial⟩ (fun _ h => h) (by
          simp only [Nat.zero_mul, Nat.add_zero]; exact le_rfl))

private theorem roRootStepBody_hon {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {w M N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w M N0 Fu) (hN : 4096 ≤ N0)
    {Γ : List (Ty pqAtomicSig)} (ρRest : Env Γ)
    (z : roRootStepInTy.denote) (hFz : ValFitsW w sEnc roRootStepInTy z)
    (hSz : AbsVal.Sat pqBaseAbs w roRootStepInTy (RShp.toAbsVal M 0 N0 _ roRootStepInS) z) :
    CompOkAt m.AI.toIface w m.honAns (fun _ _ => True) (m.honSiteD w) (roRootStepBodyC m.AI Fu.K_cap (Γ := Γ))
      (.cons z ρRest)
      (fun u => AbsVal.Sat pqBaseAbs w roRootStepOutTy (RShp.toAbsVal M 0 N0 _ roRootStepOutS) u)
      (540000 + 15000000 * (2 * bits Fu.K_cap + 2)) := by
  let hB := coreRoBundle_ok S Fu
  have hMk := m.toMk_roRootStepBody Fu.K_cap
  rw [roRootStepBodyC_eq_rename]
  refine compOkAt_compRename_eq wk0 rfl
    (compOkAt_of_checkWp1 m.AI.toIface (m.honSiteD_opX w) hCtx m.pullHon_sound
      (ε := .cons roRootStepInS .nil)
      (by rw [m.eval_toMk, hMk]; exact hB.rtStepHon)
      (by rw [m.caps_toMk, hMk]; exact hB.rtStepCaps)
      (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) true).2.2.2.2.2.2.1
      (m.mkLits hN hMk hB.rtStepLits) (.cons z .nil) ⟨hFz, trivial⟩ ⟨hSz, trivial⟩ (fun _ h => h) (by
        simp only [Nat.zero_mul, Nat.add_zero]; exact le_rfl))

private def exprPureStruct {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} :
    Expr pqAtomicOps Γ t → Bool
  | .var _ | .unit | .bool _ | .none | .nil => true
  | .fst a | .snd a | .inl a | .inr a | .some a | .not a | .len a | .tconst a => exprPureStruct a
  | .pair a b | .letE a b | .and a b | .sub a b | .lt a b | .eqN a b | .take a b | .tget a b =>
      exprPureStruct a && exprPureStruct b
  | _ => false

private theorem exprPureStruct_rename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t) :
    exprPureStruct (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) = exprPureStruct e := by
  induction e generalizing Δ <;> simp_all [exprPureStruct, Computational.Proofs.SignalPqxdh.AtomicLift.exprRename]

private theorem exprFitsW_of_pureStruct {w : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ρ : Env Γ) (h : exprPureStruct e = true) :
    exprFitsW w sEnc e ρ := by
  induction e <;> simp_all [exprPureStruct, exprFitsW]

private theorem exprWork_of_pureStruct {f : ∀ o : pqAtomicOps.Op, (pqAtomicOps.dom o).denote → ℕ}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ρ : Env Γ) (h : exprPureStruct e = true) :
    exprWork f e ρ = 0 := by
  induction e <;> simp_all [exprPureStruct, exprWork]

private theorem exprPureStruct_m5RoCacheE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (h : exprPureStruct mstE = true) :
    exprPureStruct (m5RoCacheE mstE) = true := by
  unfold m5RoCacheE Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr1
  simp only [exprPureStruct, exprPureStruct_rename, Bool.and_eq_true]
  exact ⟨h, by krfl⟩

private theorem exprPureStruct_m5RootRoCacheE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (h : exprPureStruct mstE = true) :
    exprPureStruct (m5RootRoCacheE mstE) = true := by
  unfold m5RootRoCacheE Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr1
  simp only [exprPureStruct, exprPureStruct_rename, Bool.and_eq_true]
  exact ⟨h, by krfl⟩

private theorem exprPureStruct_m5SetRoCacheE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (roE : Expr pqAtomicOps Γ roListAtomicTy)
    (hm : exprPureStruct mstE = true) (hr : exprPureStruct roE = true) :
    exprPureStruct (m5SetRoCacheE mstE roE) = true := by
  unfold m5SetRoCacheE Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr2
  simp only [exprPureStruct, exprPureStruct_rename, Bool.and_eq_true]
  exact ⟨hm, hr, by krfl⟩

private theorem exprPureStruct_m5SetRootRoCacheE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (rtE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (hm : exprPureStruct mstE = true) (hr : exprPureStruct rtE = true) :
    exprPureStruct (m5SetRootRoCacheE mstE rtE) = true := by
  unfold m5SetRootRoCacheE Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr2
  simp only [exprPureStruct, exprPureStruct_rename, Bool.and_eq_true]
  exact ⟨hm, hr, by krfl⟩

private theorem exprPureStruct_aDrKeyAtomicE {Γ : List (Ty pqAtomicSig)}
    (dkE : Expr pqAtomicOps Γ (drKeyT (ℓ := 0) (Pt := Empty))) (h : exprPureStruct dkE = true) :
    exprPureStruct (aDrKeyAtomicE dkE) = true := by
  unfold aDrKeyAtomicE Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr1
  simp only [exprPureStruct, exprPureStruct_rename, Bool.and_eq_true]
  exact ⟨h, by krfl⟩

private theorem exprPureStruct_aRootKdfAtomicE {Γ : List (Ty pqAtomicSig)}
    (rkE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (h : exprPureStruct rkE = true) :
    exprPureStruct (aRootKdfAtomicE rkE) = true := by
  unfold aRootKdfAtomicE Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr1
  simp only [exprPureStruct, exprPureStruct_rename, Bool.and_eq_true]
  exact ⟨h, by krfl⟩

private theorem exprPureStruct_m5HasWonE {Γ : List (Ty pqAtomicSig)}
    (mstE : Expr pqAtomicOps Γ authM5AtomicTy) (h : exprPureStruct mstE = true) :
    exprPureStruct (m5HasWonE mstE) = true := by
  unfold m5HasWonE Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr1
  simp only [exprPureStruct, exprPureStruct_rename, Bool.and_eq_true]
  exact ⟨h, by krfl⟩

private theorem pbytes192_expr_ok {w M N0 : ℕ} {Fu : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 Fu) (hN : 4096 ≤ N0)
    (sec : (PB 192).denote) (hFsec : ValFitsW w sEnc (PB 192) sec)
    (hSsec : AbsVal.Sat pqBaseAbs w (PB 192) (RShp.toAbsVal M 0 N0 _ bMaxM) sec) :
    exprFitsW w sEnc (aop (.pbytesToBytes 192) (.v0 : Expr pqAtomicOps [PB 192] (PB 192))) (.cons sec .nil) ∧
    AbsVal.Sat pqBaseAbs w (_root_.ReductionDsl.B 192) (RShp.toAbsVal M 0 N0 _ bMaxM)
      ((aop (.pbytesToBytes 192) (.v0 : Expr pqAtomicOps [PB 192] (PB 192))).eval (.cons sec .nil)) ∧
    exprWork (pqAuthEMF w).opX (aop (.pbytesToBytes 192) (.v0 : Expr pqAtomicOps [PB 192] (PB 192))) (.cons sec .nil) ≤ 10000 := by
  have h := compOkAt_of_checkWp1 pqPrfMkIface rfl hCtx pqMkHooksHonest_sound
    (checkWp1_at_of_fast pqPrfMkIface pqMkHooksHonest authAtomicSmpEval (fun _ _ => rfl)
      _ [] _ _ 10000 0 0 0 (pbytes192_ret_ok _))
    trivial trivial (compNatLitsOk_of_leBI _ rfl hN _ rfl) (.cons sec .nil) ⟨hFsec, trivial⟩ ⟨hSsec, trivial⟩
    (fun _ hx => hx) (by simp only [Nat.zero_mul, Nat.add_zero]; exact le_rfl)
  exact ⟨h.1, h.2.1 _ ((RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl), h.2.2.2⟩

private theorem pbytesPair32_expr_ok {w M N0 : ℕ} {Fu : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 Fu) (hN : 4096 ≤ N0)
    (inp : (Ty.prod (PB 32) (PB 32)).denote) (hFinp : ValFitsW w sEnc (.prod (PB 32) (PB 32)) inp)
    (hSinp : AbsVal.Sat pqBaseAbs w (.prod (PB 32) (PB 32)) (RShp.toAbsVal M 0 N0 _ (bMaxM, bMaxM)) inp) :
    exprFitsW w sEnc (Expr.letE (.v0 : Expr pqAtomicOps [.prod (PB 32) (PB 32)] _)
      (.pair (aop (.pbytesToBytes 32) (.fst .v0)) (aop (.pbytesToBytes 32) (.snd .v0)))) (.cons inp .nil) ∧
    AbsVal.Sat pqBaseAbs w (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) (RShp.toAbsVal M 0 N0 _ (bMaxM, bMaxM))
      ((Expr.letE (.v0 : Expr pqAtomicOps [.prod (PB 32) (PB 32)] _)
        (.pair (aop (.pbytesToBytes 32) (.fst .v0)) (aop (.pbytesToBytes 32) (.snd .v0)))).eval (.cons inp .nil)) ∧
    exprWork (pqAuthEMF w).opX (Expr.letE (.v0 : Expr pqAtomicOps [.prod (PB 32) (PB 32)] _)
      (.pair (aop (.pbytesToBytes 32) (.fst .v0)) (aop (.pbytesToBytes 32) (.snd .v0)))) (.cons inp .nil) ≤ 10000 := by
  have h := compOkAt_of_checkWp1 pqPrfMkIface rfl hCtx pqMkHooksHonest_sound
    (checkWp1_at_of_fast pqPrfMkIface pqMkHooksHonest authAtomicSmpEval (fun _ _ => rfl)
      _ [] _ _ 10000 0 0 0 (pbytesPair32_ret_ok _))
    trivial trivial (compNatLitsOk_of_leBI _ rfl hN _ rfl) (.cons inp .nil) ⟨hFinp, trivial⟩ ⟨hSinp, trivial⟩
    (fun _ hx => hx) (by simp only [Nat.zero_mul, Nat.add_zero]; exact le_rfl)
  exact ⟨h.1, h.2.1 _ ((RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl), h.2.2.2⟩

private theorem isTargetB2_expr_ok {w M N0 : ℕ} {Fu : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 Fu) (hN : 4096 ≤ N0)
    {Γ : List (Ty pqAtomicSig)}
    (tkE : Expr pqAtomicOps Γ (embedTy (.opt Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.bKeyTy)))
    (rkE : Expr pqAtomicOps Γ (PB 32)) (ρ : Env Γ)
    (hPtk : exprPureStruct tkE = true) (hPrk : exprPureStruct rkE = true)
    (hFtk : ValFitsW w sEnc _ (tkE.eval ρ)) (hFrk : ValFitsW w sEnc (PB 32) (rkE.eval ρ))
    (hStk : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (slotMetaShpW n0N).2.2.1) (tkE.eval ρ))
    (hSrk : AbsVal.Sat pqBaseAbs w (PB 32) (RShp.toAbsVal M 0 N0 _ bMaxM) (rkE.eval ρ)) :
    exprFitsW w sEnc (isTargetB2RootKeyAtomE tkE rkE) ρ ∧
    exprWork (pqAuthEMF w).opX (isTargetB2RootKeyAtomE tkE rkE) ρ ≤ 50000 := by
  have hBase := compOkAt_of_checkWp1 pqPrfMkIface rfl hCtx pqMkHooksHonest_sound
    (checkWp1_at_of_fast pqPrfMkIface pqMkHooksHonest authAtomicSmpEval (fun _ _ => rfl)
      _ [] _ _ 50000 0 0 0 (isTargetB2_ret_ok _))
    trivial trivial (compNatLitsOk_of_leBI _ rfl hN _ rfl)
    (.cons (tkE.eval ρ) (.cons (rkE.eval ρ) .nil))
    ⟨hFtk, hFrk, trivial⟩ ⟨hStk, hSrk, trivial⟩ (fun _ hx => hx)
    (by simp only [Nat.zero_mul, Nat.add_zero]; exact le_rfl)
  have hRen := compOkAt_compRename_eq
    (ρ := .cons (tkE.eval ρ) (.cons (rkE.eval ρ) ρ))
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.wk2 rfl hBase
  unfold isTargetB2RootKeyAtomE Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr2
  have hEv : (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename Var.succ tkE).eval (.cons (rkE.eval ρ) ρ) = tkE.eval ρ :=
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval tkE Var.succ ρ (.cons (rkE.eval ρ) ρ) (fun _ => rfl)
  have hPtk' : exprPureStruct (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename (Δ := PB 32 :: Γ) Var.succ tkE) = true := by
    rw [exprPureStruct_rename]; exact hPtk
  refine ⟨⟨exprFitsW_of_pureStruct _ _ hPrk, exprFitsW_of_pureStruct _ _ hPtk', hEv.symm ▸ hRen.1⟩, ?_⟩
  dsimp only [exprWork]
  rw [exprWork_of_pureStruct _ _ hPrk, exprWork_of_pureStruct _ _ hPtk', hEv, Nat.zero_add, Nat.zero_add]
  exact hRen.2.2.2

private theorem compOkAt_roM5ShadowArmC_gen {F : M5PrfFlavor} (m : PrfMode F)
    {w M N0 : ℕ} {Fu : AuthKindFuels} (hCtx : RegimeCtx w M N0 Fu) (hN : 4096 ≤ N0)
    {A : AnsPred m.AI.toIface} {Q : ∀ g : m.AI.toIface.Tag, (m.AI.toIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps m.AI.toIface} (hWopX : W.f = (pqAuthEMF w).opX)
    (checkAuth : Bool) (isH : Bool) (respS : RShp authRespAtomicTy)
    (hRespNone : AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respS) (.inl ()))
    (hRespDr : ∀ dk, ValFitsW w sEnc _ dk →
      AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ drKeyShpW) dk →
      AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respS)
        ((aDrKeyAtomicE (.v0 : Expr pqAtomicOps [drKeyT (ℓ := 0) (Pt := Empty)] _)).eval (.cons dk .nil)))
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192))
    (hFms : exprFitsW w sEnc msE ρ) (hFsec : exprFitsW w sEnc secE ρ)
    (hWms : exprWork W.f msE ρ = 0) (hWsec : exprWork W.f secE ρ = 0)
    (hMstS : AbsVal.Sat pqBaseAbs w authM5AtomicTy
      (RShp.toAbsVal M 0 N0 _ (if isH then prfM5StShpH n0N else prfM5StShpW n0N)) (msE.eval ρ).1)
    (hAvlS : AbsVal.Sat pqBaseAbs w roBothAvlTy
      (RShp.toAbsVal M 0 N0 _ (roBothAvlShpW n0N)) (msE.eval ρ).2)
    (hSecS : AbsVal.Sat pqBaseAbs w (PB 192) (RShp.toAbsVal M 0 N0 _ bMaxM) (secE.eval ρ))
    (hStep : ∀ (z : roStepInTy.denote), ValFitsW w sEnc roStepInTy z →
      AbsVal.Sat pqBaseAbs w roStepInTy (RShp.toAbsVal M 0 N0 _ roStepInS) z →
      CompOkAt m.AI.toIface w A Q W (roStepBodyC m.AI Fu.K_cap (Γ := .prod authM5ShadowStTy (PB 192) :: Γ))
        (.cons z (.cons (msE.eval ρ, secE.eval ρ) ρ))
        (fun u => AbsVal.Sat pqBaseAbs w roStepOutTy (RShp.toAbsVal M 0 N0 _ roStepOutS) u)
        (500000 + 15000000 * (2 * bits Fu.K_cap + 2))) :
    CompOkAt m.AI.toIface w A Q W (roM5ShadowArmC m.AI checkAuth Fu.K_cap msE secE) ρ
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respS) u.1 ∧
        AbsVal.Sat pqBaseAbs w authM5ShadowStTy
          (RShp.toAbsVal M 0 N0 _ (if isH then prfM5ShadowStShpH nNext else prfM5ShadowStShpW nNext)) u.2)
      (600000 + 15000000 * (2 * bits Fu.K_cap + 2)) := by
  have hPw : exprWork W.f (.pair msE secE) ρ = 0 := by dsimp only [exprWork]; rw [hWms, hWsec]
  unfold roM5ShadowArmC
  refine compOkAt_mono (compOkAt_bind (w1 := 0) (w2 := 600000 + 15000000 * (2 * bits Fu.K_cap + 2)) hF
    (compOkAt_ret (e := .pair msE secE) (cap := 0) ⟨hFms, hFsec⟩
      (P := fun v => v = (msE.eval ρ, secE.eval ρ)) rfl hPw.le)
    fun v hfv hv => ?_) (fun _ h => h) (Nat.zero_add _).le
  subst hv
  have hBody : CompOkAt m.AI.toIface w A Q W
      (.bind (roShadowStepC m.AI Fu.K_cap (m5RoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0))
        (.ret (.pair (aDrKeyAtomicE (.fst .v0))
          (.pair (m5SetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
            (.pair (.snd (.snd .v0)) (.snd (.snd (.fst .v1))))))))
      (.cons (msE.eval ρ, secE.eval ρ) ρ)
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respS) u.1 ∧
        AbsVal.Sat pqBaseAbs w authM5ShadowStTy
          (RShp.toAbsVal M 0 N0 _ (if isH then prfM5ShadowStShpH nNext else prfM5ShadowStShpW nNext)) u.2)
      (600000 + 15000000 * (2 * bits Fu.K_cap + 2)) := by
    have ⟨hFpb, hSpb, hWpb⟩ := pbytes192_expr_ok hCtx hN (secE.eval ρ) hfv.2 hSecS
    have hRoS : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (n0N, (bMaxM, drKeyShpW)))
        (msE.eval ρ).1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
      cases isH <;> [exact (sat_prfM5StW_ro hMstS).1; exact (sat_prfM5StH_ro hMstS).1]
    have hStepOk : CompOkAt m.AI.toIface w A Q W
        (roShadowStepC m.AI Fu.K_cap (m5RoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0))
        (.cons (msE.eval ρ, secE.eval ρ) ρ)
        (fun u => AbsVal.Sat pqBaseAbs w roStepOutTy (RShp.toAbsVal M 0 N0 _ roStepOutS) u)
        (10000 + (500000 + 15000000 * (2 * bits Fu.K_cap + 2))) := by
      unfold roShadowStepC
      refine compOkAt_bind ⟨hfv, hF⟩
        (compOkAt_ret (cap := 10000)
          ⟨exprFitsW_of_pureStruct _ _ (exprPureStruct_m5RoCacheE _ rfl), trivial, trivial, hFpb⟩
          (P := fun z => z = ((msE.eval ρ).1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            (msE.eval ρ).2.1, secE.eval ρ,
            (aop (.pbytesToBytes 192) (.v0 : Expr pqAtomicOps [PB 192] (PB 192))).eval (.cons (secE.eval ρ) .nil)))
          rfl (by
            rw [exprWork, exprWork_of_pureStruct _ _ (exprPureStruct_m5RoCacheE _ rfl), hWopX]
            simp only [exprWork, Expr.v0, Expr.eval, Env.get, Nat.zero_add] at hWpb ⊢
            exact hWpb))
        fun z hfz hz => by subst hz; exact hStep _ hfz ⟨hRoS, hAvlS.1, hSecS, hSpb⟩
    refine compOkAt_mono (compOkAt_bind (w2 := 0) ⟨hfv, hF⟩ hStepOk fun u hfu hu => ?_)
      (fun _ h => h) (by clear * -; omega)
    have hRetPure : exprPureStruct (Γ := roStepOutTy :: .prod authM5ShadowStTy (PB 192) :: Γ)
        (.pair (aDrKeyAtomicE (.fst .v0))
          (.pair (m5SetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
            (.pair (.snd (.snd .v0)) (.snd (.snd (.fst .v1)))))) = true := by
      dsimp only [exprPureStruct]
      rw [exprPureStruct_aDrKeyAtomicE _ rfl, exprPureStruct_m5SetRoCacheE _ _ rfl rfl]
      rfl
    refine compOkAt_ret (cap := 0) (exprFitsW_of_pureStruct _ _ hRetPure) ⟨hRespDr u.1 hfu.1 hu.1, ?_⟩
      (le_of_eq (exprWork_of_pureStruct _ _ hRetPure))
    have hAvl2 : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (roBothAvlShpW nNext).2) (msE.eval ρ).2.2 :=
      (sat_rshp_le le_roBoth_nNext hAvlS).2
    cases isH
    · exact ⟨sat_prfM5StW_setRo (sat_rshp_le prfM5StShpW_le_nNext hMstS) hu.2.1, hu.2.2, hAvl2⟩
    · exact ⟨sat_prfM5StH_setRo (sat_rshp_le prfM5StShpH_le_nNext hMstS) hu.2.1, hu.2.2, hAvl2⟩
  cases checkAuth
  · exact hBody
  · refine compOkAt_mono (compOkAt_ite_gen (wC := 0)
      (exprFitsW_of_pureStruct _ _ (exprPureStruct_m5HasWonE _ rfl))
      (le_of_eq (exprWork_of_pureStruct _ _ (exprPureStruct_m5HasWonE _ rfl)))
      (compOkAt_ret (cap := 600000 + 15000000 * (2 * bits Fu.K_cap + 2)) ⟨trivial, trivial⟩
        ⟨hRespNone, by
          cases isH
          · exact ⟨sat_rshp_le prfM5StShpW_le_nNext hMstS, sat_rshp_le le_roBoth_nNext hAvlS⟩
          · exact ⟨sat_rshp_le prfM5StShpH_le_nNext hMstS, sat_rshp_le le_roBoth_nNext hAvlS⟩⟩
        (by rw [hWopX]; exact Nat.zero_le _))
      hBody) (fun _ h => h) (Nat.zero_add _).le

private theorem compOkAt_roRootM5ShadowArmC_gen {F : M5PrfFlavor} (m : PrfMode F)
    {w M N0 : ℕ} {Fu : AuthKindFuels} (hCtx : RegimeCtx w M N0 Fu) (hN : 4096 ≤ N0)
    {A : AnsPred m.AI.toIface} {Q : ∀ g : m.AI.toIface.Tag, (m.AI.toIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps m.AI.toIface} (hWopX : W.f = (pqAuthEMF w).opX)
    (checkAuth : Bool) (isH : Bool) (respS : RShp authRespAtomicTy)
    (hRespNone : AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respS) (.inl ()))
    (hRespRt : ∀ rk, ValFitsW w sEnc _ rk →
      AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (b32, b32)) rk →
      AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respS)
        ((aRootKdfAtomicE (.v0 : Expr pqAtomicOps [.prod (PB 32) (PB 32)] _)).eval (.cons rk .nil)))
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32)))
    (hFms : exprFitsW w sEnc msE ρ) (hFinp : exprFitsW w sEnc inpE ρ)
    (hWms : exprWork W.f msE ρ = 0) (hWinp : exprWork W.f inpE ρ = 0)
    (hMstS : AbsVal.Sat pqBaseAbs w authM5AtomicTy
      (RShp.toAbsVal M 0 N0 _ (if isH then prfM5StShpH n0N else prfM5StShpW n0N)) (msE.eval ρ).1)
    (hAvlS : AbsVal.Sat pqBaseAbs w roBothAvlTy
      (RShp.toAbsVal M 0 N0 _ (roBothAvlShpW n0N)) (msE.eval ρ).2)
    (hInpS : AbsVal.Sat pqBaseAbs w (.prod (PB 32) (PB 32)) (RShp.toAbsVal M 0 N0 _ (bMaxM, bMaxM)) (inpE.eval ρ))
    (hStep : ∀ (z : roRootStepInTy.denote), ValFitsW w sEnc roRootStepInTy z →
      AbsVal.Sat pqBaseAbs w roRootStepInTy (RShp.toAbsVal M 0 N0 _ roRootStepInS) z →
      CompOkAt m.AI.toIface w A Q W (roRootStepBodyC m.AI Fu.K_cap (Γ := .prod authM5ShadowStTy (.prod (PB 32) (PB 32)) :: Γ))
        (.cons z (.cons (msE.eval ρ, inpE.eval ρ) ρ))
        (fun u => AbsVal.Sat pqBaseAbs w roRootStepOutTy (RShp.toAbsVal M 0 N0 _ roRootStepOutS) u)
        (540000 + 15000000 * (2 * bits Fu.K_cap + 2))) :
    CompOkAt m.AI.toIface w A Q W (roRootM5ShadowArmC m.AI checkAuth Fu.K_cap msE inpE) ρ
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respS) u.1 ∧
        AbsVal.Sat pqBaseAbs w authM5ShadowStTy
          (RShp.toAbsVal M 0 N0 _ (if isH then prfM5ShadowStShpH nNext else prfM5ShadowStShpW nNext)) u.2)
      (550000 + 15000000 * (2 * bits Fu.K_cap + 2)) := by
  have hPw : exprWork W.f (.pair msE inpE) ρ = 0 := by dsimp only [exprWork]; rw [hWms, hWinp]
  unfold roRootM5ShadowArmC
  refine compOkAt_mono (compOkAt_bind (w1 := 0) (w2 := 550000 + 15000000 * (2 * bits Fu.K_cap + 2)) hF
    (compOkAt_ret (e := .pair msE inpE) (cap := 0) ⟨hFms, hFinp⟩
      (P := fun v => v = (msE.eval ρ, inpE.eval ρ)) rfl hPw.le)
    fun v hfv hv => ?_) (fun _ h => h) (Nat.zero_add _).le
  subst hv
  have hBody : CompOkAt m.AI.toIface w A Q W
      (.bind (roRootShadowStepC m.AI Fu.K_cap (m5RootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0))
        (.ret (.pair (aRootKdfAtomicE (.fst .v0))
          (.pair (m5SetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
            (.pair (.fst (.snd (.fst .v1))) (.snd (.snd .v0)))))))
      (.cons (msE.eval ρ, inpE.eval ρ) ρ)
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respS) u.1 ∧
        AbsVal.Sat pqBaseAbs w authM5ShadowStTy
          (RShp.toAbsVal M 0 N0 _ (if isH then prfM5ShadowStShpH nNext else prfM5ShadowStShpW nNext)) u.2)
      (550000 + 15000000 * (2 * bits Fu.K_cap + 2)) := by
    have ⟨hFpb, hSpb, hWpb⟩ := pbytesPair32_expr_ok hCtx hN (inpE.eval ρ) hfv.2 hInpS
    have hRtS : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (n0N, ((bMaxM, bMaxM), (b32, b32))))
        (msE.eval ρ).1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
      cases isH <;> [exact (sat_prfM5StW_ro hMstS).2; exact (sat_prfM5StH_ro hMstS).2]
    have hStepOk : CompOkAt m.AI.toIface w A Q W
        (roRootShadowStepC m.AI Fu.K_cap (m5RootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0))
        (.cons (msE.eval ρ, inpE.eval ρ) ρ)
        (fun u => AbsVal.Sat pqBaseAbs w roRootStepOutTy (RShp.toAbsVal M 0 N0 _ roRootStepOutS) u)
        (10000 + (540000 + 15000000 * (2 * bits Fu.K_cap + 2))) := by
      unfold roRootShadowStepC
      refine compOkAt_bind ⟨hfv, hF⟩
        (compOkAt_ret (cap := 10000)
          ⟨exprFitsW_of_pureStruct _ _ (exprPureStruct_m5RootRoCacheE _ rfl), trivial, trivial, hFpb⟩
          (P := fun z => z = ((msE.eval ρ).1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            (msE.eval ρ).2.2, inpE.eval ρ,
            (Expr.letE (.v0 : Expr pqAtomicOps [.prod (PB 32) (PB 32)] _)
              (.pair (aop (.pbytesToBytes 32) (.fst .v0)) (aop (.pbytesToBytes 32) (.snd .v0)))).eval (.cons (inpE.eval ρ) .nil)))
          rfl (by
            rw [exprWork, exprWork_of_pureStruct _ _ (exprPureStruct_m5RootRoCacheE _ rfl), hWopX]
            simp only [exprWork, Expr.v0, Expr.eval, Env.get, Nat.zero_add] at hWpb ⊢
            exact hWpb))
        fun z hfz hz => by subst hz; exact hStep _ hfz ⟨hRtS, hAvlS.2, hInpS, hSpb⟩
    refine compOkAt_mono (compOkAt_bind (w2 := 0) ⟨hfv, hF⟩ hStepOk fun u hfu hu => ?_)
      (fun _ h => h) (by clear * -; omega)
    have hRetPure : exprPureStruct (Γ := roRootStepOutTy :: .prod authM5ShadowStTy (.prod (PB 32) (PB 32)) :: Γ)
        (.pair (aRootKdfAtomicE (.fst .v0))
          (.pair (m5SetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0)))
            (.pair (.fst (.snd (.fst .v1))) (.snd (.snd .v0))))) = true := by
      dsimp only [exprPureStruct]
      rw [exprPureStruct_aRootKdfAtomicE _ rfl, exprPureStruct_m5SetRootRoCacheE _ _ rfl rfl]
      rfl
    refine compOkAt_ret (cap := 0) (exprFitsW_of_pureStruct _ _ hRetPure) ⟨hRespRt u.1 hfu.1 hu.1, ?_⟩
      (le_of_eq (exprWork_of_pureStruct _ _ hRetPure))
    have hAvl1 : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (roBothAvlShpW nNext).1) (msE.eval ρ).2.1 :=
      (sat_rshp_le le_roBoth_nNext hAvlS).1
    cases isH
    · exact ⟨sat_prfM5StW_setRt (sat_rshp_le prfM5StShpW_le_nNext hMstS) hu.2.1, hAvl1, hu.2.2⟩
    · exact ⟨sat_prfM5StH_setRt (sat_rshp_le prfM5StShpH_le_nNext hMstS) hu.2.1, hAvl1, hu.2.2⟩
  cases checkAuth
  · exact hBody
  · refine compOkAt_mono (compOkAt_ite_gen (wC := 0)
      (exprFitsW_of_pureStruct _ _ (exprPureStruct_m5HasWonE _ rfl))
      (le_of_eq (exprWork_of_pureStruct _ _ (exprPureStruct_m5HasWonE _ rfl)))
      (compOkAt_ret (cap := 550000 + 15000000 * (2 * bits Fu.K_cap + 2)) ⟨trivial, trivial⟩
        ⟨hRespNone, by
          cases isH
          · exact ⟨sat_rshp_le prfM5StShpW_le_nNext hMstS, sat_rshp_le le_roBoth_nNext hAvlS⟩
          · exact ⟨sat_rshp_le prfM5StShpH_le_nNext hMstS, sat_rshp_le le_roBoth_nNext hAvlS⟩⟩
        (by rw [hWopX]; exact Nat.zero_le _))
      hBody) (fun _ h => h) (Nat.zero_add _).le

private theorem compQFit_roM5ShadowArmC_noQ {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    {Ap : AnsPred A.toIface} {Q : ∀ g : A.toIface.Tag, (A.toIface.dom g).denote → Prop}
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ) :
    compQFit Ap Q (roM5ShadowArmC A checkAuth cap msE secE) ρ := by
  unfold roM5ShadowArmC
  refine ⟨trivial, fun v _ => ?_⟩
  cases checkAuth
  · exact ⟨⟨trivial, fun z _ => compQFit_of_noQueriesB _ (coreRo_step_noQ A cap) (.cons z (.cons v ρ))⟩, fun _ _ => trivial⟩
  · simp only [↓reduceIte, compQFit]
    by_cases h : (m5HasWonE (.fst (.fst .v0))).eval (.cons v ρ) = true
    · rw [ite_eq_left h]; trivial
    · rw [ite_eq_right h]
      exact ⟨⟨trivial, fun z _ => compQFit_of_noQueriesB _ (coreRo_step_noQ A cap) (.cons z (.cons v ρ))⟩, fun _ _ => trivial⟩

private theorem compQFit_roRootM5ShadowArmC_noQ {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    {Ap : AnsPred A.toIface} {Q : ∀ g : A.toIface.Tag, (A.toIface.dom g).denote → Prop}
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ) :
    compQFit Ap Q (roRootM5ShadowArmC A checkAuth cap msE inpE) ρ := by
  unfold roRootM5ShadowArmC
  refine ⟨trivial, fun v _ => ?_⟩
  cases checkAuth
  · exact ⟨⟨trivial, fun z _ => compQFit_of_noQueriesB _ (coreRo_rtStep_noQ A cap) (.cons z (.cons v ρ))⟩, fun _ _ => trivial⟩
  · simp only [↓reduceIte, compQFit]
    by_cases h : (m5HasWonE (.fst (.fst .v0))).eval (.cons v ρ) = true
    · rw [ite_eq_left h]; trivial
    · rw [ite_eq_right h]
      exact ⟨⟨trivial, fun z _ => compQFit_of_noQueriesB _ (coreRo_rtStep_noQ A cap) (.cons z (.cons v ρ))⟩, fun _ _ => trivial⟩

private theorem resp_sat_helpers {S : Setup} {w M N0 : ℕ} {Fu : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 Fu) (hN : 4096 ≤ N0) :
    AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respOffOutW) (.inl ()) ∧
    AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ (respBaseOutH S)) (.inl ()) ∧
    (∀ dk, ValFitsW w sEnc _ dk → AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ drKeyShpW) dk →
      AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respOffOutW)
        ((aDrKeyAtomicE (.v0 : Expr pqAtomicOps [drKeyT (ℓ := 0) (Pt := Empty)] _)).eval (.cons dk .nil))) ∧
    (∀ dk, ValFitsW w sEnc _ dk → AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ drKeyShpW) dk →
      AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ (respBaseOutH S))
        ((aDrKeyAtomicE (.v0 : Expr pqAtomicOps [drKeyT (ℓ := 0) (Pt := Empty)] _)).eval (.cons dk .nil))) ∧
    (∀ rk, ValFitsW w sEnc _ rk → AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (b32, b32)) rk →
      AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respOffOutW)
        ((aRootKdfAtomicE (.v0 : Expr pqAtomicOps [.prod (PB 32) (PB 32)] _)).eval (.cons rk .nil))) ∧
    (∀ rk, ValFitsW w sEnc _ rk → AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (b32, b32)) rk →
      AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ (respBaseOutH S))
        ((aRootKdfAtomicE (.v0 : Expr pqAtomicOps [.prod (PB 32) (PB 32)] _)).eval (.cons rk .nil))) := by
  have hNoneW := (compOkAt_of_checkWp1 pqPrfMkIface rfl hCtx pqMkHooksHonest_sound
    aNone_ret_okW trivial trivial (compNatLitsOk_of_leBI _ rfl hN _ rfl) .nil trivial trivial
    (cap := 0) (fun _ h => h) (by simp only [Nat.zero_mul, Nat.add_zero]; exact le_rfl)).2.1
    _ ((RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl)
  have hNoneH := (compOkAt_of_checkWp1 pqPrfMkIface rfl hCtx pqMkHooksHonest_sound
    (aNone_ret_okH S) trivial trivial (compNatLitsOk_of_leBI _ rfl hN _ rfl) .nil trivial trivial
    (cap := 0) (fun _ h => h) (by simp only [Nat.zero_mul, Nat.add_zero]; exact le_rfl)).2.1
    _ ((RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl)
  refine ⟨hNoneW, hNoneH,
    fun dk hF hS => (compOkAt_of_checkWp1 pqPrfMkIface rfl hCtx pqMkHooksHonest_sound
      aDrKey_ret_okW trivial trivial (compNatLitsOk_of_leBI _ rfl hN _ rfl) (.cons dk .nil) ⟨hF, trivial⟩ ⟨hS, trivial⟩
      (cap := 0) (fun _ h => h) (by simp only [Nat.zero_mul, Nat.add_zero]; exact le_rfl)).2.1
      _ ((RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl),
    fun dk hF hS => (compOkAt_of_checkWp1 pqPrfMkIface rfl hCtx pqMkHooksHonest_sound
      (aDrKey_ret_okH S) trivial trivial (compNatLitsOk_of_leBI _ rfl hN _ rfl) (.cons dk .nil) ⟨hF, trivial⟩ ⟨hS, trivial⟩
      (cap := 0) (fun _ h => h) (by simp only [Nat.zero_mul, Nat.add_zero]; exact le_rfl)).2.1
      _ ((RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl),
    fun rk hF hS => (compOkAt_of_checkWp1 pqPrfMkIface rfl hCtx pqMkHooksHonest_sound
      aRootKdf_ret_okW trivial trivial (compNatLitsOk_of_leBI _ rfl hN _ rfl) (.cons rk .nil) ⟨hF, trivial⟩ ⟨hS, trivial⟩
      (cap := 0) (fun _ h => h) (by simp only [Nat.zero_mul, Nat.add_zero]; exact le_rfl)).2.1
      _ ((RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl),
    fun rk hF hS => (compOkAt_of_checkWp1 pqPrfMkIface rfl hCtx pqMkHooksHonest_sound
      (aRootKdf_ret_okH S) trivial trivial (compNatLitsOk_of_leBI _ rfl hN _ rfl) (.cons rk .nil) ⟨hF, trivial⟩ ⟨hS, trivial⟩
      (cap := 0) (fun _ h => h) (by simp only [Nat.zero_mul, Nat.add_zero]; exact le_rfl)).2.1
      _ ((RoBothAvlReach.mem_gsupp_pure_iff _).mpr rfl)⟩

private theorem syncResp_dom {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {w N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w 0 N0 Fu) (hN : 4096 ≤ N0)
    {stTy argTy st2 : Ty pqAtomicSig}
    (tv : (Ty.prod authRespAtomicTy stTy).denote) (xv : argTy.denote) (s2 : st2.denote)
    (sAvl : roBothAvlTy.denote) (qv : (authCodec S).Q.denote)
    (hF : EnvFitsW w sEnc (.cons tv (.cons xv (.cons (t := .prod st2 roBothAvlTy) (s2, sAvl) (.cons qv .nil)))))
    (getMstE : Expr pqAtomicOps (.prod (.prod authRespAtomicTy stTy) roBothAvlTy ::
      [.prod authRespAtomicTy stTy, argTy, .prod st2 roBothAvlTy, (authCodec S).Q]) authM5AtomicTy)
    (hFget : exprFitsW w sEnc getMstE (.cons (tv, sAvl)
      (.cons tv (.cons xv (.cons (t := .prod st2 roBothAvlTy) (s2, sAvl) (.cons qv .nil))))))
    (hWget : exprWork (m.siteD w).f getMstE (.cons (tv, sAvl)
      (.cons tv (.cons xv (.cons (t := .prod st2 roBothAvlTy) (s2, sAvl) (.cons qv .nil))))) = 0)
    (hMst : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal 0 0 N0 _ (prfM5StShpW nNext))
      (getMstE.eval (.cons (tv, sAvl)
        (.cons tv (.cons xv (.cons (t := .prod st2 roBothAvlTy) (s2, sAvl) (.cons qv .nil)))))))
    (hAvl : AbsVal.Sat pqBaseAbs w roBothAvlTy
      (RShp.toAbsVal 0 0 N0 roBothAvlTy (roBothAvlShpW n0N)) sAvl) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (syncRespGenC (I := m.AI.toIface) Fu.K_cap getMstE .v0 (.snd .v2))
      (.cons tv (.cons xv (.cons (t := .prod st2 roBothAvlTy) (s2, sAvl) (.cons qv .nil))))
      (fun p => p.1 = tv.1 ∧ p.2.1 = tv.2 ∧
        AbsVal.Sat pqBaseAbs w roBothAvlTy
          (RShp.toAbsVal 0 0 N0 roBothAvlTy (roBothAvlShpW nNext)) p.2.2)
      (1000000 + 25000000 * (2 * bits Fu.K_cap + 2)) :=
  let ⟨hRo, hRt⟩ := sat_prfM5StW_ro hMst
  compOkAt_syncResp _ hF getMstE .v0 (.snd .v2) trivial trivial rfl rfl hFget hWget
    hRo hRt hAvl (syncBody_dom m (S := S) hCtx hN)

private theorem gsupp_syncResp_hon {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {w M N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w M N0 Fu) (hN : 4096 ≤ N0)
    {stTy argTy st2 : Ty pqAtomicSig}
    (tv : (Ty.prod authRespAtomicTy stTy).denote) (xv : argTy.denote) (s2 : st2.denote)
    (sAvl : roBothAvlTy.denote) (qv : (authCodec S).Q.denote)
    (hF : EnvFitsW w sEnc (.cons tv (.cons xv (.cons (t := .prod st2 roBothAvlTy) (s2, sAvl) (.cons qv .nil)))))
    (getMstE : Expr pqAtomicOps (.prod (.prod authRespAtomicTy stTy) roBothAvlTy ::
      [.prod authRespAtomicTy stTy, argTy, .prod st2 roBothAvlTy, (authCodec S).Q]) authM5AtomicTy)
    (hFget : exprFitsW w sEnc getMstE (.cons (tv, sAvl)
      (.cons tv (.cons xv (.cons (t := .prod st2 roBothAvlTy) (s2, sAvl) (.cons qv .nil))))))
    (hWget : exprWork (m.honSiteD w).f getMstE (.cons (tv, sAvl)
      (.cons tv (.cons xv (.cons (t := .prod st2 roBothAvlTy) (s2, sAvl) (.cons qv .nil))))) = 0)
    (hMst : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpH nNext))
      (getMstE.eval (.cons (tv, sAvl)
        (.cons tv (.cons xv (.cons (t := .prod st2 roBothAvlTy) (s2, sAvl) (.cons qv .nil)))))))
    (hAvl : AbsVal.Sat pqBaseAbs w roBothAvlTy
      (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW n0N)) sAvl)
    {p : (Ty.prod authRespAtomicTy (.prod stTy roBothAvlTy)).denote}
    (hp : p ∈ gsupp m.AI.toIface m.honAns
      (wireEval (syncRespGenC (I := m.AI.toIface) Fu.K_cap getMstE .v0 (.snd .v2))
        (.cons tv (.cons xv (.cons (t := .prod st2 roBothAvlTy) (s2, sAvl) (.cons qv .nil)))))) :
    p.1 = tv.1 ∧ p.2.1 = tv.2 ∧
    AbsVal.Sat pqBaseAbs w roBothAvlTy
      (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW nNext)) p.2.2 :=
  let ⟨hRo, hRt⟩ := sat_prfM5StH_ro hMst
  (compOkAt_syncResp _ hF getMstE .v0 (.snd .v2) trivial trivial rfl rfl hFget hWget
    hRo hRt hAvl (syncBody_hon m (S := S) hCtx hN)).2.1 p hp

private theorem compOkAt_roM5Any {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD pqAtomicOps I}
    {inpTy : Ty pqAtomicSig} {body : Comp pqAtomicOps I [.prod authM5ShadowStTy inpTy]
      (.prod authRespAtomicTy authM5ShadowStTy)}
    {P : (Ty.prod authRespAtomicTy authM5ShadowStTy).denote → Prop} {cap : ℕ}
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (inpE : Expr pqAtomicOps Γ inpTy)
    (hFms : exprFitsW w sEnc msE ρ) (hFinp : exprFitsW w sEnc inpE ρ)
    (hWms : exprWork W.f msE ρ = 0) (hWinp : exprWork W.f inpE ρ = 0)
    (hBody : CompOkAt I w A Q W body (.cons (msE.eval ρ, inpE.eval ρ) .nil) P cap) :
    CompOkAt I w A Q W (.bind (.ret (.pair msE inpE)) (compRename (renHead (Γ := Γ)) body))
      ρ P cap := by
  rw [← Nat.zero_add cap]
  have hPw : exprWork W.f (.pair msE inpE) ρ = 0 := by
    dsimp only [exprWork]
    rw [hWms, hWinp]
  refine compOkAt_bind hF
    (compOkAt_ret (e := .pair msE inpE) (cap := 0) ⟨hFms, hFinp⟩
      (P := fun z => z = (msE.eval ρ, inpE.eval ρ)) rfl hPw.le)
    fun z _ hz => by
      subst hz
      exact compOkAt_compRename_eq (renHead (u := .prod authM5ShadowStTy inpTy) (Γ := Γ))
        (ρ := .cons (msE.eval ρ, inpE.eval ρ) ρ) (ρ0 := .cons (msE.eval ρ, inpE.eval ρ) .nil)
        rfl hBody

private theorem compQFit_roM5Any_noQ {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    {Ap : AnsPred A.toIface} {Q : ∀ g : A.toIface.Tag, (A.toIface.dom g).denote → Prop}
    {inpTy : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (body : Comp pqAtomicOps A.toIface [.prod authM5ShadowStTy inpTy]
      (.prod authRespAtomicTy authM5ShadowStTy))
    (hNoQ : compQPred (fun _ => false) body = true)
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (inpE : Expr pqAtomicOps Γ inpTy) (ρ : Env Γ) :
    compQFit Ap Q (.bind (.ret (.pair msE inpE)) (compRename (renHead (Γ := Γ)) body)) ρ :=
  ⟨trivial, fun z _ => compQFit_compRename_eq (renHead (Γ := Γ))
    (ρ := .cons z ρ) (ρ0 := .cons z .nil) rfl (compQFit_of_noQueriesB _ hNoQ (.cons z .nil))⟩

private abbrev prfBaseArmC {F : M5PrfFlavor} (m : PrfMode F) (S : Setup) {σR : Ty pqAtomicSig}
    (getMstE : ∀ {Γ}, Expr pqAtomicOps Γ σR → Expr pqAtomicOps Γ authM5AtomicTy)
    (setMstE : ∀ {Γ}, Expr pqAtomicOps Γ σR → Expr pqAtomicOps Γ authM5AtomicTy → Expr pqAtomicOps Γ σR)
    {arg : PT} (step : BaseStep arg) :
    Comp pqAtomicOps m.AI.toIface [embedTy arg, σR, authQueryAtomicTy] (.prod (authCodec S).R σR) :=
  .bind (m.liftPrim1 (m5Step1 step) (.pair (getMstE .v1) .v0))
    (.ret (.pair (.fst .v0) (setMstE .v2 (.snd .v0))))

private abbrev prfDispatchC {F : M5PrfFlavor} (m : PrfMode F) (S : Setup) {σR : Ty pqAtomicSig}
    (checkAuth : Bool)
    (getMstE : ∀ {Γ}, Expr pqAtomicOps Γ σR → Expr pqAtomicOps Γ authM5AtomicTy)
    (setMstE : ∀ {Γ}, Expr pqAtomicOps Γ σR → Expr pqAtomicOps Γ authM5AtomicTy → Expr pqAtomicOps Γ σR)
    (Fu : AuthKindFuels)
    (aSend : Bool → Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, .prod σR shA, (authCodec S).Q]
      (.prod (authCodec S).R (.prod σR shA)))
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, .prod σR shA, (authCodec S).Q]
      (.prod (authCodec S).R (.prod σR shA)))
    (aRo : Comp pqAtomicOps m.AI.toIface [PB 192, .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA)))
    (aRoRoot : Comp pqAtomicOps m.AI.toIface [.prod (PB 32) (PB 32), .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA))) :
    Comp pqAtomicOps m.AI.toIface [.prod σR shA, (authCodec S).Q] (.prod (authCodec S).R (.prod σR shA)) :=
  dispatchAuthQ (.var (.succ .zero))
    (shadowArmC (sh := shA) (prfBaseArmC m S getMstE setMstE (fun mst x => m5InitPrin1KeyB checkAuth Fu.K_on mst x)))
    (shadowArmC (sh := shA) (prfBaseArmC m S getMstE setMstE (fun mst x => m5CorruptB checkAuth Fu.K_on mst x)))
    (shadowArmC (sh := shA) (prfBaseArmC m S getMstE setMstE (fun mst x => m5GenSpkB checkAuth Fu.K_on mst x)))
    (shadowArmC (sh := shA) (prfBaseArmC m S getMstE setMstE (fun mst x => m5GenOpkB checkAuth Fu.K_on mst x)))
    (aSend true) (aSend false) (aRecv true) (aRecv false) aRo aRoRoot
    (shadowArmC (sh := shA) (.ret (I := m.AI.toIface) (.pair aNoneAtomicE .v1)))
    (shadowArmC (sh := shA) (prfBaseArmC m S getMstE setMstE (fun mst x => m5RegisterB checkAuth mst x)))

private abbrev prfDomPost {S : Setup} {σ : Ty pqAtomicSig} (w : ℕ) (b : QueryBudget) (k : ℕ)
    (stW : NatB → RShp σ) (t : AuthQuery S) (v : (Ty.prod (authCodec S).R σ).denote) : Prop :=
  NoDhSecretsAuth v.1 ∧
    AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal 0 0 (prfN0 b (k + 1)) _ (stW n0N)) v.2 ∧
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 20000000 ∧
    (authQueryKind t = 1 → (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 3000)

private abbrev prfOnWork (b : QueryBudget) (n cOnNum : ℕ) : ℕ :=
  min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
    (8800 * cOnNum + 4000000000 * (authKindCounts b 0 + 1) + 5800000000 + 150 * (n + 1))

private abbrev prfOffWork (b : QueryBudget) (n cOffNum : ℕ) : ℕ :=
  min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (10800 * cOffNum + 30 * (n + 1) + 400000000)

private abbrev prfDomWork {S : Setup} (b : QueryBudget) (n cOnNum cOffNum : ℕ) (t : AuthQuery S) : ℕ :=
  if (authGame S).kind t = 0 then prfOnWork b n cOnNum else prfOffWork b n cOffNum

private abbrev PrfHonPost {S : Setup} {σ : Ty pqAtomicSig} (w n : ℕ) (stH : NatB → RShp σ)
    (t : AuthQuery S) (v : (Ty.prod (authCodec S).R σ).denote) : Prop :=
  (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
  ∃ N1, AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal (n / 18) 0 N1 _ (stH n0N)) v.2

private abbrev RecvHonPrem {S : Setup} (b : QueryBudget) (w n c : ℕ) (t : AuthQuery S)
    (msg : PreKeyMsg) (xv : authRecvQAtomicTy.denote) : Prop :=
  AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ recvShW) xv ∧
  msg.aeadCt.length ≤ n / 9 ∧
  (∀ M', msg.aeadCt.length ≤ M' → 165 ≤ msg.hdr.kemCt.length →
    AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal M' 0 (prfN0 b c) _ recvShH) xv) ∧
  (msg.hdr.kemCt.length < 165 →
    AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ recvShShortH) xv) ∧
  (165 ≤ msg.hdr.kemCt.length → ∀ (M' : ℕ) (rv : (authCodec S).R.denote),
    M' = max (n / 18) msg.aeadCt.length →
    AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal M' 0 (prfN0 b c) _ (respRecvOutH S)) rv →
    (BitCodec.encode ((authCodec S).rdec t rv)).length ≤ n) ∧
  ValFitsW w sEnc authRecvQAtomicTy xv

private structure RoArmOk {F : M5PrfFlavor} (m : PrfMode F) (S : Setup)
    (σR : Ty pqAtomicSig) (stW stH : NatB → RShp σR)
    (inpTy : Ty pqAtomicSig) (inpS : RShp inpTy)
    (arm : AuthKindFuels → Comp pqAtomicOps m.AI.toIface [inpTy, .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA))) : Prop where
  dom : ∀ {w N0 : ℕ} {Fu : AuthKindFuels}, RegimeCtx w 0 N0 Fu → 4096 ≤ N0 →
    ∀ (inp : inpTy.denote) (s : (Ty.prod σR shA).denote) (qv : (authCodec S).Q.denote),
    ValFitsW w sEnc inpTy inp → ValFitsW w sEnc (.prod σR shA) s → ValFitsW w sEnc (authCodec S).Q qv →
    AbsVal.Sat pqBaseAbs w inpTy (RShp.toAbsVal 0 0 N0 _ inpS) inp →
    AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal 0 0 N0 _ (stW n0N, prfIdealShpW n0N)) s →
    AbsVal.Sat pqBaseAbs w (authCodec S).Q (RShp.toAbsVal 0 0 N0 _ (authQueryOffShpC S)) qv →
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (arm Fu) (.cons inp (.cons s (.cons qv .nil)))
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ respOffOutW) u.1 ∧
        AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal 0 0 N0 _ (stW nNext, prfIdealShpW nNext)) u.2)
      (600000 + 16000000 * (2 * bits Fu.K_cap + 2))
  short : ∀ {Fu : AuthKindFuels} (inp : inpTy.denote) (s : (Ty.prod σR shA).denote)
    (qv : (authCodec S).Q.denote),
    compQFit m.shortAns m.shortQ (arm Fu) (.cons inp (.cons s (.cons qv .nil)))
  hon : ∀ {w M N0 : ℕ} {Fu : AuthKindFuels}, RegimeCtx w M N0 Fu → 4096 ≤ N0 →
    ∀ (inp : inpTy.denote) (s : (Ty.prod σR shA).denote) (qv : (authCodec S).Q.denote),
    ValFitsW w sEnc inpTy inp → ValFitsW w sEnc (.prod σR shA) s → ValFitsW w sEnc (authCodec S).Q qv →
    AbsVal.Sat pqBaseAbs w inpTy (RShp.toAbsVal M 0 N0 _ inpS) inp →
    AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal M 0 N0 _ (stH n0N, prfIdealShpH n0N)) s →
    AbsVal.Sat pqBaseAbs w (authCodec S).Q (RShp.toAbsVal M 0 N0 _ (authQueryOffShpC S)) qv →
    ∀ u ∈ gsupp m.AI.toIface m.honAns (wireEval (arm Fu) (.cons inp (.cons s (.cons qv .nil)))),
      AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal M 0 N0 _ (respBaseOutH S)) u.1 ∧
      AbsVal.Sat pqBaseAbs w (.prod σR shA) (RShp.toAbsVal M 0 N0 _ (stH nNext, prfIdealShpH nNext)) u.2

private structure PrfFamily (F : M5PrfFlavor) (m : PrfMode F) (S : Setup) where
  σR : Ty pqAtomicSig
  stW : NatB → RShp σR
  stH : NatB → RShp σR
  checkAuth : Bool
  hWNext : RShp.le σR (stW n0N) (stW nNext) = true
  hHNext : RShp.le σR (stH n0N) (stH nNext) = true
  hWLe : RShp.leShift 1560 (.prod σR shA) (stW nNext, prfIdealShpW nNext) (stW n0N, prfIdealShpW n0N) = true
  hWNoM : RShp.noM (.prod σR shA) (stW n0N, prfIdealShpW n0N) = true
  hWCaps : RShp.capsOk (.prod σR shA) (stW n0N, prfIdealShpW n0N) = true
  hHLe : RShp.leShift 1560 (.prod σR shA) (stH nNext, prfIdealShpH nNext) (stH n0N, prfIdealShpH n0N) = true
  hHCaps : RShp.capsOk (.prod σR shA) (stH n0N, prfIdealShpH n0N) = true
  hNatLe : rshpNatLeB (.prod σR shA) (stW n0N, prfIdealShpW n0N) (stH n0N, prfIdealShpH n0N) = true
  getMstE : ∀ {Γ}, Expr pqAtomicOps Γ σR → Expr pqAtomicOps Γ authM5AtomicTy
  setMstE : ∀ {Γ}, Expr pqAtomicOps Γ σR → Expr pqAtomicOps Γ authM5AtomicTy → Expr pqAtomicOps Γ σR
  getMstE_fits : ∀ {w} {arg : PT} {ρ : Env [embedTy arg, σR, authQueryAtomicTy]},
    exprFitsW w sEnc (getMstE .v1) ρ
  getMstE_work : ∀ {w} {arg : PT} {ρ : Env [embedTy arg, σR, authQueryAtomicTy]},
    exprWork (pqAuthEMF w).opX (getMstE .v1) ρ = 0
  setMstE_fits : ∀ {w} {arg : PT}
    {ρ : Env [.prod authRespAtomicTy authM5AtomicTy, embedTy arg, σR, authQueryAtomicTy]},
    exprFitsW w sEnc (setMstE .v2 (.snd .v0)) ρ
  setMstE_work : ∀ {w} {arg : PT}
    {ρ : Env [.prod authRespAtomicTy authM5AtomicTy, embedTy arg, σR, authQueryAtomicTy]},
    exprWork (pqAuthEMF w).opX (setMstE .v2 (.snd .v0)) ρ = 0
  getMst_fit : ∀ {w} {arg : PT} {av : (embedTy arg).denote} {sR : σR.denote}
    {qv : authQueryAtomicTy.denote}, ValFitsW w sEnc σR sR →
    ValFitsW w sEnc authM5AtomicTy ((getMstE .v1).eval (.cons av (.cons sR (.cons qv .nil))))
  getMst_satW : ∀ {w N0} {arg : PT} {av : (embedTy arg).denote} {sR : σR.denote}
    {qv : authQueryAtomicTy.denote},
    AbsVal.Sat pqBaseAbs w σR (RShp.toAbsVal 0 0 N0 _ (stW n0N)) sR →
    AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal 0 0 N0 _ (prfM5StShpW n0N))
      ((getMstE .v1).eval (.cons av (.cons sR (.cons qv .nil))))
  getMst_satH : ∀ {w M N0} {arg : PT} {av : (embedTy arg).denote} {sR : σR.denote}
    {qv : authQueryAtomicTy.denote},
    AbsVal.Sat pqBaseAbs w σR (RShp.toAbsVal M 0 N0 _ (stH n0N)) sR →
    AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpH n0N))
      ((getMstE .v1).eval (.cons av (.cons sR (.cons qv .nil))))
  setMst_satW : ∀ {w N0} {arg : PT} {p : (Ty.prod authRespAtomicTy authM5AtomicTy).denote}
    {av : (embedTy arg).denote} {sR : σR.denote} {qv : authQueryAtomicTy.denote},
    AbsVal.Sat pqBaseAbs w σR (RShp.toAbsVal 0 0 N0 _ (stW n0N)) sR →
    AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal 0 0 N0 _ (prfM5StShpW nNext)) p.2 →
    AbsVal.Sat pqBaseAbs w σR (RShp.toAbsVal 0 0 N0 _ (stW nNext))
      ((setMstE .v2 (.snd .v0)).eval (.cons p (.cons av (.cons sR (.cons qv .nil)))))
  setMst_satH : ∀ {w M N0} {arg : PT} {p : (Ty.prod authRespAtomicTy authM5AtomicTy).denote}
    {av : (embedTy arg).denote} {sR : σR.denote} {qv : authQueryAtomicTy.denote},
    AbsVal.Sat pqBaseAbs w σR (RShp.toAbsVal M 0 N0 _ (stH n0N)) sR →
    AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpH nNext)) p.2 →
    AbsVal.Sat pqBaseAbs w σR (RShp.toAbsVal M 0 N0 _ (stH nNext))
      ((setMstE .v2 (.snd .v0)).eval (.cons p (.cons av (.cons sR (.cons qv .nil)))))
  aRo : AuthKindFuels →
    Comp pqAtomicOps m.AI.toIface [PB 192, .prod σR shA, authQueryAtomicTy] (.prod (authCodec S).R (.prod σR shA))
  aRoRoot : AuthKindFuels →
    Comp pqAtomicOps m.AI.toIface [.prod (PB 32) (PB 32), .prod σR shA, authQueryAtomicTy]
      (.prod (authCodec S).R (.prod σR shA))
  roOk : RoArmOk m S σR stW stH (PB 192) bMaxM aRo
  roRtOk : RoArmOk m S σR stW stH (.prod (PB 32) (PB 32)) (bMaxM, bMaxM) aRoRoot

private abbrev PrfFamily.σH {F : M5PrfFlavor} {m : PrfMode F} {S : Setup}
    (fam : PrfFamily F m S) : Ty pqAtomicSig :=
  .prod fam.σR shA

private abbrev PrfFamily.stHW {F : M5PrfFlavor} {m : PrfMode F} {S : Setup}
    (fam : PrfFamily F m S) (nL : NatB) : RShp fam.σH :=
  (fam.stW nL, prfIdealShpW nL)

private abbrev PrfFamily.stHH {F : M5PrfFlavor} {m : PrfMode F} {S : Setup}
    (fam : PrfFamily F m S) (nL : NatB) : RShp fam.σH :=
  (fam.stH nL, prfIdealShpH nL)

private abbrev PrfFamily.ArmDomOk {F : M5PrfFlavor} {m : PrfMode F} {S : Setup}
    (fam : PrfFamily F m S) {argTy : Ty pqAtomicSig} (argS : RShp argTy) (c0 cOn cRo : ℕ)
    (arm : Bool → Comp pqAtomicOps m.AI.toIface [argTy, fam.σH, (authCodec S).Q]
      (.prod (authCodec S).R fam.σH))
    (b : QueryBudget) (w k : ℕ) (s : fam.σH.denote) (t : AuthQuery S) : Prop :=
  ∀ (opk : Bool) (xv : argTy.denote),
    RegimeCtx w 0 (prfN0 b k) (AuthKindFuels.ofBudget S b) → 4096 ≤ prfN0 b k →
    ValFitsW w sEnc fam.σH s → ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) →
    ValFitsW w sEnc argTy xv →
    AbsVal.Sat pqBaseAbs w argTy (RShp.toAbsVal 0 0 (prfN0 b k) _ argS) xv →
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (arm opk)
      (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ prfRespOnOutW) u.1 ∧
        AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal 0 0 (prfN0 b k) _ (fam.stHW nNext)) u.2)
      (c0 + cOn * (AuthKindFuels.ofBudget S b).K_on + cRo * (AuthKindFuels.ofBudget S b).K_ro +
        25000000 * (2 * bits (AuthKindFuels.ofBudget S b).K_cap + 2))

private abbrev PrfFamily.ArmShortOk {F : M5PrfFlavor} {m : PrfMode F} {S : Setup}
    (fam : PrfFamily F m S) {argTy : Ty pqAtomicSig} (argS : RShp argTy)
    (arm : Bool → Comp pqAtomicOps m.AI.toIface [argTy, fam.σH, (authCodec S).Q]
      (.prod (authCodec S).R fam.σH))
    (b : QueryBudget) (w k : ℕ) (s : fam.σH.denote) (t : AuthQuery S) : Prop :=
  ∀ (opk : Bool) (xv : argTy.denote),
    RegimeCtx w 0 (prfN0 b k) (AuthKindFuels.ofBudget S b) → 4096 ≤ prfN0 b k →
    ValFitsW w sEnc fam.σH s → ValFitsW w sEnc argTy xv →
    AbsVal.Sat pqBaseAbs w argTy (RShp.toAbsVal 0 0 (prfN0 b k) _ argS) xv →
    compQFit m.shortAns m.shortQ (arm opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))

private abbrev PrfFamily.SendHonOk {F : M5PrfFlavor} {m : PrfMode F} {S : Setup}
    (fam : PrfFamily F m S)
    (arm : Bool → Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, fam.σH, (authCodec S).Q]
      (.prod (authCodec S).R fam.σH))
    (b : QueryBudget) (w n c : ℕ) (s : fam.σH.denote) (t : AuthQuery S) : Prop :=
  ∀ (opk : Bool) (xv : authSendQAtomicTy.denote),
    RegimeCtx w (n / 18) (prfN0 b c) (AuthKindFuels.ofBudget S b) → 4096 ≤ prfN0 b c →
    AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (fam.stHH n0N)) s →
    ValFitsW w sEnc fam.σH s → ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) →
    (xv.2.2.2.1.length = xv.2.2.2.2.length →
      AbsVal.Sat pqBaseAbs w authSendQAtomicTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ sendShH) xv) →
    ValFitsW w sEnc authSendQAtomicTy xv →
    ∀ v ∈ gsupp m.AI.toIface m.honAns
      (wireEval (arm opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      PrfHonPost w n fam.stHH t v

private abbrev PrfFamily.RecvHonOk {F : M5PrfFlavor} {m : PrfMode F} {S : Setup}
    (fam : PrfFamily F m S)
    (arm : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, fam.σH, (authCodec S).Q]
      (.prod (authCodec S).R fam.σH))
    (b : QueryBudget) (w n c : ℕ) (s : fam.σH.denote) (t : AuthQuery S) : Prop :=
  ∀ (opk : Bool) (msg : PreKeyMsg) (xv : authRecvQAtomicTy.denote),
    RegimeCtx w (n / 18) (prfN0 b c) (AuthKindFuels.ofBudget S b) → 4096 ≤ prfN0 b c →
    AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (fam.stHH n0N)) s →
    ValFitsW w sEnc fam.σH s → ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) →
    RecvHonPrem b w n c t msg xv →
    ∀ v ∈ gsupp m.AI.toIface m.honAns
      (wireEval (arm opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      PrfHonPost w n fam.stHH t v

private abbrev PrfFamily.dispatchC {F : M5PrfFlavor} {m : PrfMode F} {S : Setup}
    (fam : PrfFamily F m S) (Fu : AuthKindFuels)
    (aSend : Bool → Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, fam.σH, (authCodec S).Q]
      (.prod (authCodec S).R fam.σH))
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, fam.σH, (authCodec S).Q]
      (.prod (authCodec S).R fam.σH)) :
    Comp pqAtomicOps m.AI.toIface [fam.σH, (authCodec S).Q] (.prod (authCodec S).R fam.σH) :=
  prfDispatchC m S fam.checkAuth fam.getMstE fam.setMstE Fu aSend aRecv (fam.aRo Fu) (fam.aRoRoot Fu)

private theorem PrfFamily.baseOk {F : M5PrfFlavor} {m : PrfMode F} {S : Setup}
    (fam : PrfFamily F m S) {w M N0 cap : ℕ}
    {A : AnsPred m.AI.toIface} {Q : ∀ g : m.AI.toIface.Tag, (m.AI.toIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps m.AI.toIface} (hWopX : W.f = (pqAuthEMF w).opX)
    (respS : RShp authRespAtomicTy) (mstSNext : RShp authM5AtomicTy) (stSNext : RShp fam.σR)
    (shS0 shSNext : RShp shA) (hShNext : RShp.le shA shS0 shSNext = true)
    {arg : PT} (step : BaseStep arg)
    (av : (embedTy arg).denote) (s : fam.σH.denote) (qv : (authCodec S).Q.denote)
    (hF : EnvFitsW w sEnc (.cons av (.cons s (.cons qv .nil))))
    (hShS : AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal M 0 N0 _ shS0) s.2)
    (hStep : CompOkAt m.AI.toIface w A Q W (m.rawLiftPrim1 (m5Step1 step))
      (.cons ((fam.getMstE .v1).eval (.cons av (.cons s.1 (.cons qv .nil))), av) .nil)
      (fun y => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respS) y.1 ∧
        AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ mstSNext) y.2) cap)
    (hSet : ∀ p : (Ty.prod authRespAtomicTy authM5AtomicTy).denote,
      AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ mstSNext) p.2 →
      AbsVal.Sat pqBaseAbs w fam.σR (RShp.toAbsVal M 0 N0 _ stSNext)
        ((fam.setMstE .v2 (.snd .v0)).eval (.cons p (.cons av (.cons s.1 (.cons qv .nil)))))) :
    CompOkAt m.AI.toIface w A Q W
      (shadowArmC (sh := shA) (prfBaseArmC m S fam.getMstE fam.setMstE step))
      (.cons av (.cons s (.cons qv .nil)))
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respS) u.1 ∧
        AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal M 0 N0 _ (stSNext, shSNext)) u.2) cap := by
  let ρ0 : Env [embedTy arg, fam.σR, authQueryAtomicTy] := .cons av (.cons s.1 (.cons qv .nil))
  have hF0 : EnvFitsW w sEnc ρ0 := ⟨hF.1, hF.2.1.1, hF.2.2⟩
  have hArm : CompOkAt m.AI.toIface w A Q W (prfBaseArmC m S fam.getMstE fam.setMstE step) ρ0
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respS) u.1 ∧
        AbsVal.Sat pqBaseAbs w fam.σR (RShp.toAbsVal M 0 N0 _ stSNext) u.2) cap :=
    compOkAt_mono
      (compOkAt_bind (w1 := cap) (w2 := 0) hF0
        (m.liftPrim1_ok (m5Step1 step) (.pair (fam.getMstE .v1) .v0) ρ0 hF0 ⟨fam.getMstE_fits, trivial⟩
          (by
            dsimp only [exprWork]
            rw [hWopX]
            exact (Nat.add_zero _).trans fam.getMstE_work)
          hStep)
        fun p _ hp => compOkAt_ret (cap := 0) ⟨trivial, fam.setMstE_fits⟩
          (P := fun (u : (Ty.prod (authCodec S).R fam.σR).denote) =>
            AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respS) u.1 ∧
            AbsVal.Sat pqBaseAbs w fam.σR (RShp.toAbsVal M 0 N0 _ stSNext) u.2)
          ⟨hp.1, hSet p hp.2⟩ (by
            change exprWork W.f (.fst .v0) _ + exprWork W.f (fam.setMstE .v2 (.snd .v0)) _ ≤ 0
            rw [hWopX, fam.setMstE_work]
            exact Nat.le_refl 0))
      (fun _ h => h) (Nat.add_zero cap).le
  exact compOkAt_mono (compOkAt_shadowArmC _ av s.1 s.2 (.cons qv .nil) hF hArm)
    (fun u hu => ⟨hu.1.1, ⟨hu.1.2, hu.2.symm ▸ sat_rshp_le hShNext hShS⟩⟩) le_rfl

private theorem PrfFamily.baseDom {F : M5PrfFlavor} {m : PrfMode F} {S : Setup}
    (fam : PrfFamily F m S) {w N0 : ℕ} {Fu : AuthKindFuels} (hCtx : RegimeCtx w 0 N0 Fu)
    (hN : 4096 ≤ N0) {arg : PT} {ts : List FuelTag} {argS : RShp (embedTy arg)} {c0 : ℕ}
    (step : BaseStep arg) (hCert : BaseStepCert S Fu arg step ts argS c0) (hSm : TagsSmall N0 ts)
    (av : (embedTy arg).denote) (s : fam.σH.denote) (qv : (authCodec S).Q.denote)
    (hFav : ValFitsW w sEnc (embedTy arg) av) (hFs : ValFitsW w sEnc fam.σH s)
    (hFq : ValFitsW w sEnc (authCodec S).Q qv)
    (hAv : AbsVal.Sat pqBaseAbs w (embedTy arg) (RShp.toAbsVal 0 0 N0 _ argS) av)
    (hS : AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal 0 0 N0 _ (fam.stHW n0N)) s) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (shadowArmC (sh := shA) (prfBaseArmC m S fam.getMstE fam.setMstE step))
      (.cons av (.cons s (.cons qv .nil)))
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) u.1 ∧
        AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal 0 0 N0 _ (fam.stHW nNext)) u.2) c0 :=
  fam.baseOk (m.siteD_opX _) prfRespOnOutW (prfM5StShpW nNext) (fam.stW nNext)
    (prfIdealShpW n0N) (prfIdealShpW nNext) le_idealW_nNext step av s qv ⟨hFav, hFs, hFq, trivial⟩ hS.2
    (m.certMkDom2 hCtx (Nat.zero_le _) hN (m.toMk_rawLiftPrim1 _) hCert.dom hCert.caps hSm hCert.lits
      (.cons ((fam.getMstE .v1).eval (.cons av (.cons s.1 (.cons qv .nil))), av) .nil)
      ⟨⟨fam.getMst_fit hFs.1, hFav⟩, trivial⟩ ⟨⟨fam.getMst_satW hS.1, hAv⟩, trivial⟩ (work0_le le_rfl))
    (fun _ hp2 => fam.setMst_satW hS.1 hp2)

private theorem PrfFamily.baseShort {F : M5PrfFlavor} {m : PrfMode F} {S : Setup}
    (fam : PrfFamily F m S) {w N0 : ℕ} {Fu : AuthKindFuels} (hCtx : RegimeCtx w 0 N0 Fu)
    (hN : 4096 ≤ N0) {arg : PT} {ts : List FuelTag} {argS : RShp (embedTy arg)} {c0 : ℕ}
    (step : BaseStep arg) (hCert : BaseStepCert S Fu arg step ts argS c0) (hSm : TagsSmall N0 ts)
    (av : (embedTy arg).denote) (s : fam.σH.denote) (qv : (authCodec S).Q.denote)
    (hFav : ValFitsW w sEnc (embedTy arg) av) (hFs : ValFitsW w sEnc fam.σH s)
    (hAv : AbsVal.Sat pqBaseAbs w (embedTy arg) (RShp.toAbsVal 0 0 N0 _ argS) av)
    (hS : AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal 0 0 N0 _ (fam.stHW n0N)) s) :
    compQFit m.shortAns m.shortQ
      (shadowArmC (sh := shA) (prfBaseArmC m S fam.getMstE fam.setMstE step))
      (.cons av (.cons s (.cons qv .nil))) :=
  compQFit_shadowArmC_gen _ av s.1 s.2 (.cons qv .nil)
    ⟨m.liftPrim1_qfit (m5Step1 step) (.pair (fam.getMstE .v1) .v0) _
      (m.certMkShort hCtx (Nat.zero_le _) hN (m.toMk_rawLiftPrim1 _) hCert.short hCert.caps hSm hCert.lits
        (.cons ((fam.getMstE .v1).eval (.cons av (.cons s.1 (.cons qv .nil))), av) .nil)
        ⟨⟨fam.getMst_fit hFs.1, hFav⟩, trivial⟩ ⟨⟨fam.getMst_satW hS.1, hAv⟩, trivial⟩),
      fun _ _ => trivial⟩

private theorem PrfFamily.baseHon {F : M5PrfFlavor} {m : PrfMode F} {S : Setup}
    (fam : PrfFamily F m S) {w M N0 : ℕ} {Fu : AuthKindFuels} (hCtx : RegimeCtx w M N0 Fu)
    (hN : 4096 ≤ N0) {arg : PT} {ts : List FuelTag} {argS : RShp (embedTy arg)} {c0 : ℕ}
    (step : BaseStep arg) (hCert : BaseStepCert S Fu arg step ts argS c0) (hSm : TagsSmall N0 ts)
    (av : (embedTy arg).denote) (s : fam.σH.denote) (qv : (authCodec S).Q.denote)
    (hFav : ValFitsW w sEnc (embedTy arg) av) (hFs : ValFitsW w sEnc fam.σH s)
    (hFq : ValFitsW w sEnc (authCodec S).Q qv)
    (hAv : AbsVal.Sat pqBaseAbs w (embedTy arg) (RShp.toAbsVal M 0 N0 _ argS) av)
    (hS : AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal M 0 N0 _ (fam.stHH n0N)) s) :
    ∀ u ∈ gsupp m.AI.toIface m.honAns
      (wireEval (shadowArmC (sh := shA) (prfBaseArmC m S fam.getMstE fam.setMstE step))
        (.cons av (.cons s (.cons qv .nil)))),
      AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal M 0 N0 _ (respBaseOutH S)) u.1 ∧
      AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal M 0 N0 _ (fam.stHH nNext)) u.2 := by
  obtain ⟨_, hMk⟩ := m.certMkHon2 hCtx hN (m.toMk_rawLiftPrim1 (m5Step1 step)) hCert.hon hCert.caps hSm hCert.lits
    (.cons ((fam.getMstE .v1).eval (.cons av (.cons s.1 (.cons qv .nil))), av) .nil)
    ⟨⟨fam.getMst_fit hFs.1, hFav⟩, trivial⟩ ⟨⟨fam.getMst_satH hS.1, hAv⟩, trivial⟩
  exact (fam.baseOk (m.honSiteD_opX _) (respBaseOutH S) (prfM5StShpH nNext) (fam.stH nNext)
    (prfIdealShpH n0N) (prfIdealShpH nNext) le_idealH_nNext step av s qv ⟨hFav, hFs, hFq, trivial⟩ hS.2
    hMk (fun _ hp2 => fam.setMst_satH hS.1 hp2)).2.1

private theorem PrfFamily.dispatchDom {F : M5PrfFlavor} {m : PrfMode F} {S : Setup}
    (fam : PrfFamily F m S) {b : QueryBudget} {w n k cOnNum cOffNum : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    (hcOn :
      let Fu := AuthKindFuels.ofBudget S b
      180000 + 825 * Fu.K_ro + 8500 * bits Fu.K_cap ≤ cOnNum)
    (hcOff :
      let Fu := AuthKindFuels.ofBudget S b
      4420 * bits Fu.K_cap + 1750 ≤ cOffNum)
    (aSend : Bool → Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, fam.σH, (authCodec S).Q]
      (.prod (authCodec S).R fam.σH))
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, fam.σH, (authCodec S).Q]
      (.prod (authCodec S).R fam.σH))
    (s : fam.σH.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal 0 0 (prfN0 b k) _ (fam.stHW n0N)) s)
    (hSend : fam.ArmDomOk sendShW 3911000000 140000000 230000 aSend b w k s t)
    (hRecv : fam.ArmDomOk recvShW 4451000000 900000000 200000 aRecv b w k s t) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (fam.dispatchC (AuthKindFuels.ofBudget S b) aSend aRecv)
      (.cons s (.cons ((authCodec S).qenc t) .nil)) (prfDomPost w b k fam.stHW t)
      (prfDomWork b n cOnNum cOffNum t) := by
  dsimp only [PrfFamily.dispatchC]
  let Fu := AuthKindFuels.ofBudget S b
  let N0 := prfN0 b k
  have hCtx : RegimeCtx w 0 N0 Fu := prf_ctx hs (Nat.zero_le _) (by
    clear * - hk
    omega)
  have hN32 : 2 ^ 32 ≤ N0 := prfN0_ge32 b k
  have hN : 4096 ≤ N0 := (by decide : 4096 ≤ 2 ^ 32).trans hN32
  have hStepN : N0 + 1560 ≤ prfN0 b (k + 1) := prfN0_step b k
  have hFs := valFitsW_of_sat_rshp hCtx fam.hWCaps hS
  have hFq := auth_q_fit hs hq
  have hBC := baseStepCerts_ok S Fu fam.checkAuth
  have hTags := tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) true
  have hOnPost : ∀ v, (AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) v.1 ∧
      AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal 0 0 N0 _ (fam.stHW nNext)) v.2) →
      (authGame S).kind t = 0 → prfDomPost w b k fam.stHW t v := fun v hv hk0 =>
    let hL := prfRespOnOutW_noDh_and_len t hv.1
    ⟨hL.1, sat_rshp_step fam.hWLe fam.hWNoM hStepN hv.2, hL.2, fun hk1 => by
      have : (authGame S).kind t = authQueryKind t := rfl
      omega⟩
  have hOffPost : ∀ v, (AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ respOffOutW) v.1 ∧
      AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal 0 0 N0 _ (fam.stHW nNext)) v.2) →
      prfDomPost w b k fam.stHW t v := fun v hv =>
    let hL := respOffOutW_noDh_and_len t hv.1
    ⟨hL.1, sat_rshp_step fam.hWLe fam.hWNoM hStepN hv.2, hL.2.trans (by decide), fun _ => hL.2.trans (by decide)⟩
  have hBaseW : ∀ {c0 : ℕ}, c0 ≤ 85000000 → c0 ≤ prfOnWork b n cOnNum := fun {c0} hc0 =>
    (prf_on_work_le S b n cOnNum hcOn (c0 := c0) (cOn := 0) (cRo := 0) (cCap := 0)
      (hc0.trans (by decide)) (by decide) (by decide) (by decide)).trans' (by
        simp only [Nat.zero_mul, Nat.add_zero]
        exact le_rfl)
  have hOnW := prf_on_work_le S b n cOnNum hcOn (c0 := 4451000000) (cOn := 900000000)
    (cRo := 200000) (cCap := 25000000) (by decide) (by decide) (by decide) (by decide)
  have hSendW := prf_on_work_le S b n cOnNum hcOn (c0 := 3911000000) (cOn := 140000000)
    (cRo := 230000) (cCap := 25000000) (by decide) (by decide) (by decide) (by decide)
  have hOffW := prf_off_work_le S b n cOffNum hcOff (c0 := 600000) (cCap := 16000000) (by decide) (by decide)
  have hFof {q'} (heq : t = q') : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc q') := heq ▸ hFq
  have hqOf {q'} (heq : t = q') : ((authGame S).encQ q').length ≤ n := heq ▸ hq
  have hQof {q'} (heq : t = q') (hk0 : (authGame S).kind q' = 0) :=
    authQueryOnShp_sat (w := w) (nQ := 2 ^ 20) (idx := 0) hs.2.2.2.1 hN32 q' hk0 ((hqOf heq).trans hs.2.2.1)
  have hOffOf {q'} (heq : t = q') (hk1 : (authGame S).kind q' = 1) :=
    authQueryOffShpC_sat (w := w) (nQ := 2 ^ 20) (idx := 0) (N0 := N0) (M := 0) le_rfl q' hk1
      ((hqOf heq).trans hs.2.2.1)
  have hOn {Γ} {c : Comp pqAtomicOps m.AI.toIface Γ (.prod (authCodec S).R fam.σH)} {ρ w0}
      (hk0 : (authGame S).kind t = 0)
      (hc : CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) c ρ
        (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) u.1 ∧
          AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal 0 0 N0 _ (fam.stHW nNext)) u.2) w0)
      (hw : w0 ≤ prfOnWork b n cOnNum) :
      CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) c ρ (prfDomPost w b k fam.stHW t)
        (prfDomWork b n cOnNum cOffNum t) := by
    dsimp only [prfDomWork]
    simp only [hk0, ↓reduceIte]
    exact compOkAt_mono hc (fun v hv => hOnPost v hv hk0) hw
  have hOff {Γ} {c : Comp pqAtomicOps m.AI.toIface Γ (.prod (authCodec S).R fam.σH)} {ρ}
      (hk1 : (authGame S).kind t = 1)
      (hc : CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) c ρ
        (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ respOffOutW) u.1 ∧
          AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal 0 0 N0 _ (fam.stHW nNext)) u.2)
        (600000 + 16000000 * (2 * bits Fu.K_cap + 2))) :
      CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) c ρ (prfDomPost w b k fam.stHW t)
        (prfDomWork b n cOnNum cOffNum t) := by
    dsimp only [prfDomWork]
    rw [ite_eq_right (hk1 ▸ Nat.one_ne_zero)]
    exact compOkAt_mono hc hOffPost hOffW
  have hBase {arg : PT} {ts : List FuelTag} {argS : RShp (embedTy arg)} {c0 : ℕ}
      {step : BaseStep arg} (hC : BaseStepCert S Fu arg step ts argS c0) (hSm : TagsSmall N0 ts)
      (hc0 : c0 ≤ 85000000) (av : (embedTy arg).denote) (hFav : ValFitsW w sEnc (embedTy arg) av)
      (hAv : AbsVal.Sat pqBaseAbs w (embedTy arg) (RShp.toAbsVal 0 0 N0 _ argS) av)
      (hk0 : (authGame S).kind t = 0) :=
    hOn hk0 (fam.baseDom hCtx hN step hC hSm av s _ hFav hFs hFq hAv hS) (hBaseW hc0)
  refine compOkAt_dispatchAuthQ (sTy := fam.σH) (out := .prod (authCodec S).R fam.σH)
    _ _ _ _ _ _ _ _ _ _ _ _ s t (prfDomPost w b k fam.stHW t) _
    (fun u ht => hBase hBC.1 hTags.2.2.2.2.2.2.2.1 (by decide) u.val (hFof ht)
      (fin_sat_n0N hs.2.2.2.1.1 hN32 u) (ht ▸ rfl))
    (fun u ht => hBase hBC.2.1 hTags.2.2.2.2.2.2.2.2 (by decide) u.val (hFof ht)
      (fin_sat_n0N hs.2.2.2.1.1 hN32 u) (ht ▸ rfl))
    (fun u j ht => hBase hBC.2.2.1 hTags.2.2.2.2.2.2.2.2 (by decide) (u.val, j.val) (hFof ht)
      ⟨fin_sat_n0N hs.2.2.2.1.1 hN32 u, fin_sat_n0N hs.2.2.2.1.2.1 hN32 j⟩ (ht ▸ rfl))
    (fun u j o ht => hBase hBC.2.2.2.1 hTags.2.2.2.2.2.2.2.1 (by decide) (u.val, (j.val, o.val)) (hFof ht)
      ⟨fin_sat_n0N hs.2.2.2.1.1 hN32 u, fin_sat_n0N hs.2.2.2.1.2.1 hN32 j,
       fin_sat_n0N hs.2.2.2.1.2.2.1 hN32 o⟩ (ht ▸ rfl))
    (fun _ _ _ _ _ ht => hOn (ht ▸ rfl) (hSend true _ hCtx hN hFs hFq (hFof ht) (hQof ht rfl)) hSendW)
    (fun _ _ _ _ _ ht => hOn (ht ▸ rfl) (hSend false _ hCtx hN hFs hFq (hFof ht) (hQof ht rfl)) hSendW)
    (fun _ _ _ _ ht => hOn (ht ▸ rfl) (hRecv true _ hCtx hN hFs hFq (hFof ht) (hQof ht rfl)) hOnW)
    (fun _ _ _ _ ht => hOn (ht ▸ rfl) (hRecv false _ hCtx hN hFs hFq (hFof ht) (hQof ht rfl)) hOnW)
    (fun sec ht => hOff (ht ▸ rfl) (fam.roOk.dom hCtx hN sec s _ (hFof ht) hFs hFq (hOffOf ht rfl) hS (ht ▸ hOffOf ht rfl)))
    (fun rk dh ht => hOff (ht ▸ rfl) (fam.roRtOk.dom hCtx hN (rk, dh) s _ (hFof ht) hFs hFq (hOffOf ht rfl) hS (ht ▸ hOffOf ht rfl)))
    (fun ht => hOn (ht ▸ rfl) (compOkAt_mono
      (compOkAt_shadowArmC (a := .unit) (σR := fam.σR) (sh := shA) (r := authRespAtomicTy)
        (.ret (I := m.AI.toIface) (.pair aNoneAtomicE .v1)) () s.1 s.2 (.cons ((authCodec S).qenc t) .nil)
        ⟨trivial, hFs, hFq, trivial⟩
        (compOkAt_ret (t := .prod authRespAtomicTy fam.σR) (cap := 0) ⟨trivial, trivial⟩
          (P := fun (u : (Ty.prod authRespAtomicTy fam.σR).denote) =>
            AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) u.1 ∧
            AbsVal.Sat pqBaseAbs w fam.σR (RShp.toAbsVal 0 0 N0 _ (fam.stW nNext)) u.2)
          ⟨trivial, sat_rshp_le fam.hWNext hS.1⟩ (by rfl)))
      (fun v hv => ⟨hv.1.1, ⟨hv.1.2, hv.2.symm ▸ sat_rshp_le le_idealW_nNext hS.2⟩⟩) le_rfl) (Nat.zero_le _))
    (fun sk ht => hBase hBC.2.2.2.2 trivial (by decide) sk (hFof ht)
      (registerKey_sat_bMaxM sk ((hqOf ht).trans hs.2.2.1)) (ht ▸ rfl))

private theorem PrfFamily.dispatchShort {F : M5PrfFlavor} {m : PrfMode F} {S : Setup}
    (fam : PrfFamily F m S) {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    (aSend : Bool → Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, fam.σH, (authCodec S).Q]
      (.prod (authCodec S).R fam.σH))
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, fam.σH, (authCodec S).Q]
      (.prod (authCodec S).R fam.σH))
    (s : fam.σH.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal 0 0 (prfN0 b k) _ (fam.stHW n0N)) s)
    (hSend : fam.ArmShortOk sendShW aSend b w k s t)
    (hRecv : fam.ArmShortOk recvShW aRecv b w k s t) :
    compQFit m.shortAns m.shortQ (fam.dispatchC (AuthKindFuels.ofBudget S b) aSend aRecv)
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  let Fu := AuthKindFuels.ofBudget S b
  let N0 := prfN0 b k
  have hCtx : RegimeCtx w 0 N0 Fu := prf_ctx hs (Nat.zero_le _) (by
    clear * - hk
    omega)
  have hN32 : 2 ^ 32 ≤ N0 := prfN0_ge32 b k
  have hN : 4096 ≤ N0 := (by decide : 4096 ≤ 2 ^ 32).trans hN32
  have hFs := valFitsW_of_sat_rshp hCtx fam.hWCaps hS
  have hFq := auth_q_fit hs hq
  have hBC := baseStepCerts_ok S Fu fam.checkAuth
  have hTags := tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) true
  have hFof {q'} (heq : t = q') : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc q') := heq ▸ hFq
  have hqOf {q'} (heq : t = q') : ((authGame S).encQ q').length ≤ n := heq ▸ hq
  have hQof {q'} (heq : t = q') (hk0 : (authGame S).kind q' = 0) :=
    authQueryOnShp_sat (w := w) (nQ := 2 ^ 20) (idx := 0) hs.2.2.2.1 hN32 q' hk0 ((hqOf heq).trans hs.2.2.1)
  refine compQFit_dispatchAuthQ (sTy := fam.σH) (out := .prod (authCodec S).R fam.σH)
    _ _ _ _ _ _ _ _ _ _ _ _ s t
    (fun u ht => fam.baseShort hCtx hN _ hBC.1 hTags.2.2.2.2.2.2.2.1 u.val s _
      (hFof ht) hFs (fin_sat_n0N hs.2.2.2.1.1 hN32 u) hS)
    (fun u ht => fam.baseShort hCtx hN _ hBC.2.1 hTags.2.2.2.2.2.2.2.2 u.val s _
      (hFof ht) hFs (fin_sat_n0N hs.2.2.2.1.1 hN32 u) hS)
    (fun u j ht => fam.baseShort hCtx hN _ hBC.2.2.1 hTags.2.2.2.2.2.2.2.2 (u.val, j.val) s _
      (hFof ht) hFs ⟨fin_sat_n0N hs.2.2.2.1.1 hN32 u, fin_sat_n0N hs.2.2.2.1.2.1 hN32 j⟩ hS)
    (fun u j o ht => fam.baseShort hCtx hN _ hBC.2.2.2.1 hTags.2.2.2.2.2.2.2.1
      (u.val, (j.val, o.val)) s _ (hFof ht) hFs
      ⟨fin_sat_n0N hs.2.2.2.1.1 hN32 u, fin_sat_n0N hs.2.2.2.1.2.1 hN32 j,
       fin_sat_n0N hs.2.2.2.1.2.2.1 hN32 o⟩ hS)
    (fun _ _ _ _ _ ht => hSend true _ hCtx hN hFs (hFof ht) (hQof ht rfl))
    (fun _ _ _ _ _ ht => hSend false _ hCtx hN hFs (hFof ht) (hQof ht rfl))
    (fun _ _ _ _ ht => hRecv true _ hCtx hN hFs (hFof ht) (hQof ht rfl))
    (fun _ _ _ _ ht => hRecv false _ hCtx hN hFs (hFof ht) (hQof ht rfl))
    (fun sec _ => fam.roOk.short sec s _)
    (fun rk dh _ => fam.roRtOk.short (rk, dh) s _)
    (fun _ => compQFit_shadowArmC_gen (a := .unit) (σR := fam.σR) (sh := shA) (r := (authCodec S).R)
      (.ret (I := m.AI.toIface) (.pair aNoneAtomicE .v1)) () s.1 s.2
      (.cons ((authCodec S).qenc t) .nil) trivial)
    (fun sk ht => fam.baseShort hCtx hN _ hBC.2.2.2.2 trivial sk s _ (hFof ht) hFs
      (registerKey_sat_bMaxM sk ((hqOf ht).trans hs.2.2.1)) hS)

private theorem PrfFamily.dispatchHon {F : M5PrfFlavor} {m : PrfMode F} {S : Setup}
    (fam : PrfFamily F m S) {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total)
    (aSend : Bool → Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, fam.σH, (authCodec S).Q]
      (.prod (authCodec S).R fam.σH))
    (aRecv : Bool → Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, fam.σH, (authCodec S).Q]
      (.prod (authCodec S).R fam.σH))
    (s : fam.σH.denote) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (hR : AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal 0 0 (prfN0 b c) _ (fam.stHW n0N)) s)
    (hH : ∃ N1, AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal (n / 18) 0 N1 _ (fam.stHH n0N)) s)
    (hSend : fam.SendHonOk aSend b w n c s t)
    (hRecv : fam.RecvHonOk aRecv b w n c s t) :
    ∀ v ∈ gsupp m.AI.toIface m.honAns (wireEval
      (fam.dispatchC (AuthKindFuels.ofBudget S b) aSend aRecv)
      (.cons s (.cons ((authCodec S).qenc t) .nil))), PrfHonPost w n fam.stHH t v := by
  obtain ⟨N1, hSN1⟩ := hH
  let Fu := AuthKindFuels.ofBudget S b
  let N0 := prfN0 b c
  have hS := sat_replace_N0_of_natLeB fam.σH _ _ fam.hNatLe _ hR hSN1
  have hCtx : RegimeCtx w (n / 18) N0 Fu := prf_ctx hs (prf_n_div18_le hs).2 (by
    clear * - hsum
    omega)
  have hN32 : 2 ^ 32 ≤ N0 := prfN0_ge32 b c
  have hN : 4096 ≤ N0 := (by decide : 4096 ≤ 2 ^ 32).trans hN32
  have hStepN : N0 + 1560 ≤ prfN0 b (c + 1) := prfN0_step b c
  have hFs := valFitsW_of_sat_rshp hCtx fam.hHCaps hS
  have hFq := auth_q_fit hs ht
  have hBC := baseStepCerts_ok S Fu fam.checkAuth
  have hTags := tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) true
  have hFof {q'} (heq : t = q') : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc q') := heq ▸ hFq
  have hqOf {q'} (heq : t = q') : ((authGame S).encQ q').length ≤ n := heq ▸ ht
  have hBaseRet : ∀ {rv : (authCodec S).R.denote} {st' : fam.σH.denote},
      AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal (n / 18) 0 N0 _ (respBaseOutH S)) rv →
      AbsVal.Sat pqBaseAbs w fam.σH (RShp.toAbsVal (n / 18) 0 N0 _ (fam.stHH nNext)) st' →
      PrfHonPost w n fam.stHH t (rv, st') :=
    fun {rv _} hr hs' => ⟨encode_rdec_le_of_respFitR hs.2.1 t ht rv (respBaseOutH_to_respFitR hr),
      ⟨prfN0 b (c + 1), sat_rshp_step_sameM fam.hHLe hStepN hs'⟩⟩
  have hBase {arg : PT} {ts : List FuelTag} {argS : RShp (embedTy arg)} {c0 : ℕ}
      {step : BaseStep arg} (hC : BaseStepCert S Fu arg step ts argS c0) (hSm : TagsSmall N0 ts)
      (av : (embedTy arg).denote) (hFav : ValFitsW w sEnc (embedTy arg) av)
      (hAv : AbsVal.Sat pqBaseAbs w (embedTy arg) (RShp.toAbsVal (n / 18) 0 N0 _ argS) av)
      {v} (hv : v ∈ gsupp m.AI.toIface m.honAns
        (wireEval (shadowArmC (sh := shA) (prfBaseArmC m S fam.getMstE fam.setMstE step))
          (.cons av (.cons s (.cons ((authCodec S).qenc t) .nil))))) : PrfHonPost w n fam.stHH t v :=
    let ⟨h1, h2⟩ := fam.baseHon hCtx hN step hC hSm av s _ hFav hFs hFq hAv hS v hv
    hBaseRet h1 h2
  have hRo {inpTy : Ty pqAtomicSig} {inpS : RShp inpTy} {arm} (hArm : RoArmOk m S fam.σR fam.stW fam.stH inpTy inpS arm)
      (inp : inpTy.denote) (hFinp : ValFitsW w sEnc inpTy inp)
      (hInp : AbsVal.Sat pqBaseAbs w inpTy (RShp.toAbsVal (n / 18) 0 N0 _ inpS) inp)
      (hSqv : AbsVal.Sat pqBaseAbs w (authCodec S).Q (RShp.toAbsVal (n / 18) 0 N0 _ (authQueryOffShpC S)) ((authCodec S).qenc t))
      {v} (hv : v ∈ gsupp m.AI.toIface m.honAns
        (wireEval (arm Fu) (.cons inp (.cons s (.cons ((authCodec S).qenc t) .nil))))) :
      PrfHonPost w n fam.stHH t v :=
    let ⟨h1, h2⟩ := hArm.hon hCtx hN inp s _ hFinp hFs hFq hInp hS hSqv v hv
    hBaseRet h1 h2
  refine gsupp_dispatchAuthQ (sTy := fam.σH) (out := .prod (authCodec S).R fam.σH)
    _ _ _ _ _ _ _ _ _ _ _ _ s t _
    (fun u hEq _ hv => hBase hBC.1 hTags.2.2.2.2.2.2.2.1 u.val (hFof hEq)
      (fin_sat_n0N hs.2.2.2.1.1 hN32 u) hv)
    (fun u hEq _ hv => hBase hBC.2.1 hTags.2.2.2.2.2.2.2.2 u.val (hFof hEq)
      (fin_sat_n0N hs.2.2.2.1.1 hN32 u) hv)
    (fun u j hEq _ hv => hBase hBC.2.2.1 hTags.2.2.2.2.2.2.2.2 (u.val, j.val) (hFof hEq)
      ⟨fin_sat_n0N hs.2.2.2.1.1 hN32 u, fin_sat_n0N hs.2.2.2.1.2.1 hN32 j⟩ hv)
    (fun u j o hEq _ hv => hBase hBC.2.2.2.1 hTags.2.2.2.2.2.2.2.1 (u.val, (j.val, o.val)) (hFof hEq)
      ⟨fin_sat_n0N hs.2.2.2.1.1 hN32 u, fin_sat_n0N hs.2.2.2.1.2.1 hN32 j,
       fin_sat_n0N hs.2.2.2.1.2.2.1 hN32 o⟩ hv)
    (fun u' i bu m0 m1 hEq v hv =>
      hSend true _ hCtx hN hS hFs hFq (fun hm => auth_sendQ_sat_hon hs hN32 ht (Or.inl ⟨i, hEq, rfl⟩) hm)
        (hFof hEq) v hv)
    (fun u' i bu m0 m1 hEq v hv =>
      hSend false _ hCtx hN hS hFs hFq (fun hm => auth_sendQ_sat_hon hs hN32 ht (Or.inr ⟨i, hEq, rfl⟩) hm)
        (hFof hEq) v hv)
    (fun k' j o msg hEq v hv =>
      let ⟨h1, h2, h3, h4, h5⟩ := auth_recvQ_sat_hon hs hN32 ht (Or.inl ⟨o, hEq, rfl⟩)
      hRecv true msg _ hCtx hN hS hFs hFq ⟨h1, h2, h3, h4, h5, hFof hEq⟩ v hv)
    (fun k' j l msg hEq v hv =>
      let ⟨h1, h2, h3, h4, h5⟩ := auth_recvQ_sat_hon hs hN32 ht (Or.inr ⟨l, hEq, rfl⟩)
      hRecv false msg _ hCtx hN hS hFs hFq ⟨h1, h2, h3, h4, h5, hFof hEq⟩ v hv)
    (fun sec hEq _ hv =>
      have hOff := authQueryOffShpC_sat (w := w) (nQ := 2 ^ 20) (idx := 0) (N0 := N0) (M := n / 18)
        le_rfl (.roQuery sec) rfl ((hqOf hEq).trans hs.2.2.1)
      hRo fam.roOk sec (hFof hEq) hOff (hEq ▸ hOff) hv)
    (fun rk dh hEq _ hv =>
      have hOff := authQueryOffShpC_sat (w := w) (nQ := 2 ^ 20) (idx := 0) (N0 := N0) (M := n / 18)
        le_rfl (.roRootQuery rk dh) rfl ((hqOf hEq).trans hs.2.2.1)
      hRo fam.roRtOk (rk, dh) (hFof hEq) hOff (hEq ▸ hOff) hv)
    (fun _ v hv => by
      have hNone := (compOkAt_shadowArmC (I := m.AI.toIface) (w := w) (A := m.honAns)
        (Q := fun _ _ => True) (W := m.honSiteD w) (a := .unit) (σR := fam.σR) (sh := shA)
        (r := authRespAtomicTy) (.ret (I := m.AI.toIface) (.pair aNoneAtomicE .v1)) () s.1 s.2
        (.cons ((authCodec S).qenc t) .nil) ⟨trivial, hFs, hFq, trivial⟩
        (compOkAt_ret (t := .prod authRespAtomicTy fam.σR) (cap := 0) ⟨trivial, trivial⟩
          (P := fun u => u = (.inl (), s.1)) rfl (by rfl))).2.1 v hv
      have hv1 : v.1 = .inl () := congrArg Prod.fst hNone.1
      have hv21 : v.2.1 = s.1 := congrArg Prod.snd hNone.1
      exact hBaseRet (hv1.symm ▸ trivial)
        ⟨hv21.symm ▸ sat_rshp_le fam.hHNext hS.1,
         hNone.2.symm ▸ sat_rshp_le le_idealH_nNext hS.2⟩)
    (fun sk hEq _ hv => hBase hBC.2.2.2.2 trivial sk (hFof hEq)
      (registerKey_sat_bMaxM sk ((hqOf hEq).trans hs.2.2.1)) hv)

private theorem prf_recvLeg_short {F : M5PrfFlavor} (m : PrfMode F) {w N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w 0 N0 Fu) (hN : 4096 ≤ N0)
    {stPT resPT : PT} {ts : List FuelTag} (stS : RShp (embedTy stPT))
    (cRecv : Comp pqAtomicOps m.AI.toIface [embedTy (.prod (.prod stPT recvQTy) idealShadowTy)]
      (embedTy (.prod resPT idealShadowTy)))
    (hEval : checkShort (evalCompR pqPrfMkIface pqMkHooksShort true ts
      (env1 ((stS, recvShLen32), prfIdealShpW n0N)) (m.toMk cRecv)) = true)
    (hCaps : CapsOk Fu (compLoopCaps pqPrfMkIface (m.toMk cRecv)) ts) (hSm : TagsSmall N0 ts)
    (hLits : compLitsLeBI pqPrfMkIface rfl 4096 (m.toMk cRecv) = true)
    (sV : (embedTy stPT).denote) (xv : authRecvQAtomicTy.denote) (sSh : shA.denote)
    (hFsV : ValFitsW w sEnc (embedTy stPT) sV) (hFxv : ValFitsW w sEnc authRecvQAtomicTy xv)
    (hFsh : ValFitsW w sEnc shA sSh)
    (hSV : AbsVal.Sat pqBaseAbs w (embedTy stPT) (RShp.toAbsVal 0 0 N0 _ stS) sV)
    (hxv : AbsVal.Sat pqBaseAbs w authRecvQAtomicTy (RShp.toAbsVal 0 0 N0 _ recvShW) xv)
    (hSh : AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW n0N)) sSh)
    (hNe32 : ¬(xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32) →
      compQFit m.shortAns m.shortQ cRecv (.cons ((sV, xv), sSh) .nil)) :
    compQFit m.shortAns m.shortQ cRecv (.cons ((sV, xv), sSh) .nil) := by
  by_cases h32 : xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32
  · exact m.certMkShort hCtx (Nat.zero_le _) hN rfl hEval hCaps hSm hLits
      (.cons ((sV, xv), sSh) .nil) ⟨⟨⟨hFsV, hFxv⟩, hFsh⟩, trivial⟩
      ⟨⟨⟨hSV, recvShLen32_sat hxv h32.1 h32.2.1 h32.2.2⟩, hSh⟩, trivial⟩
  · exact hNe32 h32

private theorem prf_recv_hon_core {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {b : QueryBudget}
    {w n c : ℕ} (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total)
    {Fu : AuthKindFuels} (hFeq : Fu = AuthKindFuels.ofBudget S b)
    {stPT resPT : PT} {ts : List FuelTag}
    (stShp : RShp (embedTy stPT))
    (resShpSt resShpHon resShpShort : RShp (embedTy resPT))
    (getResp : (embedTy resPT).denote → (authCodec S).R.denote)
    (hGetHon : ∀ {M : ℕ} {y : (embedTy resPT).denote},
      AbsVal.Sat pqBaseAbs w (embedTy resPT) (RShp.toAbsVal M 0 (prfN0 b c) _ resShpHon) y →
      AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal M 0 (prfN0 b c) _ (respRecvOutH S)) (getResp y))
    (hGetShort : ∀ {M : ℕ} {y : (embedTy resPT).denote},
      AbsVal.Sat pqBaseAbs w (embedTy resPT) (RShp.toAbsVal M 0 (prfN0 b c) _ resShpShort) y →
      AbsVal.Sat pqBaseAbs w (authCodec S).R (RShp.toAbsVal M 0 (prfN0 b c) _ (respRecvShortKemOutH S)) (getResp y))
    (cRecv : Comp pqAtomicOps m.AI.toIface
      [embedTy (.prod (.prod stPT recvQTy) idealShadowTy)]
      (embedTy (.prod resPT idealShadowTy)))
    (hEvalSt : checkHon1 (t := embedTy _) (resShpSt, prfIdealShpH nNext)
      (evalCompR m.AI.toIface m.hooksHon true ts (env1 ((stShp, recvShW), prfIdealShpH n0N)) cRecv) = true)
    (hEvalHon : checkHon1 (t := embedTy _) (resShpHon, prfIdealShpH nNext)
      (evalCompR m.AI.toIface m.hooksHon true ts (env1 ((stShp, recvShH), prfIdealShpH n0N)) cRecv) = true)
    (hEvalShort : checkHon1 (t := embedTy _) (resShpShort, prfIdealShpH nNext)
      (evalCompR m.AI.toIface m.hooksHon true ts (env1 ((stShp, recvShShortH), prfIdealShpH n0N)) cRecv) = true)
    (hCaps : CapsOk Fu (compLoopCaps m.AI.toIface cRecv) ts)
    (hSm : TagsSmall (prfN0 b c) ts)
    (hLits : compLitsLeBI m.AI.toIface rfl 4096 cRecv = true)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (msg : PreKeyMsg) (xv : authRecvQAtomicTy.denote)
    (sV : (embedTy stPT).denote) (sSh : shA.denote)
    (hF : EnvFitsW w sEnc (.cons (t := embedTy (.prod (.prod stPT recvQTy) idealShadowTy)) ((sV, xv), sSh) .nil))
    (hSV : AbsVal.Sat pqBaseAbs w (embedTy stPT) (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ stShp) sV)
    (hSh : AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (prfIdealShpH n0N)) sSh)
    (hP : RecvHonPrem b w n c t msg xv)
    (hCapOut : RShp.capsOk (embedTy (.prod resPT idealShadowTy)) (resShpSt, prfIdealShpH nNext) = true)
    {tv : (embedTy (.prod resPT idealShadowTy)).denote}
    (htv : tv ∈ gsupp m.AI.toIface m.honAns (wireEval cRecv (.cons ((sV, xv), sSh) .nil))) :
    (BitCodec.encode ((authCodec S).rdec t (getResp tv.1))).length ≤ n ∧
    ValFitsW w sEnc (embedTy resPT) tv.1 ∧
    AbsVal.Sat pqBaseAbs w (embedTy resPT) (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ resShpSt) tv.1 ∧
    AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (prfIdealShpH nNext)) tv.2 := by
  subst hFeq
  obtain ⟨hxvW, hct, hxvH, hxvS, hRespH, _⟩ := hP
  have hN : 4096 ≤ prfN0 b c := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b c)
  have hLitsOk := compNatLitsOk_of_leBI _ rfl hN _ hLits
  have hCtx : RegimeCtx w (n / 18) (prfN0 b c) (AuthKindFuels.ofBudget S b) :=
    prf_ctx hs (prf_n_div18_le hs).2 (by
      clear * - hsum
      omega)
  obtain ⟨_, hHSt⟩ := m.certHon1 hCtx hEvalSt hCaps hSm hLitsOk
    (.cons ((sV, xv), sSh) .nil) hF ⟨⟨⟨hSV, hxvW⟩, hSh⟩, trivial⟩
  have hSat := hHSt.2.1 tv htv
  have hFv : ValFitsW w sEnc _ tv := valFitsW_of_sat_rshp hCtx hCapOut hSat
  refine ⟨?_, hFv.1, hSat.1, hSat.2⟩
  by_cases hkem : 165 ≤ msg.hdr.kemCt.length
  · have hctLe : msg.aeadCt.length ≤ 2 ^ 17 := by
      have hn20 : n ≤ 2 ^ 20 := hs.2.2.1
      omega
    let M' := max (n / 18) msg.aeadCt.length
    have hCtx' := prf_ctx hs (k := c) (max_le (prf_n_div18_le hs).2 hctLe) (by
      clear * - hsum
      omega)
    obtain ⟨_, hHR⟩ := m.certHon1 hCtx' hEvalHon hCaps hSm hLitsOk (.cons ((sV, xv), sSh) .nil) hF
      ⟨⟨⟨sat_rshp_mono_M (Nat.le_max_left _ _) hSV, hxvH M' (Nat.le_max_right _ _) hkem⟩,
        sat_rshp_mono_M (Nat.le_max_left _ _) hSh⟩, trivial⟩
    exact hRespH hkem M' (getResp tv.1) rfl (hGetHon (hHR.2.1 tv htv).1)
  · obtain ⟨_, hHS⟩ := m.certHon1 hCtx hEvalShort hCaps hSm hLitsOk
      (.cons ((sV, xv), sSh) .nil) hF ⟨⟨⟨hSV, hxvS (by omega)⟩, hSh⟩, trivial⟩
    exact encode_rdec_le_of_respFitR hs.2.1 t ht (getResp tv.1)
      (respRecvShortKemOutH_to_respFitR (hGetShort (hHS.2.1 tv htv).1))

private theorem prfInitWrap {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w M N0 c1 : ℕ} {Fu : AuthKindFuels} (hCtx : RegimeCtx w M N0 Fu) (hM : M ≤ 116508)
    (hN : 4096 ≤ N0) {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {inTy legOut σR : Ty pqAtomicSig}
    (legInit : Comp pqAtomicOps I [inTy] legOut)
    (wrapE : Expr pqAtomicOps [legOut, inTy] (.prod .unit σR))
    (legS : RShp legOut) (stS : RShp σR) (shS : RShp shA)
    (x : inTy.denote) (hFx : ValFitsW w sEnc inTy x)
    (hLeg : CompOkAt I w A Q W legInit (.cons x .nil)
      (fun p => AbsVal.Sat pqBaseAbs w legOut (RShp.toAbsVal M 0 N0 legOut legS) p) c1)
    (hWrapFits : ∀ p, exprFitsW w sEnc (emptyRoBothAvlE (Γ := [legOut, inTy])) (.cons p (.cons x .nil)) →
      exprFitsW w sEnc wrapE (.cons p (.cons x .nil)))
    (hWrapWork : ∀ p, exprWork W.f wrapE (.cons p (.cons x .nil)) ≤
      exprWork (pqAuthEMF w).opX (emptyRoBothAvlE (Γ := [legOut, inTy])) (.cons p (.cons x .nil)))
    (hWrapSat : ∀ p, AbsVal.Sat pqBaseAbs w legOut (RShp.toAbsVal M 0 N0 legOut legS) p →
      AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW n0N))
        (emptyRoBothAvlE.eval (.cons p (.cons x .nil))) →
      AbsVal.Sat pqBaseAbs w σR (RShp.toAbsVal M 0 N0 σR stS)
        (wrapE.eval (.cons p (.cons x .nil))).2) :
    CompOkAt I w A Q W
      (shadowInitC (.bind legInit (.ret wrapE))
        (.nil : Expr pqAtomicOps [.prod .unit σR, inTy] shA))
      (.cons x .nil)
      (fun p => AbsVal.Sat pqBaseAbs w (.prod σR shA)
        (RShp.toAbsVal M 0 N0 _ (stS, shS)) p.2) (c1 + 700000) := by
  have hInit1 : CompOkAt I w A Q W (.bind legInit (.ret wrapE)) (.cons x .nil)
      (fun p => AbsVal.Sat pqBaseAbs w σR (RShp.toAbsVal M 0 N0 σR stS) p.2) (c1 + 700000) := by
    refine compOkAt_bind ⟨hFx, trivial⟩ hLeg fun p _ hp => ?_
    have hEmp := emptyRoBothAvl_ok hCtx hM hN (.cons p (.cons x .nil))
    exact compOkAt_ret (cap := 700000) (hWrapFits p hEmp.1) (hWrapSat p hp hEmp.2.1)
      ((hWrapWork p).trans hEmp.2.2)
  exact compOkAt_mono
    (compOkAt_shadowInitC _ (.nil : Expr pqAtomicOps [.prod .unit σR, inTy] shA)
      (.cons x .nil) ⟨hFx, trivial⟩ hInit1 (fun _ _ => trivial) (fun _ => rfl))
    (fun _ ⟨hp1, hp2⟩ => ⟨hp1, by
      rw [hp2]
      exact ⟨Nat.zero_le _, fun _ h => by cases h⟩⟩) le_rfl

private theorem prfInit_dom {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {b : QueryBudget}
    {w n c0 : ℕ} (hs : UnboundedAuthSide S b w n) (hc0 : c0 ≤ 60000) {legOut σR : Ty pqAtomicSig}
    (legInit : Comp pqAtomicOps m.AI.toIface [F.X] legOut)
    (wrapE : Expr pqAtomicOps [legOut, F.X] (.prod .unit σR))
    (legS : RShp legOut) (stS : RShp σR)
    (hEval : checkWp1 legS c0 0 0 0
      (evalCompR m.AI.toIface m.hooksDom true [] (.cons m.inShp .nil) legInit) = true)
    (hCaps : CapsOk (AuthKindFuels.ofBudget S b) (compLoopCaps m.AI.toIface legInit) [])
    (hLits : ∀ {N0}, b.q_total ≤ N0 → CompNatLitsOk m.AI.toIface N0 (AuthAtomicSmpOk N0) legInit)
    (x : F.X.denote)
    (hWrapFits : ∀ p, exprFitsW w sEnc (emptyRoBothAvlE (Γ := [legOut, F.X])) (.cons p (.cons (m.inMap x) .nil)) →
      exprFitsW w sEnc wrapE (.cons p (.cons (m.inMap x) .nil)))
    (hWrapWork : ∀ p, exprWork (m.siteD w).f wrapE (.cons p (.cons (m.inMap x) .nil)) ≤
      exprWork (pqAuthEMF w).opX (emptyRoBothAvlE (Γ := [legOut, F.X])) (.cons p (.cons (m.inMap x) .nil)))
    (hWrapSat : ∀ p, AbsVal.Sat pqBaseAbs w legOut (RShp.toAbsVal 0 0 (prfN0 b 0) legOut legS) p →
      AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal 0 0 (prfN0 b 0) roBothAvlTy (roBothAvlShpW n0N))
        (emptyRoBothAvlE.eval (.cons p (.cons (m.inMap x) .nil))) →
      AbsVal.Sat pqBaseAbs w σR (RShp.toAbsVal 0 0 (prfN0 b 0) σR stS)
        (wrapE.eval (.cons p (.cons (m.inMap x) .nil))).2) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (shadowInitC (.bind legInit (.ret wrapE)) (.nil : Expr pqAtomicOps [.prod .unit σR, F.X] shA))
      (.cons (m.inMap x) .nil)
      (fun p => AbsVal.Sat pqBaseAbs w (.prod σR shA)
        (RShp.toAbsVal 0 0 (prfN0 b 0) _ (stS, prfIdealShpW n0N)) p.2) (60000 + 700000) := by
  have hCtx := prf_ctx hs (M := 0) (k := 0) (Nat.zero_le _) (Nat.zero_le _)
  have hN : 4096 ≤ prfN0 b 0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b 0)
  have hx' := m.inMap_sat (w := w) (M := 0) (N0 := prfN0 b 0) x
  have hFx' := valFitsW_of_sat_rshp hCtx m.inShp_caps hx'
  exact prfInitWrap hCtx (Nat.zero_le _) hN legInit wrapE legS stS (prfIdealShpW n0N) _ hFx'
    (m.certDom1 hCtx (Nat.zero_le _) hEval hCaps trivial
      (hLits (by
        have := prfN0_ge_three_q b
        omega))
      (.cons (m.inMap x) .nil) ⟨hFx', trivial⟩ ⟨hx', trivial⟩ (fun _ h => h) (cap := 60000) (work0_le hc0))
    hWrapFits hWrapWork hWrapSat

private theorem prfInit_hon {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {b : QueryBudget}
    {w n : ℕ} (hs : UnboundedAuthSide S b w n) {legOut σR : Ty pqAtomicSig}
    (legInit : Comp pqAtomicOps m.AI.toIface [F.X] legOut)
    (wrapE : Expr pqAtomicOps [legOut, F.X] (.prod .unit σR))
    (legS : RShp legOut) (stS : RShp σR)
    (hEval : checkHon1 legS (evalCompR m.AI.toIface m.hooksHon true [] (.cons m.inShp .nil) legInit) = true)
    (hCaps : CapsOk (AuthKindFuels.ofBudget S b) (compLoopCaps m.AI.toIface legInit) [])
    (hLits : ∀ {N0}, b.q_total ≤ N0 → CompNatLitsOk m.AI.toIface N0 (AuthAtomicSmpOk N0) legInit)
    (x : F.X.denote)
    (hWrapFits : ∀ p, exprFitsW w sEnc (emptyRoBothAvlE (Γ := [legOut, F.X])) (.cons p (.cons (m.inMap x) .nil)) →
      exprFitsW w sEnc wrapE (.cons p (.cons (m.inMap x) .nil)))
    (hWrapWork : ∀ p, exprWork (m.honSiteD w).f wrapE (.cons p (.cons (m.inMap x) .nil)) ≤
      exprWork (pqAuthEMF w).opX (emptyRoBothAvlE (Γ := [legOut, F.X])) (.cons p (.cons (m.inMap x) .nil)))
    (hWrapSat : ∀ p, AbsVal.Sat pqBaseAbs w legOut (RShp.toAbsVal (n / 18) 0 (prfN0 b 0) legOut legS) p →
      AbsVal.Sat pqBaseAbs w roBothAvlTy (RShp.toAbsVal (n / 18) 0 (prfN0 b 0) roBothAvlTy (roBothAvlShpW n0N))
        (emptyRoBothAvlE.eval (.cons p (.cons (m.inMap x) .nil))) →
      AbsVal.Sat pqBaseAbs w σR (RShp.toAbsVal (n / 18) 0 (prfN0 b 0) σR stS)
        (wrapE.eval (.cons p (.cons (m.inMap x) .nil))).2) :
    ∃ cap, CompOkAt m.AI.toIface w m.honAns (fun _ _ => True) (m.honSiteD w)
      (shadowInitC (.bind legInit (.ret wrapE)) (.nil : Expr pqAtomicOps [.prod .unit σR, F.X] shA))
      (.cons (m.inMap x) .nil)
      (fun p => AbsVal.Sat pqBaseAbs w (.prod σR shA)
        (RShp.toAbsVal (n / 18) 0 (prfN0 b 0) _ (stS, prfIdealShpH n0N)) p.2) cap := by
  have hCtx := prf_ctx hs (M := n / 18) (k := 0) (prf_n_div18_le hs).2 (Nat.zero_le _)
  have hN : 4096 ≤ prfN0 b 0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b 0)
  have hx' := m.inMap_sat (w := w) (M := n / 18) (N0 := prfN0 b 0) x
  have hFx' := valFitsW_of_sat_rshp hCtx m.inShp_caps hx'
  obtain ⟨c1, hLeg⟩ := m.certHon1 hCtx hEval hCaps trivial
    (hLits (by
      have := prfN0_ge_three_q b
      omega))
    (.cons (m.inMap x) .nil) ⟨hFx', trivial⟩ ⟨hx', trivial⟩
  exact ⟨c1 + 700000, prfInitWrap hCtx (prf_n_div18_le hs).1 hN legInit wrapE legS stS (prfIdealShpH n0N)
    _ hFx' hLeg hWrapFits hWrapWork hWrapSat⟩

set_option linter.style.haveILetI false in
private def mkPrfShapePack (F : M5PrfFlavor) (m : PrfMode F) (S : Setup) {σ : Ty pqAtomicSig}
    (initC : QueryBudget → Comp pqAtomicOps m.AI.toIface [F.X] (.prod .unit σ))
    (handleC : QueryBudget → Comp pqAtomicOps m.AI.toIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (finishC : QueryBudget → Comp pqAtomicOps m.AI.toIface [σ, .bool] .bool)
    (sp : QueryBudget → ArmSplitNums)
    (stW stH : NatB → RShp σ) (hStWCaps : RShp.capsOk σ (stW n0N) = true)
    (hOps : ∀ b, redOpsB pqAuthMFOpB
      ({ σ := σ, init := m.hAI ▸ initC b, handle := m.hAI ▸ handleC b, finish := m.hAI ▸ finishC b } :
        CostedReduction pqAtomicOps F.I (authSpec S) (authCodec S) F.X .unit .bool .bool) = true)
    (hInRange : ∀ b,
      compQPred m.tagInRange (m.initClamp (m.hAI ▸ initC b)) = true ∧
      compQPred m.tagInRange (m.hAI ▸ handleC b) = true ∧
      compQPred m.tagInRange (m.hAI ▸ finishC b) = true)
    (hNoQInit : ∀ b w (hw : 0 < w),
      compQPred (fun _ => false) (reSampC (F.sampFn w hw) (m.canonC (m.initClamp (m.hAI ▸ initC b)))) = true)
    (hInitDom : ∀ {b w n} (_hs : UnboundedAuthSide S b w n) (x : F.X.denote),
      CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (initC b)
        (.cons (m.inMap x) .nil)
        (fun (p : (Ty.prod .unit σ).denote) =>
          AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal 0 0 (prfN0 b 0) _ (stW n0N)) p.2)
        (60000 + 700000))
    (hHandleDom : ∀ {b w n k} (_hs : UnboundedAuthSide S b w n) (_hk : k < b.q_total)
      {s : σ.denote} (_hS : AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal 0 0 (prfN0 b k) _ (stW n0N)) s)
      (t : AuthQuery S) (_hq : ((authGame S).encQ t).length ≤ n),
      CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
        (handleC b) (.cons s (.cons ((authCodec S).qenc t) .nil))
        (prfDomPost w b k stW t) (prfDomWork b n (sp b).cOn (sp b).cOff t))
    (hHandleShort : ∀ {b w n k} (_hs : UnboundedAuthSide S b w n) (_hk : k < b.q_total)
      {s : σ.denote} (_hS : AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal 0 0 (prfN0 b k) _ (stW n0N)) s)
      (t : AuthQuery S) (_hq : ((authGame S).encQ t).length ≤ n),
      compQFit m.shortAns m.shortQ (handleC b) (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (hFinish : ∀ {b w n c} (_hs : UnboundedAuthSide S b w n) (_hc : c ≤ b.q_total)
      {s : σ.denote} (_hS : AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal 0 0 (prfN0 b c) _ (stW n0N)) s) (bv : Bool),
      let m0 := authKindCounts b 0
      CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (finishC b)
        (.cons s (.cons bv .nil)) (fun _ => True) (1000000000 + 500000000 * (m0 * (m0 + 1))) ∧
      compQFit m.shortAns m.shortQ (finishC b) (.cons s (.cons bv .nil)))
    (hInitHon : ∀ {b w n} (_hs : UnboundedAuthSide S b w n) (x : F.X.denote),
      ∃ cap, CompOkAt m.AI.toIface w m.honAns (fun _ _ => True) (m.honSiteD w)
        (initC b) (.cons (m.inMap x) .nil)
        (fun (p : (Ty.prod .unit σ).denote) =>
          AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal (n / 18) 0 (prfN0 b 0) _ (stH n0N)) p.2) cap)
    (hStepHon : ∀ {b w n c} (_hs : UnboundedAuthSide S b w n) (_hsum : c < b.q_total)
      {s : σ.denote} (_hR : AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal 0 0 (prfN0 b c) _ (stW n0N)) s)
      (_hH : ∃ N1, AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal (n / 18) 0 N1 _ (stH n0N)) s)
      (t : AuthQuery S) (_ht : ((authGame S).encQ t).length ≤ n),
      ∀ v ∈ gsupp m.AI.toIface m.honAns
        (wireEval (handleC b) (.cons s (.cons ((authCodec S).qenc t) .nil))),
        PrfHonPost w n stH t v) :
    M5PrfShapePack F S
      (fun b w hw => reSampR (F.sampFn w hw)
        ⟨σ, m.canonC (m.initClamp (m.hAI ▸ initC b)), m.canonC (m.hAI ▸ handleC b),
          m.canonC (m.hAI ▸ finishC b)⟩) sp :=
  let hInit := fun {b w n} (hs : UnboundedAuthSide S b w n) x hx =>
    m.initTrans hs (initC b) (m.opsSplit _ _ _ (hOps b)).1 (hInRange b).1 x hx (hInitDom hs x)
  let hHdl := fun {b w n c} (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total) {s} hR t ht =>
    let hFs := valFitsW_of_sat_rshp (prf_ctx hs (M := 0) (k := c) (Nat.zero_le _) (by omega)) hStWCaps hR
    m.compTrans hs (handleC b) (m.opsSplit _ _ _ (hOps b)).2.1 (hInRange b).2.1
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ⟨hFs, auth_q_fit hs ht, trivial⟩
      (hHandleDom hs hsum hR t ht) (hHandleShort hs hsum hR t ht)
  let hFinT := fun {b w n c} (hs : UnboundedAuthSide S b w n) (hc : c ≤ b.q_total) {s} hR bv =>
    let hFs := valFitsW_of_sat_rshp (prf_ctx hs (M := 0) (k := c) (Nat.zero_le _) (by omega)) hStWCaps hR
    let hFin := hFinish hs hc hR bv
    m.compTrans hs (finishC b) (m.opsSplit _ _ _ (hOps b)).2.2 (hInRange b).2.2
      (.cons s (.cons (t := .bool) bv .nil)) ⟨hFs, trivial, trivial⟩ hFin.1 hFin.2
  { Reach := fun b {w} _ _ c s => AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal 0 0 (prfN0 b c) _ (stW n0N)) s
    HonSt := fun b {w} _ n s => ∃ N1, AbsVal.Sat pqBaseAbs w σ (RShp.toAbsVal (n / 18) 0 N1 _ (stH n0N)) s
    init_ok := fun {b _ _} hs x hx =>
      let hP := hInit hs x hx
      ⟨hP.1, fun A Q => compQFit_of_noQueriesB (A := A) (Q := Q) _ (hNoQInit b _ (pos64 hs.1.1)) _, hP.2.1⟩
    init_exactX := fun hs x hx => (hInit hs x hx).2.2
    handle_ok := fun {_ _ _ _} hs hsum {_} hR t ht =>
      let hD := hHdl hs hsum hR t ht
      ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1⟩
    handle_exactX := fun {_ _ _ _} hs hsum {_} hR t ht => (hHdl hs hsum hR t ht).2.2.2.2
    finish_ok := fun {_ _ _ _} hs hc {_} hR bv =>
      let hF := hFinT hs hc hR bv
      ⟨hF.1, hF.2.2.1, hF.2.2.2.1⟩
    finish_exactX := fun {_ _ _ _} hs hc {_} hR bv => (hFinT hs hc hR bv).2.2.2.2
    stHon_init := fun {b _ _} hs x hHon _ hv =>
      ⟨prfN0 b 0, m.honInitTrans hs (initC b) (hInRange b).1 x hHon (hInitHon hs x) _ hv⟩
    stHon_step := fun {b _ _ _} hs hsum {_} hR hH t ht =>
      m.honStepTrans hs (handleC b) (hInRange b).2.1 _ (hStepHon hs hsum hR hH t ht) }

end SharedCombinators

/-! ## §5. Send Family & Arms 5/7 (`m5CkSendShape`, `m5MkSendShape`) -/

section SendArms

private abbrev sendAtomMstE {X : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (sendStTy X)) : Expr pqAtomicOps Γ authM5AtomicTy :=
  .snd (.snd (.snd (.snd sE)))

private abbrev sendAtomSetMstE {X : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (sendStTy X)) (mstE : Expr pqAtomicOps Γ authM5AtomicTy) :
    Expr pqAtomicOps Γ (sendStTy X) :=
  .pair (.fst sE) (.pair (.fst (.snd sE))
    (.pair (.fst (.snd (.snd sE))) (.pair (.fst (.snd (.snd (.snd sE)))) mstE)))

private abbrev sendAtomRebuildShadowE {X : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (sendStTy X)) (msE : Expr pqAtomicOps Γ authM5ShadowStTy) :
    Expr pqAtomicOps Γ (sendShadowStTy X) :=
  .pair (sendAtomSetMstE sE (.fst msE)) (.snd msE)

private abbrev syncSendShadowRespC {F : M5PrfFlavor} (m : PrfMode F) {X : Ty pqAtomicSig} (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (sendStTy X)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) :
    Comp pqAtomicOps m.AI.toIface Γ (.prod authRespAtomicTy (sendShadowStTy X)) :=
  syncRespGenC (I := m.AI.toIface) cap (sendAtomMstE (.snd (.fst .v0))) rsE roBothE

private abbrev sendRoArmC {F : M5PrfFlavor} (m : PrfMode F) {X : Ty pqAtomicSig}
    (S : Setup) (cap : ℕ) :
    Comp pqAtomicOps m.AI.toIface [PB 192, sendShadowStTy X, authQueryAtomicTy]
      (.prod (authCodec S).R (sendShadowStTy X)) :=
  .bind (roM5ShadowArmC m.AI true cap (.pair (sendAtomMstE (.fst .v1)) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (sendAtomRebuildShadowE (.fst .v2) (.snd .v0))))

private abbrev sendRoRootArmC {F : M5PrfFlavor} (m : PrfMode F) {X : Ty pqAtomicSig}
    (S : Setup) (cap : ℕ) :
    Comp pqAtomicOps m.AI.toIface [.prod (PB 32) (PB 32), sendShadowStTy X, authQueryAtomicTy]
      (.prod (authCodec S).R (sendShadowStTy X)) :=
  .bind (roRootM5ShadowArmC m.AI true cap (.pair (sendAtomMstE (.fst .v1)) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (sendAtomRebuildShadowE (.fst .v2) (.snd .v0))))

private abbrev sendFinishC {F : M5PrfFlavor} (m : PrfMode F) {X : Ty pqAtomicSig} (S : Setup)
    (Fu : AuthKindFuels) : Comp pqAtomicOps m.AI.toIface [sendShadowStTy X, .bool] .bool :=
  m.liftPrim1 (finalizeAuthM5ClosedKC true S Fu.K_on)
    (.pair (sendAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0))))

private theorem compOkAt_sendRoWrap {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {w M N0 cap : ℕ}
    {A : AnsPred m.AI.toIface} {Q : ∀ g : m.AI.toIface.Tag, (m.AI.toIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps m.AI.toIface}
    {X inpTy : Ty pqAtomicSig} {xS : NatB → RShp X} (hxNext : RShp.le X (xS n0N) (xS nNext) = true)
    (respS : RShp authRespAtomicTy) (m5Shp : NatB → RShp authM5AtomicTy) (shShp : NatB → RShp shA)
    (hShNext : RShp.le shA (shShp n0N) (shShp nNext) = true)
    (arm : Comp pqAtomicOps m.AI.toIface [inpTy, sendShadowStTy X, authQueryAtomicTy]
      (.prod authRespAtomicTy authM5ShadowStTy))
    (inp : inpTy.denote) (sS : (sendStTy X).denote) (sAvl : roBothAvlTy.denote)
    (sSh : shA.denote) (qv : (authCodec S).Q.denote)
    (hF : EnvFitsW w sEnc (.cons inp (.cons (t := sendShadowStHTy X) ((sS, sAvl), sSh) (.cons qv .nil))))
    (hS : AbsVal.Sat pqBaseAbs w (sendShadowStHTy X)
      (RShp.toAbsVal M 0 N0 _ (sendShadowShp X xS m5Shp n0N, shShp n0N)) ((sS, sAvl), sSh))
    (hArm : CompOkAt m.AI.toIface w A Q W arm (.cons inp (.cons (sS, sAvl) (.cons qv .nil)))
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respS) u.1 ∧
        AbsVal.Sat pqBaseAbs w authM5ShadowStTy
          (RShp.toAbsVal M 0 N0 _ (m5Shp nNext, roBothAvlShpW nNext)) u.2) cap) :
    CompOkAt m.AI.toIface w A Q W
      (shadowArmC (sh := shA) (.bind arm (.ret (.pair (.fst .v0) (sendAtomRebuildShadowE (.fst .v2) (.snd .v0))))))
      (.cons inp (.cons ((sS, sAvl), sSh) (.cons qv .nil)))
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respS) u.1 ∧
        AbsVal.Sat pqBaseAbs w (sendShadowStHTy X)
          (RShp.toAbsVal M 0 N0 _ (sendShadowShp X xS m5Shp nNext, shShp nNext)) u.2) cap := by
  let ρRo : Env [inpTy, sendShadowStTy X, (authCodec S).Q] :=
    .cons inp (.cons (sS, sAvl) (.cons qv .nil))
  have hFRo : EnvFitsW w sEnc ρRo := ⟨hF.1, hF.2.1.1, hF.2.2⟩
  have hInner : CompOkAt m.AI.toIface w A Q W
      (.bind arm (.ret (.pair (.fst .v0) (sendAtomRebuildShadowE (.fst .v2) (.snd .v0))))) ρRo
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ respS) u.1 ∧
        AbsVal.Sat pqBaseAbs w (sendShadowStTy X)
          (RShp.toAbsVal M 0 N0 _ (sendShadowShp X xS m5Shp nNext)) u.2) cap :=
    compOkAt_mono
      (compOkAt_bind (w1 := cap) (w2 := 0) hFRo hArm
        fun p _ hp => compOkAt_ret (cap := 0)
          ⟨trivial, ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩⟩
          ⟨hp.1, ⟨⟨trivial, sat_n0N_nNext hS.1.1.2.1,
            sat_n0N_nNext hS.1.1.2.2.1, sat_rshp_le hxNext hS.1.1.2.2.2.1, hp.2.1⟩,
            hp.2.2⟩⟩ (by rfl))
      (fun _ h => h) (Nat.add_zero cap).le
  exact compOkAt_mono (compOkAt_shadowArmC (σR := sendShadowStTy X) _
      inp (sS, sAvl) sSh (.cons qv .nil) hF hInner)
    (fun v hv => ⟨hv.1.1, ⟨hv.1.2, hv.2.symm ▸ sat_rshp_le hShNext hS.2⟩⟩) le_rfl

private abbrev sendStPT (XPT : PT) : PT :=
  .prod .bool (.prod .nat (.prod .nat (.prod XPT authM5StateTy)))

private structure SendArmCfg where
  XPT : PT
  xS : NatB → RShp (embedTy XPT)
  hxNext : RShp.le (embedTy XPT) (xS n0N) (xS nNext) = true
  hShWNext : RShp.le (sendShadowStTy (embedTy XPT))
    (sendShadowShp (embedTy XPT) xS prfM5StShpW n0N)
    (sendShadowShp (embedTy XPT) xS prfM5StShpW nNext) = true
  hShHNext : RShp.le (sendShadowStTy (embedTy XPT))
    (sendShadowShp (embedTy XPT) xS prfM5StShpH n0N)
    (sendShadowShp (embedTy XPT) xS prfM5StShpH nNext) = true
  hStWLe : RShp.leShift 1560 (sendShadowStHTy (embedTy XPT))
    (sendShadowShp (embedTy XPT) xS prfM5StShpW nNext, prfIdealShpW nNext)
    (sendShadowShp (embedTy XPT) xS prfM5StShpW n0N, prfIdealShpW n0N) = true
  hStWNoM : RShp.noM (sendShadowStHTy (embedTy XPT))
    (sendShadowShp (embedTy XPT) xS prfM5StShpW n0N, prfIdealShpW n0N) = true
  hStWCaps : RShp.capsOk (sendShadowStHTy (embedTy XPT))
    (sendShadowShp (embedTy XPT) xS prfM5StShpW n0N, prfIdealShpW n0N) = true
  hStHLe : RShp.leShift 1560 (sendShadowStHTy (embedTy XPT))
    (sendShadowShp (embedTy XPT) xS prfM5StShpH nNext, prfIdealShpH nNext)
    (sendShadowShp (embedTy XPT) xS prfM5StShpH n0N, prfIdealShpH n0N) = true
  hStHCaps : RShp.capsOk (sendShadowStHTy (embedTy XPT))
    (sendShadowShp (embedTy XPT) xS prfM5StShpH n0N, prfIdealShpH n0N) = true
  hNatLe : rshpNatLeB (sendShadowStHTy (embedTy XPT))
    (sendShadowShp (embedTy XPT) xS prfM5StShpW n0N, prfIdealShpW n0N)
    (sendShadowShp (embedTy XPT) xS prfM5StShpH n0N, prfIdealShpH n0N) = true

private abbrev SendArmCfg.X (cfg : SendArmCfg) : Ty pqAtomicSig :=
  embedTy cfg.XPT

private theorem sendRo_ok {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} (cfg : SendArmCfg) :
    RoArmOk m S (sendShadowStTy cfg.X) (sendShadowShp cfg.X cfg.xS prfM5StShpW)
      (sendShadowShp cfg.X cfg.xS prfM5StShpH) (PB 192) bMaxM
      (fun Fu => shadowArmC (sh := shA) (sendRoArmC m (X := cfg.X) S Fu.K_cap)) where
  dom {w N0 Fu} hCtx hN inp s qv hFinp hFs hFq hInp hS hSqv :=
    let hR := resp_sat_helpers (S := S) hCtx hN
    compOkAt_mono (compOkAt_sendRoWrap m cfg.hxNext respOffOutW prfM5StShpW prfIdealShpW le_idealW_nNext _
      inp s.1.1 s.1.2 s.2 qv ⟨hFinp, hFs, hFq, trivial⟩ hS
      (compOkAt_roM5ShadowArmC_gen m hCtx hN (m.siteD_opX _) true false respOffOutW hR.1 hR.2.2.1
        (.cons inp (.cons s.1 (.cons qv .nil))) ⟨hFinp, hFs.1, hFq, trivial⟩
        (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0
        ⟨trivial, trivial⟩ trivial (by rw [m.siteD_opX]; rfl) (by rw [m.siteD_opX]; rfl)
        hS.1.1.2.2.2.2 hS.1.2 hInp fun z hfz hsz =>
          roStepBody_dom m (S := S) hCtx hN _ z hfz hsz))
      (fun _ h => h) (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)
  short {Fu} inp s qv :=
    compQFit_shadowArmC_gen (sendRoArmC m (X := cfg.X) S Fu.K_cap) inp s.1 s.2 (.cons qv .nil)
      ⟨compQFit_roM5ShadowArmC_noQ m.AI true Fu.K_cap _ _ _, fun _ _ => trivial⟩
  hon {w M N0 Fu} hCtx hN inp s qv hFinp hFs hFq hInp hS hSqv :=
    let hR := resp_sat_helpers (S := S) hCtx hN
    (compOkAt_sendRoWrap m cfg.hxNext (respBaseOutH S) prfM5StShpH prfIdealShpH le_idealH_nNext _
      inp s.1.1 s.1.2 s.2 qv ⟨hFinp, hFs, hFq, trivial⟩ hS
      (compOkAt_roM5ShadowArmC_gen m hCtx hN (m.honSiteD_opX _) true true (respBaseOutH S) hR.2.1 hR.2.2.2.1
        (.cons inp (.cons s.1 (.cons qv .nil))) ⟨hFinp, hFs.1, hFq, trivial⟩
        (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0
        ⟨trivial, trivial⟩ trivial (by rw [m.honSiteD_opX]; rfl) (by rw [m.honSiteD_opX]; rfl)
        hS.1.1.2.2.2.2 hS.1.2 hInp fun z hfz hsz =>
          roStepBody_hon m (S := S) hCtx hN _ z hfz hsz)).2.1

private theorem sendRoRoot_ok {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} (cfg : SendArmCfg) :
    RoArmOk m S (sendShadowStTy cfg.X) (sendShadowShp cfg.X cfg.xS prfM5StShpW)
      (sendShadowShp cfg.X cfg.xS prfM5StShpH) (.prod (PB 32) (PB 32)) (bMaxM, bMaxM)
      (fun Fu => shadowArmC (sh := shA) (sendRoRootArmC m (X := cfg.X) S Fu.K_cap)) where
  dom {w N0 Fu} hCtx hN inp s qv hFinp hFs hFq hInp hS hSqv :=
    let hR := resp_sat_helpers (S := S) hCtx hN
    compOkAt_mono (compOkAt_sendRoWrap m cfg.hxNext respOffOutW prfM5StShpW prfIdealShpW le_idealW_nNext _
      inp s.1.1 s.1.2 s.2 qv ⟨hFinp, hFs, hFq, trivial⟩ hS
      (compOkAt_roRootM5ShadowArmC_gen m hCtx hN (m.siteD_opX _) true false respOffOutW hR.1 hR.2.2.2.2.1
        (.cons inp (.cons s.1 (.cons qv .nil))) ⟨hFinp, hFs.1, hFq, trivial⟩
        (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0
        ⟨trivial, trivial⟩ trivial (by rw [m.siteD_opX]; rfl) (by rw [m.siteD_opX]; rfl)
        hS.1.1.2.2.2.2 hS.1.2 hInp fun z hfz hsz =>
          roRootStepBody_dom m (S := S) hCtx hN _ z hfz hsz))
      (fun _ h => h) (by clear * -; omega)
  short {Fu} inp s qv :=
    compQFit_shadowArmC_gen (sendRoRootArmC m (X := cfg.X) S Fu.K_cap) inp s.1 s.2 (.cons qv .nil)
      ⟨compQFit_roRootM5ShadowArmC_noQ m.AI true Fu.K_cap _ _ _, fun _ _ => trivial⟩
  hon {w M N0 Fu} hCtx hN inp s qv hFinp hFs hFq hInp hS hSqv :=
    let hR := resp_sat_helpers (S := S) hCtx hN
    (compOkAt_sendRoWrap m cfg.hxNext (respBaseOutH S) prfM5StShpH prfIdealShpH le_idealH_nNext _
      inp s.1.1 s.1.2 s.2 qv ⟨hFinp, hFs, hFq, trivial⟩ hS
      (compOkAt_roRootM5ShadowArmC_gen m hCtx hN (m.honSiteD_opX _) true true (respBaseOutH S) hR.2.1 hR.2.2.2.2.2
        (.cons inp (.cons s.1 (.cons qv .nil))) ⟨hFinp, hFs.1, hFq, trivial⟩
        (.pair (.snd (.snd (.snd (.snd (.fst .v1))))) (.snd .v1)) .v0
        ⟨trivial, trivial⟩ trivial (by rw [m.honSiteD_opX]; rfl) (by rw [m.honSiteD_opX]; rfl)
        hS.1.1.2.2.2.2 hS.1.2 hInp fun z hfz hsz =>
          roRootStepBody_hon m (S := S) hCtx hN _ z hfz hsz)).2.1

private noncomputable def sendFamily {F : M5PrfFlavor} (m : PrfMode F) (S : Setup)
    (cfg : SendArmCfg) : PrfFamily F m S where
  σR := sendShadowStTy cfg.X
  stW := sendShadowShp cfg.X cfg.xS prfM5StShpW
  stH := sendShadowShp cfg.X cfg.xS prfM5StShpH
  checkAuth := true
  hWNext := cfg.hShWNext
  hHNext := cfg.hShHNext
  hWLe := cfg.hStWLe
  hWNoM := cfg.hStWNoM
  hWCaps := cfg.hStWCaps
  hHLe := cfg.hStHLe
  hHCaps := cfg.hStHCaps
  hNatLe := cfg.hNatLe
  getMstE sE := sendAtomMstE (.fst sE)
  setMstE sE mE := .pair (sendAtomSetMstE (.fst sE) mE) (.snd sE)
  getMstE_fits := trivial
  getMstE_work := rfl
  setMstE_fits := ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩
  setMstE_work := rfl
  getMst_fit h := h.1.2.2.2.2
  getMst_satW h := h.1.2.2.2.2
  getMst_satH h := h.1.2.2.2.2
  setMst_satW h hm := ⟨⟨trivial, sat_n0N_nNext h.1.2.1, sat_n0N_nNext h.1.2.2.1,
    sat_rshp_le cfg.hxNext h.1.2.2.2.1, hm⟩, sat_rshp_le le_roBoth_nNext h.2⟩
  setMst_satH h hm := ⟨⟨trivial, sat_n0N_nNext h.1.2.1, sat_n0N_nNext h.1.2.2.1,
    sat_rshp_le cfg.hxNext h.1.2.2.2.1, hm⟩, sat_rshp_le le_roBoth_nNext h.2⟩
  aRo Fu := shadowArmC (sh := shA) (sendRoArmC m (X := cfg.X) S Fu.K_cap)
  aRoRoot Fu := shadowArmC (sh := shA) (sendRoRootArmC m (X := cfg.X) S Fu.K_cap)
  roOk := sendRo_ok m cfg
  roRtOk := sendRoRoot_ok m cfg

private theorem sendLeg_dom {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {w N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w 0 N0 Fu) (hN : 4096 ≤ N0)
    (XPT : PT) (xS : NatB → RShp (embedTy XPT)) {argPT : PT}
    {J : Iface pqSig F.T} (tl : TagLift J m.AI)
    {ts : List FuelTag} {c0 cOn cRo capOut : ℕ}
    (argS : RShp (embedTy argPT))
    (cLeg : Comp pqxdhOps J [.prod (.prod (sendStPT XPT) argPT) idealShadowTy]
      (.prod (.prod authRespTy (sendStPT XPT)) idealShadowTy))
    (hEval : checkWp1 ((prfRespOnOutW, sendStShp (embedTy XPT) xS prfM5StShpW nNext), prfIdealShpW nNext)
      c0 cOn cRo 0 (evalCompR m.AI.toIface m.hooksDom true ts
        (env1 ((sendStShp (embedTy XPT) xS prfM5StShpW n0N, argS), prfIdealShpW n0N)) (mapComp tl cLeg)) = true)
    (hCaps : CapsOk Fu (compLoopCaps m.AI.toIface (mapComp tl cLeg)) ts)
    (hSm : TagsSmall N0 ts) (hLits : compLitsLeBI m.AI.toIface rfl 4096 (mapComp tl cLeg) = true)
    (syncC : Comp pqAtomicOps m.AI.toIface
      [.prod authRespAtomicTy (sendStTy (embedTy XPT)), embedTy argPT,
       sendShadowStTy (embedTy XPT), authQueryAtomicTy]
      (.prod authRespAtomicTy (sendShadowStTy (embedTy XPT))))
    (hSyncEq : syncC = syncSendShadowRespC m Fu.K_cap .v0 (.snd .v2))
    (xv : (embedTy argPT).denote) (s : (sendShadowStHTy (embedTy XPT)).denote)
    (qv : (authCodec S).Q.denote) (hFxv : ValFitsW w sEnc (embedTy argPT) xv)
    (hFs : ValFitsW w sEnc (sendShadowStHTy (embedTy XPT)) s)
    (hFq : ValFitsW w sEnc (authCodec S).Q qv)
    (hxv : AbsVal.Sat pqBaseAbs w (embedTy argPT) (RShp.toAbsVal 0 0 N0 _ argS) xv)
    (hS : AbsVal.Sat pqBaseAbs w (sendShadowStHTy (embedTy XPT))
      (RShp.toAbsVal 0 0 N0 _ (sendShadowShp (embedTy XPT) xS prfM5StShpW n0N, prfIdealShpW n0N)) s)
    (hCap : c0 + cOn * Fu.K_on + cRo * Fu.K_ro + (1000000 + 25000000 * (2 * bits Fu.K_cap + 2)) ≤ capOut) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (shadowBindC (sh := shA) (liftM5Comp1 tl cLeg (.pair (.pair (.fst .v1) .v0) .v2)) syncC)
      (.cons xv (.cons s (.cons qv .nil)))
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) u.1 ∧
        AbsVal.Sat pqBaseAbs w (sendShadowStHTy (embedTy XPT))
          (RShp.toAbsVal 0 0 N0 _ (sendShadowShp (embedTy XPT) xS prfM5StShpW nNext, prfIdealShpW nNext)) u.2)
      capOut := by
  rcases s with ⟨⟨sS, sAvl⟩, sSh⟩
  have hC := m.certDom1 hCtx (Nat.zero_le _) hEval hCaps hSm (compNatLitsOk_of_leBI _ rfl hN _ hLits)
    (.cons ((sS, xv), sSh) .nil) ⟨⟨⟨hFs.1.1, hFxv⟩, hFs.2⟩, trivial⟩ ⟨⟨⟨hS.1.1, hxv⟩, hS.2⟩, trivial⟩
    (P := fun p => AbsVal.Sat pqBaseAbs w (.prod authRespAtomicTy (embedTy (sendStPT XPT)))
        (RShp.toAbsVal 0 0 N0 _ (prfRespOnOutW, sendStShp (embedTy XPT) xS prfM5StShpW nNext)) p.1 ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW nNext)) p.2)
    (fun _ h => h) (cap := c0 + cOn * Fu.K_on + cRo * Fu.K_ro) (by
      simp only [Nat.zero_mul, Nat.add_zero]
      exact le_rfl)
  refine compOkAt_mono (compOkAt_shadowBindC _ syncC xv (sS, sAvl) sSh (.cons qv .nil)
    (P1 := fun tv sh' => AbsVal.Sat pqBaseAbs w (.prod authRespAtomicTy (sendStTy (embedTy XPT)))
        (RShp.toAbsVal 0 0 N0 _ (prfRespOnOutW, sendStShp (embedTy XPT) xS prfM5StShpW nNext)) tv ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW nNext)) sh')
    (P2 := fun r1 s1 sh1 => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) r1 ∧
      AbsVal.Sat pqBaseAbs w (sendShadowStTy (embedTy XPT))
        (RShp.toAbsVal 0 0 N0 _ (sendShadowShp (embedTy XPT) xS prfM5StShpW nNext)) s1 ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW nNext)) sh1)
    (w1 := c0 + cOn * Fu.K_on + cRo * Fu.K_ro) (w2 := 1000000 + 25000000 * (2 * bits Fu.K_cap + 2))
    ⟨hFxv, hFs, hFq, trivial⟩
    (compOkAt_liftM5Comp1_raw tl cLeg (.pair (.pair (.fst .v1) .v0) .v2) _
      ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩ rfl hC)
    fun tv _ hftv _ htv => by
      rw [hSyncEq]
      exact compOkAt_mono
        (syncResp_dom m (S := S) hCtx hN tv xv sS sAvl qv ⟨hftv, hFxv, hFs.1, hFq, trivial⟩
          (sendAtomMstE (.snd (.fst .v0))) trivial rfl htv.1.2.2.2.2.2 hS.1.2)
        (fun p ⟨h1, h2, hrb⟩ => ⟨h1.symm ▸ htv.1.1, ⟨h2.symm ▸ htv.1.2, hrb⟩, htv.2⟩) le_rfl)
    (fun _ h => h) hCap

private theorem sendLegSend_hon {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {b : QueryBudget}
    {w n c : ℕ} (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total)
    {Fu : AuthKindFuels} (hFeq : Fu = AuthKindFuels.ofBudget S b)
    {X : Ty pqAtomicSig} {xS : NatB → RShp X} (hxNext : RShp.le X (xS n0N) (xS nNext) = true)
    (hShift : RShp.leShift 1560 (sendShadowStHTy X)
      (sendShadowShp X xS prfM5StShpH nNext, prfIdealShpH nNext)
      (sendShadowShp X xS prfM5StShpH n0N, prfIdealShpH n0N) = true)
    (hCapOut : RShp.capsOk (.prod (.prod authRespAtomicTy (sendStTy X)) shA)
      ((prfRespSendOutH S, sendStShp X xS prfM5StShpH nNext), prfIdealShpH nNext) = true)
    (cLeg : Comp pqAtomicOps m.AI.toIface [.prod (.prod (sendStTy X) authSendQAtomicTy) shA]
      (.prod (.prod authRespAtomicTy (sendStTy X)) shA))
    (hEval : checkHon1 ((prfRespSendOutH S, sendStShp X xS prfM5StShpH nNext), prfIdealShpH nNext)
      (evalCompR m.AI.toIface m.hooksHon true tsSend
        (.cons ((sendStShp X xS prfM5StShpH n0N, sendShH), prfIdealShpH n0N) .nil) cLeg) = true)
    (hCaps : CapsOk Fu (compLoopCaps m.AI.toIface cLeg) tsSend)
    (hLits : compLitsLeBI m.AI.toIface rfl 4096 cLeg = true)
    (t : AuthQuery S) (xv : authSendQAtomicTy.denote) (sS : (sendStTy X).denote)
    (sAvl : roBothAvlTy.denote) (sSh : shA.denote)
    (hS : AbsVal.Sat pqBaseAbs w (sendShadowStHTy X)
      (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (sendShadowShp X xS prfM5StShpH n0N, prfIdealShpH n0N))
      ((sS, sAvl), sSh))
    (hFs : ValFitsW w sEnc (sendShadowStHTy X) ((sS, sAvl), sSh))
    (hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t))
    (hFxv : ValFitsW w sEnc authSendQAtomicTy xv)
    (hxvH : xv.2.2.2.1.length = xv.2.2.2.2.length →
      AbsVal.Sat pqBaseAbs w authSendQAtomicTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ sendShH) xv)
    (hNeLen : xv.2.2.2.1.length ≠ xv.2.2.2.2.length →
      ∀ tv ∈ gsupp m.AI.toIface m.honAns (wireEval cLeg (.cons ((sS, xv), sSh) .nil)),
        tv = ((.inl (), (sS.1, sS.2.1, sS.2.2.1 + 1, sS.2.2.2.1, sS.2.2.2.2)), sSh))
    {tv : (Ty.prod (Ty.prod authRespAtomicTy (sendStTy X)) shA).denote}
    {v : (Ty.prod (authCodec S).R (sendShadowStHTy X)).denote}
    (htv' : tv ∈ gsupp m.AI.toIface m.honAns (wireEval cLeg (.cons ((sS, xv), sSh) .nil)))
    (hp : (v.1, v.2.1) ∈ gsupp m.AI.toIface m.honAns
      (wireEval (syncSendShadowRespC m Fu.K_cap .v0 (.snd .v2))
        (.cons tv.1 (.cons xv (.cons (t := sendShadowStTy X) (sS, sAvl) (.cons ((authCodec S).qenc t) .nil))))))
    (hvSh : v.2.2 = tv.2) :
    PrfHonPost w n (fun nL => (sendShadowShp X xS prfM5StShpH nL, prfIdealShpH nL)) t v := by
  subst hFeq
  let Fu := AuthKindFuels.ofBudget S b
  let N0 := prfN0 b c
  have hCtx : RegimeCtx w (n / 18) N0 Fu := prf_ctx hs (prf_n_div18_le hs).2 (by
    clear * - hsum
    omega)
  have hN : 4096 ≤ N0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b c)
  have hStepN : N0 + 1560 ≤ prfN0 b (c + 1) := prfN0_step b c
  have hSyncFin : ∀ {tv1 : (Ty.prod authRespAtomicTy (sendStTy X)).denote} {sh' : shA.denote},
      ValFitsW w sEnc (.prod authRespAtomicTy (sendStTy X)) tv1 →
      AbsVal.Sat pqBaseAbs w (sendStTy X) (RShp.toAbsVal (n / 18) 0 N0 _ (sendStShp X xS prfM5StShpH nNext)) tv1.2 →
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal (n / 18) 0 N0 _ (prfIdealShpH nNext)) sh' →
      (BitCodec.encode ((authCodec S).rdec t tv1.1)).length ≤ n →
      (v.1, v.2.1) ∈ gsupp m.AI.toIface m.honAns
        (wireEval (syncSendShadowRespC m Fu.K_cap .v0 (.snd .v2))
          (.cons tv1 (.cons xv (.cons (t := sendShadowStTy X) (sS, sAvl) (.cons ((authCodec S).qenc t) .nil))))) →
      v.2.2 = sh' →
      PrfHonPost w n (fun nL => (sendShadowShp X xS prfM5StShpH nL, prfIdealShpH nL)) t v := by
    intro tv1 sh' hFtv1 hSt' hSh' hRlen hp' hvSh'
    obtain ⟨hv1, hv21, hSync⟩ := gsupp_syncResp_hon m (S := S) hCtx hN tv1 xv sS sAvl ((authCodec S).qenc t)
      ⟨hFtv1, hFxv, hFs.1, hFq, trivial⟩ (sendAtomMstE (.snd (.fst .v0))) trivial rfl hSt'.2.2.2.2 hS.1.2 hp'
    exact ⟨hv1.symm ▸ hRlen, ⟨prfN0 b (c + 1), sat_rshp_step_sameM hShift hStepN
      ⟨⟨hv21.symm ▸ hSt', hSync⟩, hvSh'.symm ▸ hSh'⟩⟩⟩
  by_cases hm : xv.2.2.2.1.length = xv.2.2.2.2.length
  · obtain ⟨_, hLeg⟩ := m.certHon1 hCtx hEval hCaps
      (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) true).2.1
      (compNatLitsOk_of_leBI _ rfl hN _ hLits) (.cons ((sS, xv), sSh) .nil)
      ⟨⟨⟨hFs.1.1, hFxv⟩, hFs.2⟩, trivial⟩ ⟨⟨⟨hS.1.1, hxvH hm⟩, hS.2⟩, trivial⟩
    have htvS := hLeg.2.1 tv htv'
    exact hSyncFin (valFitsW_of_sat_rshp hCtx hCapOut htvS).1 htvS.1.2 htvS.2
      (encode_rdec_le_of_prfRespSendOutH hs.2.1 t htvS.1.1) hp hvSh
  · have htvEq := hNeLen hm tv htv'
    rw [htvEq] at hp hvSh
    let sNext : (sendStTy X).denote := (sS.1, sS.2.1, sS.2.2.1 + 1, sS.2.2.2.1, sS.2.2.2.2)
    let sc : ℕ := sS.2.2.1
    have hScLe : sc ≤ prfN0 b c := Nat.le_trans hS.1.1.2.2.1
      (Nat.le_of_eq (by
        change 0 + 0 * 0 + 1 * prfN0 b c = prfN0 b c
        rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul]))
    have hScNext : sc + 1 ≤ 1560 + 0 * 0 + 1 * prfN0 b c := by
      clear * - hScLe
      omega
    have hStNext : AbsVal.Sat pqBaseAbs w (sendStTy X)
        (RShp.toAbsVal (n / 18) 0 N0 _ (sendStShp X xS prfM5StShpH nNext)) sNext :=
      ⟨trivial, sat_n0N_nNext hS.1.1.2.1, hScNext,
       sat_rshp_le hxNext hS.1.1.2.2.2.1, sat_rshp_le le_m5H_nNext hS.1.1.2.2.2.2⟩
    have hScFit : Fits w (sc + 1) := by
      have hg : 2 ^ 34 + 100000 * prfN0 b c < 2 ^ w := hCtx.hGlob
      unfold Fits
      clear * - hScLe hg
      omega
    exact hSyncFin (tv1 := (.inl (), sNext))
      ⟨trivial, hFs.1.1.1, hFs.1.1.2.1, hScFit, hFs.1.1.2.2.2.1, hFs.1.1.2.2.2.2⟩
      hStNext (sat_rshp_le le_idealH_nNext hS.2) (aNone_rdec_le hs.2.1 t) hp hvSh

private theorem sendFinish_raw {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {b : QueryBudget}
    {w n c : ℕ} (hs : UnboundedAuthSide S b w n) (hc : c ≤ b.q_total)
    {X : Ty pqAtomicSig} {xS : NatB → RShp X}
    (sS : (sendStTy X).denote) (sAvl : roBothAvlTy.denote) (sSh : shA.denote) (bv : Bool)
    (hFs : ValFitsW w sEnc (sendShadowStHTy X) ((sS, sAvl), sSh))
    (hS : AbsVal.Sat pqBaseAbs w (sendShadowStHTy X)
      (RShp.toAbsVal 0 0 (prfN0 b c) _ (sendShadowShp X xS prfM5StShpW n0N, prfIdealShpW n0N))
      ((sS, sAvl), sSh)) :
    let Fu := AuthKindFuels.ofBudget S b
    let m0 := authKindCounts b 0
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (shadowFstC (sh := shA) (sendFinishC m S Fu))
      (.cons ((sS, sAvl), sSh) (.cons bv .nil)) (fun _ => True)
      (1000000000 + 500000000 * (m0 * (m0 + 1))) ∧
    compQFit m.shortAns m.shortQ (shadowFstC (sh := shA) (sendFinishC m S Fu))
      (.cons ((sS, sAvl), sSh) (.cons bv .nil)) := by
  let Fu := AuthKindFuels.ofBudget S b
  let N0 := prfN0 b c
  have hCtx : RegimeCtx w 0 N0 Fu := prf_ctx hs (Nat.zero_le _) (by
    clear * - hc
    omega)
  have hN : 4096 ≤ N0 := (by decide : 4096 ≤ 2 ^ 32).trans (prfN0_ge32 b c)
  have hSm := (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) true).1
  have hMk := m.toMk_rawLiftPrim1 (finalizeAuthM5ClosedKC true S Fu.K_on)
  have hFinRaw := compOkAt_of_checkFin m.AI.toIface (m.siteD_opX w) hCtx (m.pullDom_sound hCtx.hw192 (Nat.zero_le _))
    (ε := env1 (a := .prod authM5StateTy (.prod .bool .bool)) (prfM5StShpW n0N, (BoolAbs.top, BoolAbs.top)))
    ((m.eval_toMk _ _ _ _).symm ▸ (hMk.symm ▸ eval_finTrue_dom S Fu.K_on))
    ((m.caps_toMk _).symm ▸ (hMk.symm ▸ capsOk_finTrue S Fu)) hSm (m.mkLits hN hMk (lits_finTrue S Fu.K_on))
    (.cons (sS.2.2.2.2, bv, sS.1) .nil) ⟨⟨hFs.1.1.2.2.2.2, trivial, trivial⟩, trivial⟩
    ⟨⟨hS.1.1.2.2.2.2, trivial, trivial⟩, trivial⟩ (prf_fin_work_le S b)
  have hFinIn := m.liftPrim1_ok (finalizeAuthM5ClosedKC true S Fu.K_on)
    (.pair (sendAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0))))
    (.cons (sS, sAvl) (.cons bv .nil)) ⟨hFs.1, trivial, trivial⟩ ⟨trivial, trivial, trivial⟩
    (by
      rw [m.siteD_opX]
      rfl) hFinRaw
  have hShortQ := m.certMkShort hCtx (Nat.zero_le _) hN
    (m.toMk_rawLiftPrim1 (finalizeAuthM5ClosedKC true S Fu.K_on))
    (eval_finTrue_short S Fu.K_on) (capsOk_finTrue S Fu) hSm (lits_finTrue S Fu.K_on)
    (.cons (sS.2.2.2.2, bv, sS.1) .nil) ⟨⟨hFs.1.1.2.2.2.2, trivial, trivial⟩, trivial⟩
    ⟨⟨hS.1.1.2.2.2.2, trivial, trivial⟩, trivial⟩
  exact ⟨compOkAt_shadowFstC (sendFinishC m S Fu) (sS, sAvl) sSh (.cons bv .nil)
      ⟨hFs, trivial, trivial⟩ hFinIn,
    compQFit_shadowFstC (sendFinishC m S Fu) (sS, sAvl) sSh (.cons (t := .bool) bv .nil)
      (m.liftPrim1_qfit (finalizeAuthM5ClosedKC true S Fu.K_on)
        (.pair (sendAtomMstE (.fst .v0)) (.pair .v1 (.fst (.fst .v0))))
        (.cons (sS, sAvl) (.cons bv .nil)) hShortQ)⟩

section IrredSendNeLen
attribute [local irreducible] prepareAuthM5SendHC prepareAuthM5RecvHC

private theorem ckSendLegSendHC_hon_neLen (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (sCk : (embedTy ckSendStTy).denote) (xv : authSendQAtomicTy.denote) (sSh : shA.denote)
    (hm : xv.2.2.2.1.length ≠ xv.2.2.2.2.length)
    {tv : (Ty.prod (Ty.prod authRespAtomicTy (embedTy ckSendStTy)) shA).denote}
    (htv : tv ∈ gsupp pqAuthPrimIface HonestPrimAnsR
      (wireEval (rawPrimLift1 (ckSendLegSendHC S K_on K_ro opk)) (.cons ((sCk, xv), sSh) .nil))) :
    tv = ((.inl (), (sCk.1, sCk.2.1, sCk.2.2.1 + 1, sCk.2.2.2.1, sCk.2.2.2.2)), sSh) := by
  unfold ckSendLegSendHC at htv
  iterate 11 replace htv := gsupp_let_elim htv
  dsimp only [Expr.eval, Env.get] at htv
  refine gsupp_sendLeg_neLen rfl (prepareAuthM5SendHC_early_neLen true S K_on K_ro opk _ _ _ _ ?_).toPrim htv
  exact hm

private theorem mkSendLegSendHC_hon_neLen (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (sMk : (embedTy mkSendStTy).denote) (xv : authSendQAtomicTy.denote) (sSh : shA.denote)
    (hm : xv.2.2.2.1.length ≠ xv.2.2.2.2.length)
    {tv : (Ty.prod (Ty.prod authRespAtomicTy (embedTy mkSendStTy)) shA).denote}
    (htv : tv ∈ gsupp pqPrfMkIface HonestMkAnsR
      (wireEval (rawMkLift1 (mkSendLegSendHC S K_on K_ro opk)) (.cons ((sMk, xv), sSh) .nil))) :
    tv = ((.inl (), (sMk.1, sMk.2.1, sMk.2.2.1 + 1, sMk.2.2.2.1, sMk.2.2.2.2)), sSh) := by
  unfold mkSendLegSendHC at htv
  iterate 11 replace htv := gsupp_let_elim htv
  dsimp only [Expr.eval, Env.get] at htv
  refine gsupp_sendLeg_neLen rfl (prepareAuthM5SendHC_early_neLen true S K_on K_ro opk _ _ _ _ ?_).toMk htv
  exact hm

private theorem ckSendRecv_ne32 (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (sMst : authM5AtomicTy.denote) (xv : authRecvQAtomicTy.denote) (sSh : shA.denote)
    (h32 : ¬(xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32)) :
    compQFit pqPrimShortRawAns AuShortPTag
      (rawPrimLift1 (ckSendLegRecvHC S K_on K_ro opk)) (.cons ((sMst, xv), sSh) .nil) := by
  unfold ckSendLegRecvHC
  iterate 3 refine compQFit_bind_let ?_
  dsimp only [Expr.eval, Env.get]
  refine compQFit_bind_detNone (prepareAuthM5RecvHC_early_ne32 true S K_on opk _ _ _ _ ?_).toPrim trivial
  exact h32

private theorem mkSendRecv_ne32 (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (sMk : (embedTy mkSendStTy).denote) (xv : authRecvQAtomicTy.denote) (sSh : shA.denote)
    (h32 : ¬(xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32)) :
    compQFit pqMkShortRawAns AuMkShortDom
      (rawMkLift1 (mkSendLegRecvHC S K_on K_ro opk)) (.cons ((sMk, xv), sSh) .nil) := by
  unfold mkSendLegRecvHC
  iterate 8 refine compQFit_bind_let ?_
  dsimp only [Expr.eval, Env.get]
  refine compQFit_bind_detNone (prepareAuthM5RecvHC_early_ne32 true S K_on opk _ _ _ _ ?_).toMk trivial
  exact h32

end IrredSendNeLen

private theorem ckSendCfg_props :
    RShp.le (embedTy (.prod (B 32) (B 32))) (b32, b32) (b32, b32) = true ∧
    RShp.le (sendShadowStTy (embedTy (.prod (B 32) (B 32))))
      (sendShadowShp (embedTy (.prod (B 32) (B 32))) (fun _ => (b32, b32)) prfM5StShpW n0N)
      (sendShadowShp (embedTy (.prod (B 32) (B 32))) (fun _ => (b32, b32)) prfM5StShpW nNext) = true ∧
    RShp.le (sendShadowStTy (embedTy (.prod (B 32) (B 32))))
      (sendShadowShp (embedTy (.prod (B 32) (B 32))) (fun _ => (b32, b32)) prfM5StShpH n0N)
      (sendShadowShp (embedTy (.prod (B 32) (B 32))) (fun _ => (b32, b32)) prfM5StShpH nNext) = true ∧
    RShp.leShift 1560 (sendShadowStHTy (embedTy (.prod (B 32) (B 32))))
      (sendShadowShp (embedTy (.prod (B 32) (B 32))) (fun _ => (b32, b32)) prfM5StShpW nNext, prfIdealShpW nNext)
      (sendShadowShp (embedTy (.prod (B 32) (B 32))) (fun _ => (b32, b32)) prfM5StShpW n0N, prfIdealShpW n0N) = true ∧
    RShp.noM (sendShadowStHTy (embedTy (.prod (B 32) (B 32))))
      (sendShadowShp (embedTy (.prod (B 32) (B 32))) (fun _ => (b32, b32)) prfM5StShpW n0N, prfIdealShpW n0N) = true ∧
    RShp.capsOk (sendShadowStHTy (embedTy (.prod (B 32) (B 32))))
      (sendShadowShp (embedTy (.prod (B 32) (B 32))) (fun _ => (b32, b32)) prfM5StShpW n0N, prfIdealShpW n0N) = true ∧
    RShp.leShift 1560 (sendShadowStHTy (embedTy (.prod (B 32) (B 32))))
      (sendShadowShp (embedTy (.prod (B 32) (B 32))) (fun _ => (b32, b32)) prfM5StShpH nNext, prfIdealShpH nNext)
      (sendShadowShp (embedTy (.prod (B 32) (B 32))) (fun _ => (b32, b32)) prfM5StShpH n0N, prfIdealShpH n0N) = true ∧
    RShp.capsOk (sendShadowStHTy (embedTy (.prod (B 32) (B 32))))
      (sendShadowShp (embedTy (.prod (B 32) (B 32))) (fun _ => (b32, b32)) prfM5StShpH n0N, prfIdealShpH n0N) = true ∧
    rshpNatLeB (sendShadowStHTy (embedTy (.prod (B 32) (B 32))))
      (sendShadowShp (embedTy (.prod (B 32) (B 32))) (fun _ => (b32, b32)) prfM5StShpW n0N, prfIdealShpW n0N)
      (sendShadowShp (embedTy (.prod (B 32) (B 32))) (fun _ => (b32, b32)) prfM5StShpH n0N, prfIdealShpH n0N) = true :=
  ⟨by krfl, by krfl, by krfl, by krfl, by krfl, by krfl, by krfl, by krfl, by krfl⟩

private theorem mkSendCfg_props :
    RShp.le (embedTy slotOfSidTy) (n0N, (sidShp, n0N)) (nNext, (sidShp, nNext)) = true ∧
    RShp.le (sendShadowStTy (embedTy slotOfSidTy))
      (sendShadowShp (embedTy slotOfSidTy) (fun nL => (nL, (sidShp, nL))) prfM5StShpW n0N)
      (sendShadowShp (embedTy slotOfSidTy) (fun nL => (nL, (sidShp, nL))) prfM5StShpW nNext) = true ∧
    RShp.le (sendShadowStTy (embedTy slotOfSidTy))
      (sendShadowShp (embedTy slotOfSidTy) (fun nL => (nL, (sidShp, nL))) prfM5StShpH n0N)
      (sendShadowShp (embedTy slotOfSidTy) (fun nL => (nL, (sidShp, nL))) prfM5StShpH nNext) = true ∧
    RShp.leShift 1560 (sendShadowStHTy (embedTy slotOfSidTy))
      (sendShadowShp (embedTy slotOfSidTy) (fun nL => (nL, (sidShp, nL))) prfM5StShpW nNext, prfIdealShpW nNext)
      (sendShadowShp (embedTy slotOfSidTy) (fun nL => (nL, (sidShp, nL))) prfM5StShpW n0N, prfIdealShpW n0N) = true ∧
    RShp.noM (sendShadowStHTy (embedTy slotOfSidTy))
      (sendShadowShp (embedTy slotOfSidTy) (fun nL => (nL, (sidShp, nL))) prfM5StShpW n0N, prfIdealShpW n0N) = true ∧
    RShp.capsOk (sendShadowStHTy (embedTy slotOfSidTy))
      (sendShadowShp (embedTy slotOfSidTy) (fun nL => (nL, (sidShp, nL))) prfM5StShpW n0N, prfIdealShpW n0N) = true ∧
    RShp.leShift 1560 (sendShadowStHTy (embedTy slotOfSidTy))
      (sendShadowShp (embedTy slotOfSidTy) (fun nL => (nL, (sidShp, nL))) prfM5StShpH nNext, prfIdealShpH nNext)
      (sendShadowShp (embedTy slotOfSidTy) (fun nL => (nL, (sidShp, nL))) prfM5StShpH n0N, prfIdealShpH n0N) = true ∧
    RShp.capsOk (sendShadowStHTy (embedTy slotOfSidTy))
      (sendShadowShp (embedTy slotOfSidTy) (fun nL => (nL, (sidShp, nL))) prfM5StShpH n0N, prfIdealShpH n0N) = true ∧
    rshpNatLeB (sendShadowStHTy (embedTy slotOfSidTy))
      (sendShadowShp (embedTy slotOfSidTy) (fun nL => (nL, (sidShp, nL))) prfM5StShpW n0N, prfIdealShpW n0N)
      (sendShadowShp (embedTy slotOfSidTy) (fun nL => (nL, (sidShp, nL))) prfM5StShpH n0N, prfIdealShpH n0N) = true :=
  ⟨by krfl, by krfl, by krfl, by krfl, by krfl, by krfl, by krfl, by krfl, by krfl⟩

private abbrev ckSendCfg : SendArmCfg :=
  ⟨.prod (B 32) (B 32), fun _ => (b32, b32), ckSendCfg_props.1, ckSendCfg_props.2.1,
    ckSendCfg_props.2.2.1, ckSendCfg_props.2.2.2.1, ckSendCfg_props.2.2.2.2.1,
    ckSendCfg_props.2.2.2.2.2.1, ckSendCfg_props.2.2.2.2.2.2.1, ckSendCfg_props.2.2.2.2.2.2.2.1,
    ckSendCfg_props.2.2.2.2.2.2.2.2⟩

private abbrev mkSendCfg : SendArmCfg :=
  ⟨slotOfSidTy, fun nL => (nL, (sidShp, nL)), mkSendCfg_props.1, mkSendCfg_props.2.1,
    mkSendCfg_props.2.2.1, mkSendCfg_props.2.2.2.1, mkSendCfg_props.2.2.2.2.1,
    mkSendCfg_props.2.2.2.2.2.1, mkSendCfg_props.2.2.2.2.2.2.1, mkSendCfg_props.2.2.2.2.2.2.2.1,
    mkSendCfg_props.2.2.2.2.2.2.2.2⟩

private theorem ckSendKindHandleCH_eq (S : Setup) (Fu : AuthKindFuels) :
    ckSendKindHandleCH S Fu =
      (sendFamily ckMode S ckSendCfg).dispatchC Fu (ckSendArm_sendH S Fu) (ckSendArm_recvH S Fu) := rfl

private theorem mkSendKindHandleCH_eq (S : Setup) (Fu : AuthKindFuels) :
    mkSendKindHandleCH S Fu =
      (sendFamily mkMode S mkSendCfg).dispatchC Fu (mkSendArm_sendH S Fu) (mkSendArm_recvH S Fu) := rfl

private abbrev sendInitC {F : M5PrfFlavor} (m : PrfMode F) {X : Ty pqAtomicSig}
    (initLeg : QueryBudget → Comp pqAtomicOps m.AI.toIface [F.X] (.prod .unit (sendStTy X)))
    (b : QueryBudget) : Comp pqAtomicOps m.AI.toIface [F.X] (.prod .unit (sendShadowStHTy X)) :=
  shadowInitC (.bind (initLeg b) (.ret (.pair (.fst .v0) (.pair (.snd .v0) emptyRoBothAvlE))))
    (.nil : Expr pqAtomicOps [.prod .unit (sendShadowStTy X), F.X] shA)

private abbrev sendArmSendC {F : M5PrfFlavor} (m : PrfMode F) (S : Setup) (cfg : SendArmCfg)
    {J : Iface pqSig F.T} (tl : TagLift J m.AI)
    (cLegSend : QueryBudget → Bool →
      Comp pqxdhOps J [.prod (.prod (sendStPT cfg.XPT) sendQTy) idealShadowTy]
        (.prod (.prod authRespTy (sendStPT cfg.XPT)) idealShadowTy))
    (b : QueryBudget) (opk : Bool) :
    Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, sendShadowStHTy cfg.X, (authCodec S).Q]
      (.prod (authCodec S).R (sendShadowStHTy cfg.X)) :=
  shadowBindC (sh := shA)
    (liftM5Comp1 tl (cLegSend b opk) (.pair (.pair (.fst .v1) .v0) .v2))
    (syncSendShadowRespC m (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2))

set_option linter.style.haveILetI false in
private noncomputable def mkSendShapePack (F : M5PrfFlavor) (m : PrfMode F) (S : Setup) (cfg : SendArmCfg)
    {J : Iface pqSig F.T} (tl : TagLift J m.AI)
    (initLeg : QueryBudget → Comp pqAtomicOps m.AI.toIface [F.X] (.prod .unit (sendStTy cfg.X)))
    (handleC : QueryBudget → Comp pqAtomicOps m.AI.toIface [sendShadowStHTy cfg.X, (authCodec S).Q]
      (.prod (authCodec S).R (sendShadowStHTy cfg.X)))
    (cLegSend : QueryBudget → Bool →
      Comp pqxdhOps J [.prod (.prod (sendStPT cfg.XPT) sendQTy) idealShadowTy]
        (.prod (.prod authRespTy (sendStPT cfg.XPT)) idealShadowTy))
    (aRecv : QueryBudget → Bool → Comp pqAtomicOps m.AI.toIface
      [authRecvQAtomicTy, sendShadowStHTy cfg.X, (authCodec S).Q]
      (.prod (authCodec S).R (sendShadowStHTy cfg.X)))
    (hHandleEq : ∀ b, handleC b =
      (sendFamily m S cfg).dispatchC (AuthKindFuels.ofBudget S b)
        (sendArmSendC m S cfg tl cLegSend b) (aRecv b))
    (sp : QueryBudget → ArmSplitNums)
    (hcOn : ∀ b,
      let Fu := AuthKindFuels.ofBudget S b
      180000 + 825 * Fu.K_ro + 8500 * bits Fu.K_cap ≤ (sp b).cOn)
    (hcOff : ∀ b,
      let Fu := AuthKindFuels.ofBudget S b
      4420 * bits Fu.K_cap + 1750 ≤ (sp b).cOff)
    (hOps : ∀ b, redOpsB pqAuthMFOpB
      ({ σ := sendShadowStHTy cfg.X, init := m.hAI ▸ sendInitC m initLeg b,
         handle := m.hAI ▸ handleC b,
         finish := m.hAI ▸ shadowFstC (sh := shA) (sendFinishC m S (AuthKindFuels.ofBudget S b)) } :
        CostedReduction pqAtomicOps F.I (authSpec S) (authCodec S) F.X .unit .bool .bool) = true)
    (hInRange : ∀ b,
      compQPred m.tagInRange (m.initClamp (m.hAI ▸ sendInitC m initLeg b)) = true ∧
      compQPred m.tagInRange (m.hAI ▸ handleC b) = true ∧
      compQPred m.tagInRange
        (m.hAI ▸ shadowFstC (sh := shA) (sendFinishC m (X := cfg.X) S (AuthKindFuels.ofBudget S b))) = true)
    (hNoQInit : ∀ b w (hw : 0 < w),
      compQPred (fun _ => false)
        (reSampC (F.sampFn w hw) (m.canonC (m.initClamp (m.hAI ▸ sendInitC m initLeg b)))) = true)
    (hEvalInitDom : ∀ b, checkWp1 ((), sendStShp cfg.X cfg.xS prfM5StShpW n0N) 100 0 0 0
      (evalCompR m.AI.toIface m.hooksDom true [] (.cons m.inShp .nil) (initLeg b)) = true)
    (hEvalInitHon : ∀ b, checkHon1 ((), sendStShp cfg.X cfg.xS prfM5StShpH n0N)
      (evalCompR m.AI.toIface m.hooksHon true [] (.cons m.inShp .nil) (initLeg b)) = true)
    (hCapsInit : ∀ b, CapsOk (AuthKindFuels.ofBudget S b) (compLoopCaps m.AI.toIface (initLeg b)) [])
    (hLitsInit : ∀ b {N0}, b.q_total ≤ N0 → CompNatLitsOk m.AI.toIface N0 (AuthAtomicSmpOk N0) (initLeg b))
    (hEvalSendDom : ∀ b opk,
      checkWp1 ((prfRespOnOutW, sendStShp cfg.X cfg.xS prfM5StShpW nNext), prfIdealShpW nNext)
        3910000000 140000000 230000 0
        (evalCompR m.AI.toIface m.hooksDom true tsSend
          (env1 ((sendStShp cfg.X cfg.xS prfM5StShpW n0N, sendShW), prfIdealShpW n0N))
          (mapComp tl (cLegSend b opk))) = true)
    (hEvalSendShort : ∀ b opk,
      checkShort (evalCompR pqPrfMkIface pqMkHooksShort true tsSend
        (env1 ((sendStShp cfg.X cfg.xS prfM5StShpW n0N, sendShW), prfIdealShpW n0N))
        (m.toMk (mapComp tl (cLegSend b opk)))) = true)
    (hEvalSendHon : ∀ b opk,
      checkHon1 (t := embedTy _)
        ((prfRespSendOutH S, sendStShp cfg.X cfg.xS prfM5StShpH nNext), prfIdealShpH nNext)
        (evalCompR m.AI.toIface m.hooksHon true tsSend
          (env1 ((sendStShp cfg.X cfg.xS prfM5StShpH n0N, sendShH), prfIdealShpH n0N))
          (mapComp tl (cLegSend b opk))) = true)
    (hCapsSend : ∀ b opk,
      CapsOk (AuthKindFuels.ofBudget S b) (compLoopCaps m.AI.toIface (mapComp tl (cLegSend b opk))) tsSend)
    (hLitsSend : ∀ b opk, compLitsLeBI m.AI.toIface rfl 4096 (mapComp tl (cLegSend b opk)) = true)
    (hCapOutSend : RShp.capsOk (.prod (.prod authRespAtomicTy (sendStTy cfg.X)) shA)
      ((prfRespSendOutH S, sendStShp cfg.X cfg.xS prfM5StShpH nNext), prfIdealShpH nNext) = true)
    (hSendNeLen : ∀ b opk sS xv sSh, xv.2.2.2.1.length ≠ xv.2.2.2.2.length →
      ∀ tv ∈ gsupp m.AI.toIface m.honAns (wireEval (mapComp tl (cLegSend b opk)) (.cons ((sS, xv), sSh) .nil)),
        tv = ((.inl (), (sS.1, sS.2.1, sS.2.2.1 + 1, sS.2.2.2.1, sS.2.2.2.2)), sSh))
    (hRecvDom : ∀ {b w n k} (_hs : UnboundedAuthSide S b w n) (_hk : k < b.q_total)
      {s : (sendShadowStHTy cfg.X).denote}
      (_hS : AbsVal.Sat pqBaseAbs w (sendShadowStHTy cfg.X)
        (RShp.toAbsVal 0 0 (prfN0 b k) _ ((sendFamily m S cfg).stHW n0N)) s) (t : AuthQuery S),
      (sendFamily m S cfg).ArmDomOk recvShW 4451000000 900000000 200000 (aRecv b) b w k s t)
    (hRecvShort : ∀ {b w n k} (_hs : UnboundedAuthSide S b w n) (_hk : k < b.q_total)
      {s : (sendShadowStHTy cfg.X).denote}
      (_hS : AbsVal.Sat pqBaseAbs w (sendShadowStHTy cfg.X)
        (RShp.toAbsVal 0 0 (prfN0 b k) _ ((sendFamily m S cfg).stHW n0N)) s) (t : AuthQuery S),
      (sendFamily m S cfg).ArmShortOk recvShW (aRecv b) b w k s t)
    (hRecvHon : ∀ {b w n c} (_hs : UnboundedAuthSide S b w n) (_hsum : c < b.q_total)
      {s : (sendShadowStHTy cfg.X).denote} (t : AuthQuery S) (_ht : ((authGame S).encQ t).length ≤ n),
      (sendFamily m S cfg).RecvHonOk (aRecv b) b w n c s t) :
    M5PrfShapePack F S
      (fun b w hw => reSampR (F.sampFn w hw)
        ⟨sendShadowStHTy cfg.X, m.canonC (m.initClamp (m.hAI ▸ sendInitC m initLeg b)),
          m.canonC (m.hAI ▸ handleC b),
          m.canonC (m.hAI ▸ shadowFstC (sh := shA) (sendFinishC m S (AuthKindFuels.ofBudget S b)))⟩) sp :=
  let fam := sendFamily m S cfg
  mkPrfShapePack F m S (sendInitC m initLeg) handleC
    (fun b => shadowFstC (sh := shA) (sendFinishC m S (AuthKindFuels.ofBudget S b)))
    sp fam.stHW fam.stHH cfg.hStWCaps hOps hInRange hNoQInit
    (fun {b _ _} hs x =>
      prfInit_dom m hs (by decide) (initLeg b) (.pair (.fst .v0) (.pair (.snd .v0) emptyRoBothAvlE))
        ((), sendStShp cfg.X cfg.xS prfM5StShpW n0N) (sendShadowShp cfg.X cfg.xS prfM5StShpW n0N)
        (hEvalInitDom b) (hCapsInit b) (fun h => hLitsInit b h) x
        (fun _ h => ⟨trivial, trivial, h⟩)
        (fun _ => by
          dsimp only [exprWork, Expr.v0]
          rw [m.siteD_opX]
          omega)
        (fun _ hp hEmp => ⟨hp.2, hEmp⟩))
    (fun {b w n k} hs hk {s} hS t hq => by
      rw [hHandleEq b]
      exact fam.dispatchDom hs hk (hcOn b) (hcOff b) (sendArmSendC m S cfg tl cLegSend b) (aRecv b) s t hq hS
        (fun opk xv hCtx hN hFs hFq hFxv hxv =>
          sendLeg_dom m hCtx hN cfg.XPT cfg.xS tl sendShW (cLegSend b opk) (hEvalSendDom b opk)
            (hCapsSend b opk) (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) opk).2.1 (hLitsSend b opk)
            _ rfl xv s ((authCodec S).qenc t) hFxv hFs hFq hxv hS (by
              clear * -
              omega))
        (hRecvDom hs hk hS t))
    (fun {b w n k} hs hk {s} hS t hq => by
      rw [hHandleEq b]
      exact fam.dispatchShort hs hk (sendArmSendC m S cfg tl cLegSend b) (aRecv b) s t hq hS
        (fun opk xv hCtx hN hFs hFxv hxv => by
          rcases s with ⟨⟨sS, sAvl⟩, sSh⟩
          have hQ := m.certMkShort hCtx (Nat.zero_le _) hN rfl (hEvalSendShort b opk)
            (m.caps_toMk _ ▸ hCapsSend b opk)
            (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) opk).2.1
            ((m.lits_toMk _).symm.trans (hLitsSend b opk))
            (.cons ((sS, xv), sSh) .nil) ⟨⟨⟨hFs.1.1, hFxv⟩, hFs.2⟩, trivial⟩
            ⟨⟨⟨hS.1.1, hxv⟩, hS.2⟩, trivial⟩
          exact compQFit_shadowBindC_gen (σR := sendShadowStTy cfg.X)
            (liftM5Comp1 tl (cLegSend b opk) (.pair (.pair (.fst .v1) .v0) .v2))
            (syncSendShadowRespC m (AuthKindFuels.ofBudget S b).K_cap .v0 (.snd .v2)) xv (sS, sAvl) sSh
            (.cons ((authCodec S).qenc t) .nil)
            (compQFit_liftM5Comp1_gen tl (cLegSend b opk) (.pair (.pair (.fst .v1) .v0) .v2)
              (.cons xv (.cons (t := sendShadowStTy cfg.X) (sS, sAvl) (.cons sSh (.cons ((authCodec S).qenc t) .nil))))
              hQ)
            fun _ => compQFit_syncResp_noQ _ _ _ _ _)
        (hRecvShort hs hk hS t))
    (fun {b w n c} hs hc {s} hS bv => by
      rcases s with ⟨⟨sS, sAvl⟩, sSh⟩
      have hFs := valFitsW_of_sat_rshp (prf_ctx hs (M := 0) (k := c) (Nat.zero_le _) (by omega)) cfg.hStWCaps hS
      exact sendFinish_raw m hs hc sS sAvl sSh bv hFs hS)
    (fun {b _ _} hs x =>
      prfInit_hon m hs (initLeg b) (.pair (.fst .v0) (.pair (.snd .v0) emptyRoBothAvlE))
        ((), sendStShp cfg.X cfg.xS prfM5StShpH n0N) (sendShadowShp cfg.X cfg.xS prfM5StShpH n0N)
        (hEvalInitHon b) (hCapsInit b) (fun h => hLitsInit b h) x
        (fun _ h => ⟨trivial, trivial, h⟩)
        (fun _ => by
          dsimp only [exprWork, Expr.v0]
          rw [m.honSiteD_opX]
          omega)
        (fun _ hp hEmp => ⟨hp.2, hEmp⟩))
    (fun {b w n c} hs hsum {s} hR hH t ht => by
      rw [hHandleEq b]
      exact fam.dispatchHon hs hsum (sendArmSendC m S cfg tl cLegSend b) (aRecv b) s t ht hR hH
        (fun opk xv _ _ hS hFs hFq hxvH hFxv v hv => by
          rcases s with ⟨⟨sS, sAvl⟩, sSh⟩
          dsimp only [sendArmSendC] at hv
          obtain ⟨tv, htv, hp, hvSh⟩ := gsupp_shadowBindC (σR := sendShadowStTy cfg.X) _ _ xv (sS, sAvl) sSh
            (.cons ((authCodec S).qenc t) .nil) hv
          exact sendLegSend_hon m hs hsum rfl cfg.hxNext cfg.hStHLe hCapOutSend
            (mapComp tl (cLegSend b opk)) (hEvalSendHon b opk) (hCapsSend b opk) (hLitsSend b opk)
            t xv sS sAvl sSh hS hFs hFq hFxv hxvH (hSendNeLen b opk sS xv sSh)
            (gsupp_liftM5Comp1 tl (cLegSend b opk) _ _ htv) hp hvSh)
        (hRecvHon hs hsum t ht))

section SendRecvHelpers
attribute [local irreducible] ckSendLegRecvHC mkSendLegRecvHC

private theorem ckSend_recvDom (S : Setup) {b : QueryBudget} {w k : ℕ}
    {s : (sendShadowStHTy ckSendCfg.X).denote}
    (hS : AbsVal.Sat pqBaseAbs w (sendShadowStHTy ckSendCfg.X)
      (RShp.toAbsVal 0 0 (prfN0 b k) _ ((sendFamily ckMode S ckSendCfg).stHW n0N)) s) (t : AuthQuery S) :
    (sendFamily ckMode S ckSendCfg).ArmDomOk recvShW 4451000000 900000000 200000
      (ckSendArm_recvH S (AuthKindFuels.ofBudget S b)) b w k s t := by
  intro opk xv hCtx hN hFs hFq hFxv hxv
  let Fu := AuthKindFuels.ofBudget S b
  rcases s with ⟨⟨sCk, sAvl⟩, sSh⟩
  have hRecvC := ckMode.certDom1 hCtx (Nat.zero_le _)
    (eval_ckSendRecv_dom S Fu.K_on Fu.K_ro opk) (capsOk_ckSendRecv S Fu opk).1
    (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) opk).2.2.1
    (compNatLitsOk_of_leBI _ rfl hN _ (lits_ckSendRecv S Fu.K_on Fu.K_ro opk))
    (.cons ((sCk.2.2.2.2, xv), sSh) .nil) ⟨⟨⟨hFs.1.1.2.2.2.2, hFxv⟩, hFs.2⟩, trivial⟩
    ⟨⟨⟨hS.1.1.2.2.2.2, hxv⟩, hS.2⟩, trivial⟩
    (P := fun p => AbsVal.Sat pqBaseAbs w (.prod authRespAtomicTy authM5AtomicTy)
        (RShp.toAbsVal 0 0 (prfN0 b k) _ (prfRespOnOutW, prfM5StShpW nNext)) p.1 ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 (prfN0 b k) _ (prfIdealShpW nNext)) p.2)
    (fun _ h => h) (cap := 2600000000 + 900000000 * Fu.K_on + 200000 * Fu.K_ro) (by
      simp only [Nat.zero_mul, Nat.add_zero]
      exact le_rfl)
  unfold ckSendArm_recvH
  refine compOkAt_mono (compOkAt_shadowBindC (σR := ckSendShadowStTy)
    (liftM5Comp1 tlAuthPrim (ckSendLegRecvHC S Fu.K_on Fu.K_ro opk) (.pair (.pair (ckAtomMstE (.fst .v1)) .v0) .v2))
    (.bind (syncM5ShadowRespC Fu.K_cap .v0 (.snd .v2))
      (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v3) (.snd .v0)))))
    xv (sCk, sAvl) sSh (.cons ((authCodec S).qenc t) .nil)
    (P1 := fun tv sh' => AbsVal.Sat pqBaseAbs w (.prod authRespAtomicTy authM5AtomicTy)
        (RShp.toAbsVal 0 0 (prfN0 b k) _ (prfRespOnOutW, prfM5StShpW nNext)) tv ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 (prfN0 b k) _ (prfIdealShpW nNext)) sh')
    (P2 := fun r1 s1 sh1 => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 (prfN0 b k) _ prfRespOnOutW) r1 ∧
      AbsVal.Sat pqBaseAbs w ckSendShadowStTy (RShp.toAbsVal 0 0 (prfN0 b k) _ (ckShadowStW nNext)) s1 ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 (prfN0 b k) _ (prfIdealShpW nNext)) sh1)
    (w1 := 2600000000 + 900000000 * Fu.K_on + 200000 * Fu.K_ro)
    (w2 := 1000000 + 25000000 * (2 * bits Fu.K_cap + 2)) ⟨hFxv, hFs, hFq, trivial⟩
    (compOkAt_liftM5Comp1_raw tlAuthPrim (ckSendLegRecvHC S Fu.K_on Fu.K_ro opk)
      (.pair (.pair (ckAtomMstE (.fst .v1)) .v0) .v2)
      (.cons xv (.cons (t := ckSendShadowStTy) (sCk, sAvl) (.cons sSh (.cons ((authCodec S).qenc t) .nil))))
      ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩ rfl hRecvC)
    fun tv _ hftv _ htv => compOkAt_mono
      (compOkAt_bind (w1 := 1000000 + 25000000 * (2 * bits Fu.K_cap + 2)) (w2 := 0)
        ⟨hftv, hFxv, hFs.1, hFq, trivial⟩
        (syncResp_dom ckMode (S := S) hCtx hN tv xv sCk sAvl ((authCodec S).qenc t)
          ⟨hftv, hFxv, hFs.1, hFq, trivial⟩ (.snd (.fst .v0)) trivial rfl htv.1.2 hS.1.2)
        fun p _ ⟨hp1, hp2, hrb⟩ => compOkAt_ret (cap := 0)
          ⟨trivial, ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩⟩
          ⟨hp1.symm ▸ htv.1.1, ⟨⟨trivial, sat_n0N_nNext hS.1.1.2.1,
            sat_n0N_nNext hS.1.1.2.2.1, hS.1.1.2.2.2.1, by
              change AbsVal.Sat pqBaseAbs w authM5AtomicTy
                (RShp.toAbsVal 0 0 (prfN0 b k) _ (prfM5StShpW nNext)) p.2.1
              rw [hp2]
              exact htv.1.2⟩, hrb⟩, htv.2⟩ (by rfl))
      (fun _ h => h) (Nat.add_zero _).le)
    (fun _ h => h) (by
      dsimp only [Fu]
      clear * -
      omega)

private theorem ckSend_recvShort (S : Setup) {b : QueryBudget} {w k : ℕ}
    {s : (sendShadowStHTy ckSendCfg.X).denote}
    (hS : AbsVal.Sat pqBaseAbs w (sendShadowStHTy ckSendCfg.X)
      (RShp.toAbsVal 0 0 (prfN0 b k) _ ((sendFamily ckMode S ckSendCfg).stHW n0N)) s) (t : AuthQuery S) :
    (sendFamily ckMode S ckSendCfg).ArmShortOk recvShW
      (ckSendArm_recvH S (AuthKindFuels.ofBudget S b)) b w k s t := by
  intro opk xv hCtx hN hFs hFxv hxv
  let Fu := AuthKindFuels.ofBudget S b
  rcases s with ⟨⟨sCk, sAvl⟩, sSh⟩
  have hQ := prf_recvLeg_short ckMode hCtx hN (stPT := authM5StateTy) (resPT := RSM5) (prfM5StShpW n0N)
    (rawPrimLift1 (ckSendLegRecvHC S Fu.K_on Fu.K_ro opk))
    (eval_ckSendRecv_short32 S Fu.K_on Fu.K_ro opk) (capsOk_ckSendRecv S Fu opk).2
    (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) opk).2.2.1
    ((ckMode.lits_toMk _).symm.trans (lits_ckSendRecv S Fu.K_on Fu.K_ro opk))
    sCk.2.2.2.2 xv sSh hFs.1.1.2.2.2.2 hFxv hFs.2 hS.1.1.2.2.2.2 hxv hS.2
    (ckSendRecv_ne32 S Fu.K_on Fu.K_ro opk sCk.2.2.2.2 xv sSh)
  unfold ckSendArm_recvH
  exact compQFit_shadowBindC_gen (σR := ckSendShadowStTy)
    (liftM5Comp1 tlAuthPrim (ckSendLegRecvHC S Fu.K_on Fu.K_ro opk) (.pair (.pair (ckAtomMstE (.fst .v1)) .v0) .v2))
    (.bind (syncM5ShadowRespC Fu.K_cap .v0 (.snd .v2))
      (.ret (.pair (.fst .v0) (ckAtomRebuildShadowE (.fst .v3) (.snd .v0)))))
    xv (sCk, sAvl) sSh (.cons ((authCodec S).qenc t) .nil)
    (compQFit_liftM5Comp1_gen tlAuthPrim (ckSendLegRecvHC S Fu.K_on Fu.K_ro opk)
      (.pair (.pair (ckAtomMstE (.fst .v1)) .v0) .v2)
      (.cons xv (.cons (t := ckSendShadowStTy) (sCk, sAvl) (.cons sSh (.cons ((authCodec S).qenc t) .nil)))) hQ)
    fun _ => ⟨by
      dsimp only [syncM5ShadowRespC]
      exact compQFit_syncResp_noQ Fu.K_cap (.snd (.fst .v0)) .v0 (.snd .v2) _, fun _ _ => trivial⟩

private theorem ckRecvHon_le (S : Setup) :
    RShp.le (embedTy RSM5)
      (RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), prfM5StShpH nNext)
      (RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), prfM5StShpH nNext) = true := by krfl

private theorem mkRecvHon_le (S : Setup) :
    RShp.le (embedTy (.prod authRespTy mkSendStTy))
      (RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), mkStShpH nNext)
      (RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), mkStShpH nNext) = true := by krfl

private theorem ckSendOut_capsOk (S : Setup) :
    RShp.capsOk (.prod (.prod authRespAtomicTy (sendStTy ckSendCfg.X)) shA)
      ((prfRespSendOutH S, sendStShp ckSendCfg.X ckSendCfg.xS prfM5StShpH nNext), prfIdealShpH nNext) = true := by krfl

private theorem mkSendOut_capsOk (S : Setup) :
    RShp.capsOk (.prod (.prod authRespAtomicTy (sendStTy mkSendCfg.X)) shA)
      ((prfRespSendOutH S, sendStShp mkSendCfg.X mkSendCfg.xS prfM5StShpH nNext), prfIdealShpH nNext) = true := by krfl

private theorem compQPred_reSampC_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (p : I.Tag → Bool) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t),
      compQPred (I := reSampI I f) p (reSampC f c) = compQPred (I := I) p c := by
  intro Γ t c; induction c <;> simp_all [reSampC, compQPred, reSampI]

private theorem compQPred_mapQueryComp_false {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T}
    (f : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g)) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t),
      compQPred (fun _ => false) c = true →
      compQPred (fun _ => false) (mapQueryComp f c) = true := by
  intro Γ t c h; rw [PqAuthRegimeArms.mapQueryComp_eq_self_of_noQueriesB f c h]; exact h

private theorem ckSendInit_noQ (S : Setup) (b : QueryBudget) :
    compQPred (fun _ => false) (ckMode.initClamp (sendInitC ckMode (fun b => rawPrimLift1 (ckSendInitDslK S b.q_total)) b)) = true :=
  (compQPred_eq_fast pqAuthPrimIface (fun _ => rfl) _).trans (by krfl)

private theorem mkSendInit_noQ (S : Setup) (b : QueryBudget) :
    compQPred (fun _ => false) (sendInitC mkMode (fun b => rawMkLift1 (mkSendInitDslK S b.q_total)) b) = true :=
  (compQPred_eq_fast pqPrfMkIface (fun _ => rfl) _).trans (by krfl)

private theorem ckSend_recvHon (S : Setup) {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total)
    {s : (sendShadowStHTy ckSendCfg.X).denote} (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n) :
    (sendFamily ckMode S ckSendCfg).RecvHonOk
      (ckSendArm_recvH S (AuthKindFuels.ofBudget S b)) b w n c s t := by
  intro opk msg xv hCtx hN hS hFs hFq hP v hv
  let Fu := AuthKindFuels.ofBudget S b
  rcases s with ⟨⟨sCk, sAvl⟩, sSh⟩
  unfold ckSendArm_recvH at hv
  obtain ⟨tv, htv, hp, hvSh⟩ := gsupp_shadowBindC (σR := ckSendShadowStTy) _ _ xv (sCk, sAvl) sSh
    (.cons ((authCodec S).qenc t) .nil) hv
  obtain ⟨hRlen, hFtv1, hResS, hSh'⟩ := prf_recv_hon_core ckMode hs hsum (Fu := Fu) rfl
    (stPT := authM5StateTy) (resPT := RSM5) (prfM5StShpH n0N)
    (RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), prfM5StShpH nNext)
    (respRecvOutH S, prfM5StShpH nNext) (respRecvShortKemOutH S, prfM5StShpH nNext)
    Prod.fst (fun h => h.1) (fun h => h.1) (rawPrimLift1 (ckSendLegRecvHC S Fu.K_on Fu.K_ro opk))
    (eval_ckSendRecv_honSt S Fu.K_on Fu.K_ro opk) (eval_ckSendRecv_hon S Fu.K_on Fu.K_ro opk)
    (eval_ckSendRecv_shortKem S Fu.K_on Fu.K_ro opk) (capsOk_ckSendRecv S Fu opk).1
    (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) opk).2.2.1 (lits_ckSendRecv S Fu.K_on Fu.K_ro opk)
    t ht msg xv sCk.2.2.2.2 sSh ⟨⟨⟨hFs.1.1.2.2.2.2, hP.2.2.2.2.2⟩, hFs.2⟩, trivial⟩
    hS.1.1.2.2.2.2 hS.2 hP (ckRecvHon_le S) (gsupp_liftM5Comp1 tlAuthPrim _ _ _ htv)
  obtain ⟨q, hq', hp⟩ := mem_gsupp_bind hp
  have hpEq := mem_gsupp_pure hp
  obtain ⟨hq1, hq2, hSync⟩ := gsupp_syncResp_hon ckMode (S := S) hCtx hN tv.1 xv sCk sAvl ((authCodec S).qenc t)
    ⟨hFtv1, hP.2.2.2.2.2, hFs.1, hFq, trivial⟩ (.snd (.fst .v0)) trivial rfl hResS.2 hS.1.2 hq'
  have hv1 : v.1 = q.1 := congrArg Prod.fst hpEq
  have hv21 : v.2.1 = ((sCk.1, sCk.2.1, sCk.2.2.1, sCk.2.2.2.1, q.2.1), q.2.2) := congrArg Prod.snd hpEq
  exact ⟨hv1.symm ▸ hq1.symm ▸ hRlen, ⟨prfN0 b (c + 1), sat_rshp_step_sameM ckSendCfg.hStHLe (prfN0_step b c)
    ⟨hv21.symm ▸ ⟨⟨trivial, sat_n0N_nNext hS.1.1.2.1,
      sat_n0N_nNext hS.1.1.2.2.1, hS.1.1.2.2.2.1, hq2.symm ▸ hResS.2⟩, hSync⟩,
      hvSh.symm ▸ hSh'⟩⟩⟩

private theorem mkSend_recvShort (S : Setup) {b : QueryBudget} {w k : ℕ}
    {s : (sendShadowStHTy mkSendCfg.X).denote}
    (hS : AbsVal.Sat pqBaseAbs w (sendShadowStHTy mkSendCfg.X)
      (RShp.toAbsVal 0 0 (prfN0 b k) _ ((sendFamily mkMode S mkSendCfg).stHW n0N)) s) (t : AuthQuery S) :
    (sendFamily mkMode S mkSendCfg).ArmShortOk recvShW
      (mkSendArm_recvH S (AuthKindFuels.ofBudget S b)) b w k s t := by
  intro opk xv hCtx hN hFs hFxv hxv
  let Fu := AuthKindFuels.ofBudget S b
  rcases s with ⟨⟨sMk, sAvl⟩, sSh⟩
  have hQ := prf_recvLeg_short mkMode hCtx hN (stPT := mkSendStTy) (resPT := .prod authRespTy mkSendStTy)
    (mkStShpW n0N) (rawMkLift1 (mkSendLegRecvHC S Fu.K_on Fu.K_ro opk))
    (eval_mkSendRecv_short32 S Fu.K_on Fu.K_ro opk) (capsOk_mkSendRecv S Fu opk)
    (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) opk).2.2.2.1
    (lits_mkSendRecv S Fu.K_on Fu.K_ro opk) sMk xv sSh hFs.1.1 hFxv hFs.2 hS.1.1 hxv hS.2
    (mkSendRecv_ne32 S Fu.K_on Fu.K_ro opk sMk xv sSh)
  unfold mkSendArm_recvH
  exact compQFit_shadowBindC_gen (σR := mkSendShadowStTy)
    (liftM5Comp1 tlPrfMk (mkSendLegRecvHC S Fu.K_on Fu.K_ro opk) (.pair (.pair (.fst .v1) .v0) .v2))
    (syncMkSendShadowRespC Fu.K_cap .v0 (.snd .v2))
    xv (sMk, sAvl) sSh (.cons ((authCodec S).qenc t) .nil)
    (compQFit_liftM5Comp1_gen tlPrfMk (mkSendLegRecvHC S Fu.K_on Fu.K_ro opk)
      (.pair (.pair (.fst .v1) .v0) .v2)
      (.cons xv (.cons (t := mkSendShadowStTy) (sMk, sAvl) (.cons sSh (.cons ((authCodec S).qenc t) .nil)))) hQ)
    fun _ => by
      dsimp only [syncMkSendShadowRespC]
      exact compQFit_syncResp_noQ Fu.K_cap (sendAtomMstE (.snd (.fst .v0))) .v0 (.snd .v2) _

private theorem mkSend_recvHon (S : Setup) {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n) (hsum : c < b.q_total)
    {s : (sendShadowStHTy mkSendCfg.X).denote} (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n) :
    (sendFamily mkMode S mkSendCfg).RecvHonOk
      (mkSendArm_recvH S (AuthKindFuels.ofBudget S b)) b w n c s t := by
  intro opk msg xv hCtx hN hS hFs hFq hP v hv
  let Fu := AuthKindFuels.ofBudget S b
  rcases s with ⟨⟨sMk, sAvl⟩, sSh⟩
  unfold mkSendArm_recvH at hv
  obtain ⟨tv, htv, hp, hvSh⟩ := gsupp_shadowBindC (σR := mkSendShadowStTy) _ _ xv (sMk, sAvl) sSh
    (.cons ((authCodec S).qenc t) .nil) hv
  obtain ⟨hRlen, hFtv1, hResS, hSh'⟩ := prf_recv_hon_core mkMode hs hsum (Fu := Fu) rfl
    (stPT := mkSendStTy) (resPT := .prod authRespTy mkSendStTy) (mkStShpH n0N)
    (RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), mkStShpH nNext)
    (respRecvOutH S, mkStShpH nNext) (respRecvShortKemOutH S, mkStShpH nNext)
    Prod.fst (fun h => h.1) (fun h => h.1) (rawMkLift1 (mkSendLegRecvHC S Fu.K_on Fu.K_ro opk))
    (eval_mkSendRecv_honSt S Fu.K_on Fu.K_ro opk) (eval_mkSendRecv_hon S Fu.K_on Fu.K_ro opk)
    (eval_mkSendRecv_shortKem S Fu.K_on Fu.K_ro opk) (capsOk_mkSendRecv S Fu opk)
    (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) opk).2.2.2.1 (lits_mkSendRecv S Fu.K_on Fu.K_ro opk)
    t ht msg xv sMk sSh ⟨⟨⟨hFs.1.1, hP.2.2.2.2.2⟩, hFs.2⟩, trivial⟩ hS.1.1 hS.2 hP (mkRecvHon_le S)
    (gsupp_liftM5Comp1 tlPrfMk _ _ _ htv)
  obtain ⟨hv1, hv21, hSync⟩ := gsupp_syncResp_hon mkMode (S := S) hCtx hN tv.1 xv sMk sAvl ((authCodec S).qenc t)
    ⟨hFtv1, hP.2.2.2.2.2, hFs.1, hFq, trivial⟩ (sendAtomMstE (.snd (.fst .v0))) trivial rfl hResS.2.2.2.2.2 hS.1.2 hp
  exact ⟨hv1.symm ▸ hRlen, ⟨prfN0 b (c + 1), sat_rshp_step_sameM mkSendCfg.hStHLe (prfN0_step b c)
    ⟨⟨hv21.symm ▸ hResS.2, hSync⟩, hvSh.symm ▸ hSh'⟩⟩⟩

end SendRecvHelpers

/-- Dynamic shape, `exactX`, and honest-run bundle for Audit-M5 Arm 5 (`ckSend`). -/
noncomputable def m5CkSendShape (S : Setup) :
    M5PrfShapePack ckFlavor S (canonM5CkSendR S) (m5CkSendSplitNums S) :=
  mkSendShapePack ckFlavor ckMode S ckSendCfg tlAuthPrim
    (fun b => rawPrimLift1 (ckSendInitDslK S b.q_total))
    (fun b => ckSendKindHandleCH S (AuthKindFuels.ofBudget S b))
    (fun b opk => ckSendLegSendHC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk)
    (fun b => ckSendArm_recvH S (AuthKindFuels.ofBudget S b))
    (fun b => ckSendKindHandleCH_eq S (AuthKindFuels.ofBudget S b)) (m5CkSendSplitNums S)
    (fun b => by
      rw [m5CkSendSplitNums_cOn]
      omega)
    (fun b => by rw [m5CkSendSplitNums_cOff])
    (ckSendH_pqAuthMFOpB S) (ckSend_inRange_all S)
    (fun b w hw => (compQPred_reSampC_eq _ _ _).trans (compQPred_mapQueryComp_false _ _ (ckSendInit_noQ S b)))
    (fun b => eval_ckSendInit_dom S b.q_total) (fun b => eval_ckSendInit_hon S b.q_total)
    (fun _ => trivial) (fun _ {_} h => lits_ckSendInit S h)
    (fun b opk => eval_ckSendSend_dom S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk)
    (fun b opk => eval_ckSendSend_short S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk)
    (fun b opk => eval_ckSendSend_hon S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk)
    (fun b opk => (capsOk_ckSendSend S (AuthKindFuels.ofBudget S b) opk).1)
    (fun b opk => lits_ckSendSend S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk)
    (ckSendOut_capsOk S)
    (fun b opk sS xv sSh hm _ htv =>
      ckSendLegSendHC_hon_neLen S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk
        sS xv sSh hm htv)
    (fun {_ _ _ _} _ _ {_} hS => ckSend_recvDom S hS)
    (fun {_ _ _ _} _ _ {_} hS => ckSend_recvShort S hS)
    (fun hs hsum => ckSend_recvHon S hs hsum)

/-- Dynamic shape, `exactX`, and honest-run bundle for Audit-M5 Arm 7 (`mkSend`). -/
noncomputable def m5MkSendShape (S : Setup) :
    M5PrfShapePack mkFlavor S (canonM5MkSendR S) (m5MkSendSplitNums S) :=
  mkSendShapePack mkFlavor mkMode S mkSendCfg tlPrfMk
    (fun b => rawMkLift1 (mkSendInitDslK S b.q_total))
    (fun b => mkSendKindHandleCH S (AuthKindFuels.ofBudget S b))
    (fun b opk => mkSendLegSendHC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk)
    (fun b => mkSendArm_recvH S (AuthKindFuels.ofBudget S b))
    (fun b => mkSendKindHandleCH_eq S (AuthKindFuels.ofBudget S b)) (m5MkSendSplitNums S)
    (fun b => by
      rw [m5MkSendSplitNums_cOn]
      omega)
    (fun b => by rw [m5MkSendSplitNums_cOff])
    (mkSendH_pqAuthMFOpB S) (mkSend_inRange_all S)
    (fun b w hw => (compQPred_reSampC_eq _ _ _).trans (compQPred_mapQueryComp_false _ _ (mkSendInit_noQ S b)))
    (fun b => eval_mkSendInit_dom S b.q_total) (fun b => eval_mkSendInit_hon S b.q_total)
    (fun _ => trivial) (fun _ {_} h => lits_mkSendInit S h)
    (fun b opk => eval_mkSendSend_dom S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk)
    (fun b opk => eval_mkSendSend_short S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk)
    (fun b opk => eval_mkSendSend_hon S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk)
    (fun b opk => capsOk_mkSendSend S (AuthKindFuels.ofBudget S b) opk)
    (fun b opk => lits_mkSendSend S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk)
    (mkSendOut_capsOk S)
    (fun b opk sS xv sSh hm _ htv =>
      mkSendLegSendHC_hon_neLen S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro opk
        sS xv sSh hm htv)
    (fun {b _ _ _} _ _ {s} hS t opk xv hCtx hN hFs hFq hFxv hxv =>
      let Fu := AuthKindFuels.ofBudget S b
      sendLeg_dom mkMode hCtx hN slotOfSidTy (fun nL => (nL, (sidShp, nL))) tlPrfMk recvShW
        (mkSendLegRecvHC S Fu.K_on Fu.K_ro opk) (eval_mkSendRecv_dom S Fu.K_on Fu.K_ro opk)
        (capsOk_mkSendRecv S Fu opk) (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) opk).2.2.2.1
        (lits_mkSendRecv S Fu.K_on Fu.K_ro opk) (syncMkSendShadowRespC Fu.K_cap .v0 (.snd .v2)) rfl
        xv s ((authCodec S).qenc t) hFxv hFs hFq hxv hS (by
          clear * -
          omega))
    (fun {_ _ _ _} _ _ {_} hS => mkSend_recvShort S hS)
    (fun hs hsum => mkSend_recvHon S hs hsum)

end SendArms

/-! ## §6. Slot Family & Arms 6/8 (`m5CkRecvShape`, `m5MkRecvShape`) -/

section SlotArms

private theorem compOkAt_slotHalted_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {S : Setup}
    {c : Comp pqAtomicOps I [m5SlotShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5SlotShadowStHTy)}
    {s : m5SlotShadowStHTy.denote} {qv : (authCodec S).Q.denote}
    {P : (Ty.prod (authCodec S).R m5SlotShadowStHTy).denote → Prop} {cap : ℕ}
    (hWb : exprWork W.f
      (slotHaltedAtomE (.fst .v0)) (.cons s (.cons qv .nil)) = 0)
    (hWr : exprWork W.f
      (.pair aNoneAtomicE .v0) (.cons s (.cons qv .nil)) = 0)
    (hTrue : P (.inl (), s))
    (hFalse : CompOkAt I w A Q W c (.cons s (.cons qv .nil)) P cap) :
    CompOkAt I w A Q W (.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) c)
      (.cons s (.cons qv .nil)) P cap := by
  refine ⟨⟨trivial, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only [compFitsW]
    split_ifs
    · exact ⟨trivial, trivial⟩
    · exact hFalse.1
  · intro y hy
    dsimp only [wireEval] at hy
    split_ifs at hy
    · exact (mem_gsupp_pure hy).symm ▸ hTrue
    · exact hFalse.2.1 y hy
  · dsimp only [compQFit]
    split_ifs
    exact hFalse.2.2.1
  · dsimp only [dynX]
    rw [hWb, Nat.zero_add]
    split_ifs
    · rw [hWr]
      exact Nat.zero_le _
    · exact hFalse.2.2.2

private theorem compOkAt_slotSyncMeta {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {w M N0 kCap cap : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {argTy : Ty pqAtomicSig}
    (tv : (embedTy m5SlotResLegTy).denote) (xv : argTy.denote) (sSlot : m5SlotShadowStTy.denote)
    (qv : (authCodec S).Q.denote)
    (hF : EnvFitsW w sEnc (.cons tv (.cons xv (.cons sSlot (.cons qv .nil)))))
    (hRo1 : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (nNext, (bMaxM, (b32, (b32, b32)))))
      tv.1.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hRo2 : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (nNext, ((bMaxM, bMaxM), (b32, b32))))
      tv.1.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hAvl : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (roBothAvlShpW n0N)) sSlot.1.2)
    (hBody : ∀ z : SyncInTy.denote, ValFitsW w sEnc SyncInTy z →
      AbsVal.Sat pqBaseAbs w SyncInTy (RShp.toAbsVal M 0 N0 SyncInTy
        ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N))) z →
      CompOkAt I w A Q W (syncBodyC (I := I) kCap) (.cons z .nil)
        (fun rb => AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (roBothAvlShpW nNext)) rb) cap) :
    CompOkAt I w A Q W (slotSyncMetaC kCap .v0 (.snd (.fst .v2)))
      (.cons tv (.cons xv (.cons sSlot (.cons qv .nil))))
      (fun p => p.1 = tv.1.1 ∧ p.2.1.1 = tv.1.2 ∧ p.2.2 = tv.2 ∧
        AbsVal.Sat pqBaseAbs w roBothAvlTy
          (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW nNext)) p.2.1.2) cap := by
  unfold slotSyncMetaC
  refine compOkAt_mono (cap := 0 + (cap + 0)) ?_ (fun _ h => h) (by
    rw [Nat.zero_add, Nat.add_zero])
  refine compOkAt_bind (w1 := 0) (w2 := cap + 0) hF
    (compOkAt_ret (cap := 0) ⟨trivial, trivial⟩ (P := fun p => p = (tv, sSlot.1.2)) rfl le_rfl)
    fun _ hfp hp => by
      subst hp
      let ρS : Env (.prod (embedTy m5SlotResLegTy) roBothAvlTy :: _) :=
        .cons (tv, sSlot.1.2) (.cons tv (.cons xv (.cons sSlot (.cons qv .nil))))
      refine compOkAt_bind (w1 := cap) (w2 := 0) ⟨hfp, hF⟩
        (compOkAt_syncResp (I := I) (stTy := authM5AtomicTy) ρS ⟨hfp, hF⟩
          (.snd (.fst .v0)) (.fst (.fst .v0)) (.snd .v0)
          trivial trivial rfl rfl trivial rfl hRo1 hRo2 hAvl hBody)
        fun _ _ ⟨h1, h2, hrb⟩ =>
          compOkAt_ret (cap := 0) ⟨trivial, ⟨trivial, trivial⟩⟩ ⟨h1, h2, rfl, hrb⟩ (by rfl)

private theorem slotSyncMeta_dom {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {w N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w 0 N0 Fu) (hN : 4096 ≤ N0) {argTy : Ty pqAtomicSig}
    (tv : (embedTy m5SlotResLegTy).denote) (xv : argTy.denote) (sSlot : m5SlotShadowStTy.denote)
    (qv : (authCodec S).Q.denote)
    (hF : EnvFitsW w sEnc (.cons tv (.cons xv (.cons sSlot (.cons qv .nil)))))
    (hMst : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal 0 0 N0 _ (prfM5StShpW nNext)) tv.1.2)
    (hAvl : AbsVal.Sat pqBaseAbs w roBothAvlTy
      (RShp.toAbsVal 0 0 N0 roBothAvlTy (roBothAvlShpW n0N)) sSlot.1.2) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (slotSyncMetaC Fu.K_cap .v0 (.snd (.fst .v2)))
      (.cons tv (.cons xv (.cons sSlot (.cons qv .nil))))
      (fun p => p.1 = tv.1.1 ∧ p.2.1.1 = tv.1.2 ∧ p.2.2 = tv.2 ∧
        AbsVal.Sat pqBaseAbs w roBothAvlTy
          (RShp.toAbsVal 0 0 N0 roBothAvlTy (roBothAvlShpW nNext)) p.2.1.2)
      (1000000 + 25000000 * (2 * bits Fu.K_cap + 2)) :=
  let ⟨hRo, hRt⟩ := sat_prfM5StW_ro hMst
  compOkAt_slotSyncMeta tv xv sSlot qv hF hRo hRt hAvl (syncBody_dom m (S := S) hCtx hN)

private theorem gsupp_slotSyncMeta_hon {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {w M N0 : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w M N0 Fu) (hN : 4096 ≤ N0) {argTy : Ty pqAtomicSig}
    (tv : (embedTy m5SlotResLegTy).denote) (xv : argTy.denote) (sSlot : m5SlotShadowStTy.denote)
    (qv : (authCodec S).Q.denote)
    (hF : EnvFitsW w sEnc (.cons tv (.cons xv (.cons sSlot (.cons qv .nil)))))
    (hMst : AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal M 0 N0 _ (prfM5StShpH nNext)) tv.1.2)
    (hAvl : AbsVal.Sat pqBaseAbs w roBothAvlTy
      (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW n0N)) sSlot.1.2)
    {p : (Ty.prod authRespAtomicTy m5SlotShadowStTy).denote}
    (hp : p ∈ gsupp m.AI.toIface m.honAns
      (wireEval (slotSyncMetaC Fu.K_cap .v0 (.snd (.fst .v2)))
        (.cons tv (.cons xv (.cons sSlot (.cons qv .nil)))))) :
    p.1 = tv.1.1 ∧ p.2.1.1 = tv.1.2 ∧ p.2.2 = tv.2 ∧
    AbsVal.Sat pqBaseAbs w roBothAvlTy
      (RShp.toAbsVal M 0 N0 roBothAvlTy (roBothAvlShpW nNext)) p.2.1.2 :=
  let ⟨hRo, hRt⟩ := sat_prfM5StH_ro hMst
  (compOkAt_slotSyncMeta tv xv sSlot qv hF hRo hRt hAvl (syncBody_hon m (S := S) hCtx hN)).2.1 p hp

private theorem compQFit_slotSyncMetaC_noQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {Γ : List (Ty pqAtomicSig)}
    (cap : ℕ) (resE : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ) :
    compQFit A Q (slotSyncMetaC (I := I) cap resE roBothE) ρ :=
  ⟨trivial, fun _ _ => ⟨⟨trivial, fun _ _ => ⟨compQFit_syncRoBoth cap (syncBody_noQ cap) _ _ _ _,
    fun _ _ => trivial⟩⟩, fun _ _ => trivial⟩⟩

private theorem slotTargetKeyH_le_W :
    RShp.le _ (slotMetaShpH n0N).2.2.1 (slotMetaShpW n0N).2.2.1 = true := by krfl

private theorem slotFamily_props :
    RShp.le m5SlotShadowStTy (slotShadowStW n0N) (slotShadowStW nNext) = true ∧
    RShp.le m5SlotShadowStTy (slotShadowStH n0N) (slotShadowStH nNext) = true ∧
    RShp.leShift 1560 m5SlotShadowStHTy (slotStHW nNext) (slotStHW n0N) = true ∧
    RShp.noM m5SlotShadowStHTy (slotStHW n0N) = true ∧
    RShp.capsOk m5SlotShadowStHTy (slotStHW n0N) = true ∧
    RShp.leShift 1560 m5SlotShadowStHTy (slotStHH nNext) (slotStHH n0N) = true ∧
    RShp.capsOk m5SlotShadowStHTy (slotStHH n0N) = true ∧
    rshpNatLeB m5SlotShadowStHTy (slotStHW n0N) (slotStHH n0N) = true :=
  ⟨by krfl, by krfl, by krfl, by krfl, by krfl, by krfl, by krfl, by krfl⟩

private theorem slotRo_ok {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} :
    RoArmOk m S m5SlotShadowStTy slotShadowStW slotShadowStH (PB 192) bMaxM
      (fun Fu => shadowArmC (sh := shA) (slotRoArmC m.AI Fu.K_cap)) where
  dom {w N0 Fu} hCtx hN inp s qv hFinp hFs hFq hInp hS hSqv := by
    let hR := resp_sat_helpers (S := S) hCtx hN
    have hArm : CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (slotRoArmC m.AI Fu.K_cap)
        (.cons inp (.cons s.1 (.cons qv .nil)))
        (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ respOffOutW) u.1 ∧
          AbsVal.Sat pqBaseAbs w m5SlotShadowStTy (RShp.toAbsVal 0 0 N0 _ (slotShadowStW nNext)) u.2)
        (600000 + 15000000 * (2 * bits Fu.K_cap + 2)) := by
      unfold slotRoArmC
      refine compOkAt_mono (compOkAt_bind (w2 := 0) ⟨hFinp, hFs.1, hFq, trivial⟩
        (compOkAt_roM5ShadowArmC_gen m hCtx hN (m.siteD_opX _) false false respOffOutW hR.1 hR.2.2.1
          (.cons inp (.cons s.1 (.cons qv .nil))) ⟨hFinp, hFs.1, hFq, trivial⟩ (.fst .v1) .v0
          trivial trivial (by rw [m.siteD_opX]; rfl) (by rw [m.siteD_opX]; rfl)
          hS.1.1.1 hS.1.1.2 hInp fun z hfz hsz =>
            roStepBody_dom m (S := S) hCtx hN _ z hfz hsz)
        fun p _ hp => compOkAt_ret (cap := 0) ⟨trivial, ⟨trivial, trivial⟩⟩
          ⟨hp.1, hp.2, sat_rshp_le le_slotMetaW_nNext hS.1.2⟩ (by rw [m.siteD_opX]; rfl))
        (fun _ h => h) (Nat.add_zero _).le
    exact compOkAt_mono (compOkAt_shadowArmC _ inp s.1 s.2 (.cons qv .nil) ⟨hFinp, hFs, hFq, trivial⟩ hArm)
      (fun v hv => ⟨hv.1.1, ⟨hv.1.2, hv.2.symm ▸ sat_rshp_le le_idealW_nNext hS.2⟩⟩)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)
  short {Fu} inp s qv :=
    compQFit_shadowArmC_gen (slotRoArmC m.AI Fu.K_cap) inp s.1 s.2 (.cons qv .nil)
      ⟨compQFit_roM5ShadowArmC_noQ m.AI false Fu.K_cap _ _ _, fun _ _ => trivial⟩
  hon {w M N0 Fu} hCtx hN inp s qv hFinp hFs hFq hInp hS hSqv := by
    let hR := resp_sat_helpers (S := S) hCtx hN
    have hArm : CompOkAt m.AI.toIface w m.honAns (fun _ _ => True) (m.honSiteD w) (slotRoArmC m.AI Fu.K_cap)
        (.cons inp (.cons s.1 (.cons qv .nil)))
        (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ (respBaseOutH S)) u.1 ∧
          AbsVal.Sat pqBaseAbs w m5SlotShadowStTy (RShp.toAbsVal M 0 N0 _ (slotShadowStH nNext)) u.2)
        (600000 + 15000000 * (2 * bits Fu.K_cap + 2)) := by
      unfold slotRoArmC
      refine compOkAt_mono (compOkAt_bind (w2 := 0) ⟨hFinp, hFs.1, hFq, trivial⟩
        (compOkAt_roM5ShadowArmC_gen m hCtx hN (m.honSiteD_opX _) false true (respBaseOutH S) hR.2.1 hR.2.2.2.1
          (.cons inp (.cons s.1 (.cons qv .nil))) ⟨hFinp, hFs.1, hFq, trivial⟩ (.fst .v1) .v0
          trivial trivial (by rw [m.honSiteD_opX]; rfl) (by rw [m.honSiteD_opX]; rfl)
          hS.1.1.1 hS.1.1.2 hInp fun z hfz hsz =>
            roStepBody_hon m (S := S) hCtx hN _ z hfz hsz)
        fun p _ hp => compOkAt_ret (cap := 0) ⟨trivial, ⟨trivial, trivial⟩⟩
          ⟨hp.1, hp.2, sat_rshp_le le_slotMetaH_nNext hS.1.2⟩ (by rw [m.honSiteD_opX]; rfl))
        (fun _ h => h) (Nat.add_zero _).le
    exact (compOkAt_mono (compOkAt_shadowArmC _ inp s.1 s.2 (.cons qv .nil) ⟨hFinp, hFs, hFq, trivial⟩ hArm)
      (fun v hv => ⟨hv.1.1, ⟨hv.1.2, hv.2.symm ▸ sat_rshp_le le_idealH_nNext hS.2⟩⟩) le_rfl).2.1

private theorem slotConsNonB2_sat {w M N0 : ℕ} {isH : Bool}
    {mt : m5SlotMetaAtomTy.denote} {rk : (PB 32).denote}
    (hMt : AbsVal.Sat pqBaseAbs w m5SlotMetaAtomTy
      (RShp.toAbsVal M 0 N0 _ (if isH then slotMetaShpH n0N else slotMetaShpW n0N)) mt)
    (hRk : AbsVal.Sat pqBaseAbs w (PB 32) (RShp.toAbsVal M 0 N0 _ bMaxM) rk) :
    AbsVal.Sat pqBaseAbs w m5SlotMetaAtomTy
      (RShp.toAbsVal M 0 N0 _ (if isH then slotMetaShpH nNext else slotMetaShpW nNext))
      (mt.1, mt.2.1, mt.2.2.1, rk :: mt.2.2.2.1, mt.2.2.2.2) := by
  have hNext : AbsVal.Sat pqBaseAbs w m5SlotMetaAtomTy
      (RShp.toAbsVal M 0 N0 _ (if isH then slotMetaShpH nNext else slotMetaShpW nNext)) mt := by
    cases isH
    · exact sat_rshp_le le_slotMetaW_nNext hMt
    · exact sat_rshp_le le_slotMetaH_nNext hMt
  cases isH
  all_goals
    refine ⟨hNext.1, hNext.2.1, hNext.2.2.1, ⟨?_, fun x hx => ?_⟩, hNext.2.2.2.2⟩
    · have hL : mt.2.2.2.1.length ≤ 0 + 1 * N0 := hMt.2.2.2.1.1
      change (rk :: mt.2.2.2.1).length ≤ 1560 + 1 * N0
      rw [List.length_cons]
      clear * - hL; omega
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hRk
      · exact hMt.2.2.2.1.2 x hx'

private theorem slotRoRoot_ok {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} :
    RoArmOk m S m5SlotShadowStTy slotShadowStW slotShadowStH (.prod (PB 32) (PB 32)) (bMaxM, bMaxM)
      (fun Fu => shadowArmC (sh := shA) (slotRoRootArmC m.AI Fu.K_cap)) where
  dom {w N0 Fu} hCtx hN inp s qv hFinp hFs hFq hInp hS hSqv := by
    let hR := resp_sat_helpers (S := S) hCtx hN
    have ⟨hFcond, hWcond⟩ := isTargetB2_expr_ok hCtx hN
      (slotTargetKeyAtomE .v1) (.fst .v0) (.cons inp (.cons s.1 (.cons qv .nil)))
      rfl rfl hFs.1.2.2.2.1 hFinp.1 hS.1.2.2.2.1 hInp.1
    have hArm : CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) (slotRoRootArmC m.AI Fu.K_cap)
        (.cons inp (.cons s.1 (.cons qv .nil)))
        (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ respOffOutW) u.1 ∧
          AbsVal.Sat pqBaseAbs w m5SlotShadowStTy (RShp.toAbsVal 0 0 N0 _ (slotShadowStW nNext)) u.2)
        (600000 + 15000000 * (2 * bits Fu.K_cap + 2)) := by
      unfold slotRoRootArmC
      refine compOkAt_mono (compOkAt_ite_gen (wC := 50000) hFcond
        (by rw [m.siteD_opX]; exact hWcond)
        (compOkAt_ret (cap := 550000 + 15000000 * (2 * bits Fu.K_cap + 2))
          ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
          ⟨hR.1, ⟨(sat_rshp_le slotFamily_props.1 hS.1).1,
            ⟨trivial, (sat_rshp_le le_slotMetaW_nNext hS.1.2).2⟩⟩⟩
          (by rw [m.siteD_opX]; exact Nat.zero_le _))
        (compOkAt_mono (compOkAt_bind (w2 := 0) ⟨hFinp, hFs.1, hFq, trivial⟩
          (compOkAt_roRootM5ShadowArmC_gen m hCtx hN (m.siteD_opX _) false false respOffOutW hR.1 hR.2.2.2.2.1
            (.cons inp (.cons s.1 (.cons qv .nil))) ⟨hFinp, hFs.1, hFq, trivial⟩ (.fst .v1) .v0
            trivial trivial (by rw [m.siteD_opX]; rfl) (by rw [m.siteD_opX]; rfl)
            hS.1.1.1 hS.1.1.2 hInp fun z hfz hsz =>
              roRootStepBody_dom m (S := S) hCtx hN _ z hfz hsz)
          fun p _ hp => compOkAt_ret (cap := 0)
            ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, trivial, by
              have hG := hCtx.hGlob
              have hL : s.1.2.2.2.2.1.length ≤ 0 + 1 * N0 := hS.1.2.2.2.2.1.1
              unfold Fits at hG ⊢; change s.1.2.2.2.2.1.length + 1 < 2 ^ w; clear * - hG hL; omega⟩, trivial⟩⟩⟩⟩⟩⟩
            ⟨hp.1, hp.2, slotConsNonB2_sat (isH := false) hS.1.2 hInp.1⟩
            (by rw [m.siteD_opX]; rfl))
          (fun _ h => h) (Nat.add_zero _).le))
        (fun _ h => h) (by clear * -; omega)
    exact compOkAt_mono (compOkAt_shadowArmC _ inp s.1 s.2 (.cons qv .nil) ⟨hFinp, hFs, hFq, trivial⟩ hArm)
      (fun v hv => ⟨hv.1.1, ⟨hv.1.2, hv.2.symm ▸ sat_rshp_le le_idealW_nNext hS.2⟩⟩)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)
  short {Fu} inp s qv := by
    refine compQFit_shadowArmC_gen (slotRoRootArmC m.AI Fu.K_cap) inp s.1 s.2 (.cons qv .nil) ?_
    unfold slotRoRootArmC; dsimp only [compQFit]
    by_cases h : (isTargetB2RootKeyAtomE (slotTargetKeyAtomE .v1) (.fst .v0)).eval (.cons inp (.cons s.1 (.cons qv .nil))) = true
    · rw [ite_eq_left h]; trivial
    · rw [ite_eq_right h]
      exact ⟨compQFit_roRootM5ShadowArmC_noQ m.AI false Fu.K_cap _ _ _, fun _ _ => trivial⟩
  hon {w M N0 Fu} hCtx hN inp s qv hFinp hFs hFq hInp hS hSqv := by
    let hR := resp_sat_helpers (S := S) hCtx hN
    have ⟨hFcond, hWcond⟩ := isTargetB2_expr_ok hCtx hN
      (slotTargetKeyAtomE .v1) (.fst .v0) (.cons inp (.cons s.1 (.cons qv .nil)))
      rfl rfl hFs.1.2.2.2.1 hFinp.1 (sat_rshp_le slotTargetKeyH_le_W hS.1.2.2.2.1) hInp.1
    have hArm : CompOkAt m.AI.toIface w m.honAns (fun _ _ => True) (m.honSiteD w) (slotRoRootArmC m.AI Fu.K_cap)
        (.cons inp (.cons s.1 (.cons qv .nil)))
        (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M 0 N0 _ (respBaseOutH S)) u.1 ∧
          AbsVal.Sat pqBaseAbs w m5SlotShadowStTy (RShp.toAbsVal M 0 N0 _ (slotShadowStH nNext)) u.2)
        (600000 + 15000000 * (2 * bits Fu.K_cap + 2)) := by
      unfold slotRoRootArmC
      refine compOkAt_mono (compOkAt_ite_gen (wC := 50000) hFcond
        (by rw [m.honSiteD_opX]; exact hWcond)
        (compOkAt_ret (cap := 550000 + 15000000 * (2 * bits Fu.K_cap + 2))
          ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
          ⟨hR.2.1, ⟨(sat_rshp_le slotFamily_props.2.1 hS.1).1,
            ⟨trivial, (sat_rshp_le le_slotMetaH_nNext hS.1.2).2⟩⟩⟩
          (by rw [m.honSiteD_opX]; exact Nat.zero_le _))
        (compOkAt_mono (compOkAt_bind (w2 := 0) ⟨hFinp, hFs.1, hFq, trivial⟩
          (compOkAt_roRootM5ShadowArmC_gen m hCtx hN (m.honSiteD_opX _) false true (respBaseOutH S) hR.2.1 hR.2.2.2.2.2
            (.cons inp (.cons s.1 (.cons qv .nil))) ⟨hFinp, hFs.1, hFq, trivial⟩ (.fst .v1) .v0
            trivial trivial (by rw [m.honSiteD_opX]; rfl) (by rw [m.honSiteD_opX]; rfl)
            hS.1.1.1 hS.1.1.2 hInp fun z hfz hsz =>
              roRootStepBody_hon m (S := S) hCtx hN _ z hfz hsz)
          fun p _ hp => compOkAt_ret (cap := 0)
            ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, trivial, by
              have hG := hCtx.hGlob
              have hL : s.1.2.2.2.2.1.length ≤ 0 + 1 * N0 := hS.1.2.2.2.2.1.1
              unfold Fits at hG ⊢; change s.1.2.2.2.2.1.length + 1 < 2 ^ w; clear * - hG hL; omega⟩, trivial⟩⟩⟩⟩⟩⟩
            ⟨hp.1, hp.2, slotConsNonB2_sat (isH := true) hS.1.2 hInp.1⟩
            (by rw [m.honSiteD_opX]; rfl))
          (fun _ h => h) (Nat.add_zero _).le))
        (fun _ h => h) (by clear * -; omega)
    exact (compOkAt_mono (compOkAt_shadowArmC _ inp s.1 s.2 (.cons qv .nil) ⟨hFinp, hFs, hFq, trivial⟩ hArm)
      (fun v hv => ⟨hv.1.1, ⟨hv.1.2, hv.2.symm ▸ sat_rshp_le le_idealH_nNext hS.2⟩⟩) le_rfl).2.1

private abbrev slotSendArmC {F : M5PrfFlavor} (m : PrfMode F) (S : Setup) (Fu : AuthKindFuels)
    (opk : Bool) :
    Comp pqAtomicOps m.AI.toIface [authSendQAtomicTy, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  shadowBindC
    (m.liftPrim1 (m5SlotSendClosedHC S Fu.K_on Fu.K_ro opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (slotSyncMetaC Fu.K_cap .v0 (.snd (.fst .v2)))

private noncomputable abbrev slotFamily {F : M5PrfFlavor} (m : PrfMode F) (S : Setup) :
    PrfFamily F m S where
  σR := m5SlotShadowStTy
  stW := slotShadowStW
  stH := slotShadowStH
  checkAuth := false
  hWNext := slotFamily_props.1
  hHNext := slotFamily_props.2.1
  hWLe := slotFamily_props.2.2.1
  hWNoM := slotFamily_props.2.2.2.1
  hWCaps := slotFamily_props.2.2.2.2.1
  hHLe := slotFamily_props.2.2.2.2.2.1
  hHCaps := slotFamily_props.2.2.2.2.2.2.1
  hNatLe := slotFamily_props.2.2.2.2.2.2.2
  getMstE sE := .fst (.fst sE)
  setMstE sE mE := .pair (.pair mE (.snd (.fst sE))) (.snd sE)
  getMstE_fits := trivial
  getMstE_work := rfl
  setMstE_fits := ⟨⟨trivial, trivial⟩, trivial⟩
  setMstE_work := rfl
  getMst_fit h := h.1.1
  getMst_satW h := h.1.1
  getMst_satH h := h.1.1
  setMst_satW h hm := ⟨⟨hm, sat_rshp_le le_roBoth_nNext h.1.2⟩, sat_rshp_le le_slotMetaW_nNext h.2⟩
  setMst_satH h hm := ⟨⟨hm, sat_rshp_le le_roBoth_nNext h.1.2⟩, sat_rshp_le le_slotMetaH_nNext h.2⟩
  aRo Fu := shadowArmC (sh := shA) (slotRoArmC m.AI Fu.K_cap)
  aRoRoot Fu := shadowArmC (sh := shA) (slotRoRootArmC m.AI Fu.K_cap)
  roOk := slotRo_ok m
  roRtOk := slotRoRoot_ok m

section IrredSlotSendNeLen
attribute [local irreducible] prepareAuthM5SendHC prepareAuthM5RecvHC

private theorem slotSendHC_prim_neLen (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (sMst : authM5AtomicTy.denote) (sMeta : m5SlotMetaAtomTy.denote)
    (xv : authSendQAtomicTy.denote) (sSh : shA.denote)
    (hm : xv.2.2.2.1.length ≠ xv.2.2.2.2.length)
    {tv : (embedTy (.prod m5SlotResLegTy idealShadowTy)).denote}
    (htv : tv ∈ gsupp pqAuthPrimIface HonestPrimAnsR
      (wireEval (rawPrimLift1 (m5SlotSendClosedHC S K_on K_ro opk))
        (.cons (((sMst, sMeta), xv), sSh) .nil))) :
    tv = (((.inl (), sMst), sMeta), sSh) := by
  unfold m5SlotSendClosedHC m5SlotSendHC at htv
  iterate 5 replace htv := gsupp_let_elim htv
  dsimp only [Expr.eval, Env.get] at htv
  refine gsupp_sendLeg_neLen rfl (prepareAuthM5SendHC_early_neLen false S K_on K_ro opk _ _ _ _ ?_).toPrim htv
  exact hm

private theorem slotSendHC_mk_neLen (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    (sMst : authM5AtomicTy.denote) (sMeta : m5SlotMetaAtomTy.denote)
    (xv : authSendQAtomicTy.denote) (sSh : shA.denote)
    (hm : xv.2.2.2.1.length ≠ xv.2.2.2.2.length)
    {tv : (embedTy (.prod m5SlotResLegTy idealShadowTy)).denote}
    (htv : tv ∈ gsupp pqPrfMkIface HonestMkAnsR
      (wireEval (rawMkPrimLift1 (m5SlotSendClosedHC S K_on K_ro opk))
        (.cons (((sMst, sMeta), xv), sSh) .nil))) :
    tv = (((.inl (), sMst), sMeta), sSh) := by
  rw [rawMkPrimLift1, gsupp_embedPrim_eq (fun _ _ _ => Iff.rfl)] at htv
  exact slotSendHC_prim_neLen S K_on K_ro opk sMst sMeta xv sSh hm htv

private theorem slotRecvP_ne32 (S : Setup) (Fu : AuthKindFuels) (opk : Bool)
    (sMst : authM5AtomicTy.denote) (sMeta : m5SlotMetaAtomTy.denote)
    (xv : authRecvQAtomicTy.denote) (sSh : shA.denote)
    (h32 : ¬(xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32)) :
    compQFit pqPrimShortRawAns AuShortPTag
      (rawPrimLift1 (m5SlotRecvPrimClosedHC S Fu.K_on Fu.K_ro opk))
      (.cons (((sMst, sMeta), xv), sSh) .nil) := by
  unfold m5SlotRecvPrimClosedHC m5SlotRecvPrimHC
  iterate 4 refine compQFit_bind_let ?_
  dsimp only [Expr.eval, Env.get]
  refine compQFit_bind_detNone (prepareAuthM5RecvHC_early_ne32 false S Fu.K_on opk _ _ _ _ ?_).toPrim trivial
  exact h32

private theorem slotRecvC_ne32 (S : Setup) (Fu : AuthKindFuels) (opk : Bool)
    (sMst : authM5AtomicTy.denote) (sMeta : m5SlotMetaAtomTy.denote)
    (xv : authRecvQAtomicTy.denote) (sSh : shA.denote)
    (h32 : ¬(xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32)) :
    compQFit pqMkShortRawAns AuMkShortDom
      (rawMkLift1 (m5SlotRecvChalClosedHC S Fu.K_on Fu.K_ro opk))
      (.cons (((sMst, sMeta), xv), sSh) .nil) := by
  unfold m5SlotRecvChalClosedHC m5SlotRecvChalHC
  iterate 4 refine compQFit_bind_let ?_
  dsimp only [Expr.eval, Env.get]
  refine compQFit_bind_detNone (prepareAuthM5RecvHC_early_ne32 false S Fu.K_on opk _ _ _ _ ?_).toMk trivial
  exact h32

end IrredSlotSendNeLen

private theorem slotLeg_dom {F : M5PrfFlavor} (m : PrfMode F) {S : Setup} {w N0 w1 capOut : ℕ}
    {Fu : AuthKindFuels} (hCtx : RegimeCtx w 0 N0 Fu) (hN : 4096 ≤ N0)
    {argTy : Ty pqAtomicSig}
    (pre : Comp pqAtomicOps m.AI.toIface [argTy, m5SlotShadowStTy, shA, (authCodec S).Q]
      (.prod (embedTy m5SlotResLegTy) shA))
    (xv : argTy.denote) (s : m5SlotShadowStHTy.denote) (qv : (authCodec S).Q.denote)
    (hFs : ValFitsW w sEnc m5SlotShadowStHTy s) (hFq : ValFitsW w sEnc (authCodec S).Q qv)
    (hFxv : ValFitsW w sEnc argTy xv)
    (hS : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 N0 _ (slotStHW n0N)) s)
    (hPre : CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w) pre
      (.cons xv (.cons s.1 (.cons s.2 (.cons qv .nil))))
      (fun p => AbsVal.Sat pqBaseAbs w (embedTy m5SlotResLegTy)
          (RShp.toAbsVal 0 0 N0 _ ((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext)) p.1 ∧
        AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW nNext)) p.2) w1)
    (hCap : w1 + (1000000 + 25000000 * (2 * bits Fu.K_cap + 2)) ≤ capOut) :
    CompOkAt m.AI.toIface w m.rawAns m.domQ (m.siteD w)
      (shadowBindC (sh := shA) pre (slotSyncMetaC Fu.K_cap .v0 (.snd (.fst .v2))))
      (.cons xv (.cons s (.cons qv .nil)))
      (fun u => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) u.1 ∧
        AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal 0 0 N0 _ (slotStHW nNext)) u.2)
      capOut := by
  rcases s with ⟨⟨⟨sMst, sAvl⟩, sMeta⟩, sSh⟩
  exact compOkAt_mono (compOkAt_shadowBindC pre (slotSyncMetaC Fu.K_cap .v0 (.snd (.fst .v2)))
    xv ((sMst, sAvl), sMeta) sSh (.cons qv .nil)
    (P1 := fun tv sh' => AbsVal.Sat pqBaseAbs w (embedTy m5SlotResLegTy)
        (RShp.toAbsVal 0 0 N0 _ ((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext)) tv ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW nNext)) sh')
    (P2 := fun r1 s1 sh1 => AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal 0 0 N0 _ prfRespOnOutW) r1 ∧
      AbsVal.Sat pqBaseAbs w m5SlotShadowStTy (RShp.toAbsVal 0 0 N0 _ (slotShadowStW nNext)) s1 ∧
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 N0 _ (prfIdealShpW nNext)) sh1)
    (w1 := w1) (w2 := 1000000 + 25000000 * (2 * bits Fu.K_cap + 2)) ⟨hFxv, hFs, hFq, trivial⟩ hPre
    fun tv _ hftv _ htv => compOkAt_mono
      (slotSyncMeta_dom m (S := S) hCtx hN tv xv ((sMst, sAvl), sMeta) qv
        ⟨hftv, hFxv, hFs.1, hFq, trivial⟩ htv.1.1.2 hS.1.1.2)
      (fun p ⟨h1, h2, h3, hrb⟩ => ⟨h1.symm ▸ htv.1.1.1, ⟨⟨h2.symm ▸ htv.1.1.2, hrb⟩, h3.symm ▸ htv.1.2⟩, htv.2⟩)
      le_rfl)
    (fun _ h => h) hCap

private theorem slotSend_hon {F : M5PrfFlavor} (m : PrfMode F)
    (hNe : ∀ S K_on K_ro opk sMst sMeta xv sSh, xv.2.2.2.1.length ≠ xv.2.2.2.2.length →
      ∀ tv ∈ gsupp m.AI.toIface m.honAns
        (wireEval (m.rawLiftPrim1 (m5SlotSendClosedHC S K_on K_ro opk))
          (.cons (((sMst, sMeta), xv), sSh) .nil)),
        tv = (((.inl (), sMst), sMeta), sSh))
    {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n) (hCtx : RegimeCtx w (n / 18) (prfN0 b c) (AuthKindFuels.ofBudget S b))
    (hN : 4096 ≤ prfN0 b c) (opk : Bool) (t : AuthQuery S) (xv : authSendQAtomicTy.denote)
    (s : m5SlotShadowStHTy.denote)
    (hS : AbsVal.Sat pqBaseAbs w m5SlotShadowStHTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (slotStHH n0N)) s)
    (hFs : ValFitsW w sEnc m5SlotShadowStHTy s)
    (hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t))
    (hxvH : xv.2.2.2.1.length = xv.2.2.2.2.length →
      AbsVal.Sat pqBaseAbs w authSendQAtomicTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ sendShH) xv)
    (hFxv : ValFitsW w sEnc authSendQAtomicTy xv) :
    ∀ v ∈ gsupp m.AI.toIface m.honAns
      (wireEval (slotSendArmC m S (AuthKindFuels.ofBudget S b) opk)
        (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      PrfHonPost w n slotStHH t v := by
  intro v hv
  rcases s with ⟨⟨⟨sMst, sAvl⟩, sMeta⟩, sSh⟩
  let Fu := AuthKindFuels.ofBudget S b
  obtain ⟨tv, htv, hp, hvSh⟩ := gsupp_shadowBindC (σR := m5SlotShadowStTy) _ _
    xv ((sMst, sAvl), sMeta) sSh (.cons ((authCodec S).qenc t) .nil) hv
  let ρPre : Env [authSendQAtomicTy, m5SlotShadowStTy, shA, (authCodec S).Q] :=
    .cons xv (.cons ((sMst, sAvl), sMeta) (.cons sSh (.cons ((authCodec S).qenc t) .nil)))
  have hLeShift : RShp.leShift 1560 m5SlotShadowStHTy (slotStHH nNext) (slotStHH n0N) = true := by krfl
  have hStepN := prfN0_step b c
  have hSyncFin : ∀ {tv1 : (embedTy m5SlotResLegTy).denote} {sh' : shA.denote},
      ValFitsW w sEnc (embedTy m5SlotResLegTy) tv1 →
      AbsVal.Sat pqBaseAbs w authM5AtomicTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (prfM5StShpH nNext)) tv1.1.2 →
      AbsVal.Sat pqBaseAbs w m5SlotMetaAtomTy (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (slotMetaShpH nNext)) tv1.2 →
      AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal (n / 18) 0 (prfN0 b c) _ (prfIdealShpH nNext)) sh' →
      (BitCodec.encode ((authCodec S).rdec t tv1.1.1)).length ≤ n →
      (v.1, v.2.1) ∈ gsupp m.AI.toIface m.honAns
        (wireEval (slotSyncMetaC Fu.K_cap .v0 (.snd (.fst .v2)))
          (.cons tv1 (.cons xv (.cons (t := m5SlotShadowStTy) ((sMst, sAvl), sMeta)
            (.cons ((authCodec S).qenc t) .nil))))) →
      v.2.2 = sh' → PrfHonPost w n slotStHH t v := by
    intro tv1 sh' hFtv1 hMst' hMeta' hSh' hRlen hp' hvSh'
    obtain ⟨hv1, hv211, hv22, hSync⟩ := gsupp_slotSyncMeta_hon m (S := S) hCtx hN tv1 xv ((sMst, sAvl), sMeta)
      ((authCodec S).qenc t) ⟨hFtv1, hFxv, hFs.1, hFq, trivial⟩ hMst' hS.1.1.2 hp'
    exact ⟨hv1.symm ▸ hRlen, ⟨prfN0 b (c + 1), sat_rshp_step_sameM hLeShift hStepN
      ⟨⟨⟨hv211.symm ▸ hMst', hSync⟩, hv22.symm ▸ hMeta'⟩, hvSh'.symm ▸ hSh'⟩⟩⟩
  by_cases hm : xv.2.2.2.1.length = xv.2.2.2.2.length
  · have hMk := m.toMk_rawLiftPrim1 (m5SlotSendClosedHC S Fu.K_on Fu.K_ro opk)
    obtain ⟨_, hLeg⟩ := compOkAt_of_checkHon1 m.AI.toIface (m.honSiteD_opX w) hCtx m.pullHon_sound
      (ε := env1 (a := .prod (.prod (.prod authM5StateTy m5SlotMetaTy) sendQTy) idealShadowTy)
        (((prfM5StShpH n0N, slotMetaShpH n0N), sendShH), prfIdealShpH n0N))
      ((m.eval_toMk _ _ _ _).symm ▸ (hMk.symm ▸ eval_slotSend_hon S Fu.K_on Fu.K_ro opk))
      ((m.caps_toMk _).symm ▸ (hMk.symm ▸ capsOk_slotSend S Fu opk))
      (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) opk).2.1
      (m.mkLits hN hMk (lits_slotSend S Fu.K_on Fu.K_ro opk))
      (.cons (((sMst, sMeta), xv), sSh) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
      ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxvH hm⟩, hS.2⟩, trivial⟩ fun _ h => h
    have htvS := hLeg.2.1 tv (m.liftPrim1_gsupp (m5SlotSendClosedHC S Fu.K_on Fu.K_ro opk) _ ρPre htv)
    exact hSyncFin (valFitsW_of_sat_rshp hCtx (by krfl) htvS).1 htvS.1.1.2 htvS.1.2 htvS.2
      (encode_rdec_le_of_prfRespSendOutH hs.2.1 t htvS.1.1.1) hp hvSh
  · have htvEq := hNe S Fu.K_on Fu.K_ro opk sMst sMeta xv sSh hm tv
      (m.liftPrim1_gsupp (m5SlotSendClosedHC S Fu.K_on Fu.K_ro opk) _ ρPre htv)
    rw [htvEq] at hp hvSh
    exact hSyncFin (tv1 := ((.inl (), sMst), sMeta))
      ⟨⟨trivial, hFs.1.1.1⟩, hFs.1.2⟩ (sat_rshp_le le_m5H_nNext hS.1.1.1)
      (sat_rshp_le le_slotMetaH_nNext hS.1.2) (sat_rshp_le le_idealH_nNext hS.2)
      (aNone_rdec_le hs.2.1 t) hp hvSh

private abbrev slotInitC {F : M5PrfFlavor} (m : PrfMode F)
    (initLeg : QueryBudget → Comp pqAtomicOps m.AI.toIface [F.X] (.prod authM5AtomicTy m5SlotMetaAtomTy))
    (b : QueryBudget) : Comp pqAtomicOps m.AI.toIface [F.X] (.prod .unit m5SlotShadowStHTy) :=
  shadowInitC (.bind (initLeg b)
    (.ret (.pair .unit (.pair (.pair (.fst .v0) emptyRoBothAvlE) (.snd .v0)))))
    (.nil : Expr pqAtomicOps [.prod .unit m5SlotShadowStTy, F.X] shA)

private abbrev slotRecvArmC {F : M5PrfFlavor} (m : PrfMode F) (S : Setup) {J : Iface pqSig F.T}
    (tl : TagLift J m.AI)
    (cLegRecv : AuthKindFuels → Bool →
      Comp pqxdhOps J [.prod (.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy) idealShadowTy]
        (.prod m5SlotResLegTy idealShadowTy))
    (Fu : AuthKindFuels) (opk : Bool) :
    Comp pqAtomicOps m.AI.toIface [authRecvQAtomicTy, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  shadowBindC (liftM5Comp1 tl (cLegRecv Fu opk)
    (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
    (slotSyncMetaC Fu.K_cap .v0 (.snd (.fst .v2)))

private abbrev slotHandleC {F : M5PrfFlavor} (m : PrfMode F) (S : Setup) {J : Iface pqSig F.T}
    (tl : TagLift J m.AI)
    (cLegRecv : AuthKindFuels → Bool →
      Comp pqxdhOps J [.prod (.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy) idealShadowTy]
        (.prod m5SlotResLegTy idealShadowTy))
    (Fu : AuthKindFuels) :
    Comp pqAtomicOps m.AI.toIface [m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  .ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0))
    (prfDispatchC m S (σR := m5SlotShadowStTy) false
      (fun sE => .fst (.fst sE)) (fun sE mE => .pair (.pair mE (.snd (.fst sE))) (.snd sE))
      Fu (slotSendArmC m S Fu) (slotRecvArmC m S tl cLegRecv Fu)
      (shadowArmC (sh := shA) (slotRoArmC m.AI Fu.K_cap))
      (shadowArmC (sh := shA) (slotRoRootArmC m.AI Fu.K_cap)))

private abbrev slotFinishC {F : M5PrfFlavor} (m : PrfMode F) :
    Comp pqAtomicOps m.AI.toIface [m5SlotShadowStHTy, .bool] .bool :=
  shadowFstC (sh := shA) (.ret (I := m.AI.toIface) (slotForgedAtomE .v0))

set_option linter.style.haveILetI false in
private theorem slotStHW_props :
    RShp.leShift 0 m5SlotShadowStHTy (slotStHW n0N) (slotStHW n0N) = true ∧
    RShp.le m5SlotShadowStHTy (slotStHW n0N) (slotStHW nNext) = true ∧
    RShp.capsOk m5SlotShadowStHTy (slotStHW n0N) = true :=
  ⟨by krfl, by krfl, by krfl⟩

private theorem slotResHon_le (S : Setup) :
    RShp.le (embedTy m5SlotResLegTy)
      ((RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), prfM5StShpH nNext), slotMetaShpH nNext)
      ((RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), prfM5StShpH nNext), slotMetaShpH nNext) = true := by
  krfl

private noncomputable def mkSlotShapePack (F : M5PrfFlavor) (m : PrfMode F) (S : Setup)
    {J : Iface pqSig F.T} (tl : TagLift J m.AI) {c0Recv : ℕ} (hc0 : c0Recv ≤ 4450000000)
    (initLeg : QueryBudget → Comp pqAtomicOps m.AI.toIface [F.X] (.prod authM5AtomicTy m5SlotMetaAtomTy))
    (cLegRecv : AuthKindFuels → Bool →
      Comp pqxdhOps J [.prod (.prod (.prod authM5StateTy m5SlotMetaTy) recvQTy) idealShadowTy]
        (.prod m5SlotResLegTy idealShadowTy))
    (sp : QueryBudget → ArmSplitNums)
    (hcOn : ∀ b,
      let Fu := AuthKindFuels.ofBudget S b
      180000 + 825 * Fu.K_ro + 8500 * bits Fu.K_cap ≤ (sp b).cOn)
    (hcOff : ∀ b,
      let Fu := AuthKindFuels.ofBudget S b
      4420 * bits Fu.K_cap + 1750 ≤ (sp b).cOff)
    (hOps : ∀ b, redOpsB pqAuthMFOpB
      ({ σ := m5SlotShadowStHTy, init := m.hAI ▸ slotInitC m initLeg b,
         handle := m.hAI ▸ slotHandleC m S tl cLegRecv (AuthKindFuels.ofBudget S b),
         finish := m.hAI ▸ slotFinishC m } :
        CostedReduction pqAtomicOps F.I (authSpec S) (authCodec S) F.X .unit .bool .bool) = true)
    (hInRange : ∀ b,
      compQPred m.tagInRange (m.initClamp (m.hAI ▸ slotInitC m initLeg b)) = true ∧
      compQPred m.tagInRange (m.hAI ▸ slotHandleC m S tl cLegRecv (AuthKindFuels.ofBudget S b)) = true ∧
      compQPred m.tagInRange (m.hAI ▸ slotFinishC m) = true)
    (hNoQInit : ∀ b w (hw : 0 < w),
      compQPred (fun _ => false)
        (reSampC (F.sampFn w hw) (m.canonC (m.initClamp (m.hAI ▸ slotInitC m initLeg b)))) = true)
    (hEvalInit : ∀ b,
      checkWp1 (prfM5StShpW n0N, slotMetaShpW n0N) 60000 0 0 0
        (evalCompR m.AI.toIface m.hooksDom true [] (.cons m.inShp .nil) (initLeg b)) = true ∧
      checkHon1 (prfM5StShpH n0N, slotMetaShpH n0N)
        (evalCompR m.AI.toIface m.hooksHon true [] (.cons m.inShp .nil) (initLeg b)) = true)
    (hCapsInit : ∀ b, CapsOk (AuthKindFuels.ofBudget S b) (compLoopCaps m.AI.toIface (initLeg b)) [])
    (hLitsInit : ∀ b {N0}, b.q_total ≤ N0 → CompNatLitsOk m.AI.toIface N0 (AuthAtomicSmpOk N0) (initLeg b))
    (hSendNe : ∀ S K_on K_ro opk sMst sMeta xv sSh, xv.2.2.2.1.length ≠ xv.2.2.2.2.length →
      ∀ tv ∈ gsupp m.AI.toIface m.honAns
        (wireEval (m.rawLiftPrim1 (m5SlotSendClosedHC S K_on K_ro opk))
          (.cons (((sMst, sMeta), xv), sSh) .nil)),
        tv = (((.inl (), sMst), sMeta), sSh))
    (hRecvCert : ∀ Fu opk, SlotRecvCert m.AI m.hooksDom m.hooksHon S Fu opk c0Recv
      (mapComp tl (cLegRecv Fu opk)) (m.toMk (mapComp tl (cLegRecv Fu opk))))
    (hRecvNe32 : ∀ Fu opk sMst sMeta xv sSh,
      ¬(xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32) →
      compQFit m.shortAns m.shortQ (mapComp tl (cLegRecv Fu opk)) (.cons (((sMst, sMeta), xv), sSh) .nil)) :
    M5PrfShapePack F S
      (fun b w hw => reSampR (F.sampFn w hw)
        ⟨m5SlotShadowStHTy, m.canonC (m.initClamp (m.hAI ▸ slotInitC m initLeg b)),
          m.canonC (m.hAI ▸ slotHandleC m S tl cLegRecv (AuthKindFuels.ofBudget S b)),
          m.canonC (m.hAI ▸ slotFinishC m)⟩) sp :=
  let fam := slotFamily m S
  mkPrfShapePack F m S (slotInitC m initLeg)
    (fun b => slotHandleC m S tl cLegRecv (AuthKindFuels.ofBudget S b)) (fun _ => slotFinishC m)
    sp slotStHW slotStHH slotStHW_props.1 hOps hInRange hNoQInit
    (fun {b _ _} hs x =>
      prfInit_dom m hs le_rfl (initLeg b)
        (.pair .unit (.pair (.pair (.fst .v0) emptyRoBothAvlE) (.snd .v0)))
        (prfM5StShpW n0N, slotMetaShpW n0N) (slotShadowStW n0N)
        (hEvalInit b).1 (hCapsInit b) (fun h => hLitsInit b h) x
        (fun _ h => ⟨trivial, ⟨⟨trivial, h⟩, trivial⟩⟩)
        (fun _ => by
          dsimp only [exprWork, Expr.v0]
          rw [m.siteD_opX]
          omega)
        (fun _ hp hEmp => ⟨⟨hp.1, hEmp⟩, hp.2⟩))
    (fun {b w n k} hs hk {s} hS t hq => by
      refine compOkAt_slotHalted_ite (by
          rw [m.siteD_opX]
          rfl) (by
          rw [m.siteD_opX]
          rfl)
        ⟨trivial, sat_rshp_step fam.hWLe fam.hWNoM (prfN0_step b k) (sat_rshp_le slotStHW_props.2.1 hS),
          (aNone_rdec_le12 t).trans (by decide), fun _ => (aNone_rdec_le12 t).trans (by decide)⟩ ?_
      exact fam.dispatchDom hs hk (hcOn b) (hcOff b) (slotSendArmC m S _) (slotRecvArmC m S tl cLegRecv _) s t hq hS
        (fun opk xv hCtx hN hFs hFq hFxv hxv => by
          rcases s with ⟨⟨⟨sMst, sAvl⟩, sMeta⟩, sSh⟩
          let Fu := AuthKindFuels.ofBudget S b
          have hLeg := m.certMkDom1 hCtx (Nat.zero_le _) hN (m.toMk_rawLiftPrim1 _)
            (eval_slotSend_dom S Fu.K_on Fu.K_ro opk) (capsOk_slotSend S Fu opk)
            (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) opk).2.1 (lits_slotSend S Fu.K_on Fu.K_ro opk)
            (.cons (((sMst, sMeta), xv), sSh) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
            ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv⟩, hS.2⟩, trivial⟩
            (P := fun p => AbsVal.Sat pqBaseAbs w (embedTy m5SlotResLegTy)
                (RShp.toAbsVal 0 0 (prfN0 b k) _ ((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext)) p.1 ∧
              AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 (prfN0 b k) _ (prfIdealShpW nNext)) p.2)
            (fun _ h => h) (cap := 3910000000 + 140000000 * Fu.K_on + 230000 * Fu.K_ro) (by
              simp only [Nat.zero_mul, Nat.add_zero]
              exact le_rfl)
          exact slotLeg_dom m hCtx hN _ xv (((sMst, sAvl), sMeta), sSh) _ hFs hFq hFxv hS
            (m.liftPrim1_ok (m5SlotSendClosedHC S Fu.K_on Fu.K_ro opk) _ _
              ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ (by
                rw [m.siteD_opX]
                rfl) hLeg) (by
              dsimp only [Fu]
              clear * -
              omega))
        (fun opk xv hCtx hN hFs hFq hFxv hxv => by
          rcases s with ⟨⟨⟨sMst, sAvl⟩, sMeta⟩, sSh⟩
          let Fu := AuthKindFuels.ofBudget S b
          have hC := hRecvCert Fu opk
          have hLeg := m.certDom1 hCtx (Nat.zero_le _) hC.dom hC.caps
            (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) opk).2.2.2.2.1
            (compNatLitsOk_of_leBI _ rfl hN _ hC.lits)
            (.cons (((sMst, sMeta), xv), sSh) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
            ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv⟩, hS.2⟩, trivial⟩
            (P := fun p => AbsVal.Sat pqBaseAbs w (embedTy m5SlotResLegTy)
                (RShp.toAbsVal 0 0 (prfN0 b k) _ ((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext)) p.1 ∧
              AbsVal.Sat pqBaseAbs w shA (RShp.toAbsVal 0 0 (prfN0 b k) _ (prfIdealShpW nNext)) p.2)
            (fun _ h => h) (cap := c0Recv + 900000000 * Fu.K_on + 200000 * Fu.K_ro) (by
              simp only [Nat.zero_mul, Nat.add_zero]
              exact le_rfl)
          exact slotLeg_dom m hCtx hN _ xv (((sMst, sAvl), sMeta), sSh) _ hFs hFq hFxv hS
            (compOkAt_liftM5Comp1_raw tl (cLegRecv Fu opk) _ _
              ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hLeg) (by
              dsimp only [Fu]
              clear * - hc0
              omega)))
    (fun {b w n k} hs hk {s} hS t hq => by
      dsimp only [slotHandleC, compQFit]
      split_ifs
      exact fam.dispatchShort hs hk (slotSendArmC m S _) (slotRecvArmC m S tl cLegRecv _) s t hq hS
          (fun opk xv hCtx hN hFs hFxv hxv => by
            rcases s with ⟨⟨⟨sMst, sAvl⟩, sMeta⟩, sSh⟩
            let Fu := AuthKindFuels.ofBudget S b
            have hQ := m.certMkShort hCtx (Nat.zero_le _) hN (m.toMk_rawLiftPrim1 _)
              (eval_slotSend_short S Fu.K_on Fu.K_ro opk) (capsOk_slotSend S Fu opk)
              (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) opk).2.1 (lits_slotSend S Fu.K_on Fu.K_ro opk)
              (.cons (((sMst, sMeta), xv), sSh) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
              ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv⟩, hS.2⟩, trivial⟩
            exact compQFit_shadowBindC_gen _ (slotSyncMetaC Fu.K_cap .v0 (.snd (.fst .v2)))
              xv ((sMst, sAvl), sMeta) sSh (.cons ((authCodec S).qenc t) .nil)
              (m.liftPrim1_qfit (m5SlotSendClosedHC S Fu.K_on Fu.K_ro opk) _ _ hQ)
              fun _ => compQFit_slotSyncMetaC_noQ _ _ _ _)
          (fun opk xv hCtx hN hFs hFxv hxv => by
            rcases s with ⟨⟨⟨sMst, sAvl⟩, sMeta⟩, sSh⟩
            let Fu := AuthKindFuels.ofBudget S b
            have hC := hRecvCert Fu opk
            have hQ := prf_recvLeg_short m hCtx hN (stPT := .prod authM5StateTy m5SlotMetaTy)
              (resPT := m5SlotResLegTy) (prfM5StShpW n0N, slotMetaShpW n0N) (mapComp tl (cLegRecv Fu opk))
              hC.short32 (m.caps_toMk _ ▸ hC.caps)
              (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) opk).2.2.2.2.1
              ((m.lits_toMk _).symm.trans hC.lits) (sMst, sMeta) xv sSh
              ⟨hFs.1.1.1, hFs.1.2⟩ hFxv hFs.2 ⟨hS.1.1.1, hS.1.2⟩ hxv hS.2
              (hRecvNe32 Fu opk sMst sMeta xv sSh)
            exact compQFit_shadowBindC_gen _ (slotSyncMetaC Fu.K_cap .v0 (.snd (.fst .v2)))
              xv ((sMst, sAvl), sMeta) sSh (.cons ((authCodec S).qenc t) .nil)
              (compQFit_liftM5Comp1_gen tl (cLegRecv Fu opk) _ _ hQ)
              fun _ => compQFit_slotSyncMetaC_noQ _ _ _ _))
    (fun {b w n c} hs hc {s} hS bv => by
      have hFs := valFitsW_of_sat_rshp (prf_ctx hs (M := 0) (k := c) (Nat.zero_le _) (by omega)) slotStHW_props.2.2 hS
      exact ⟨compOkAt_mono
          (compOkAt_shadowFstC (.ret (I := m.AI.toIface) (slotForgedAtomE .v0)) s.1 s.2
            (.cons (t := .bool) bv .nil) ⟨hFs, trivial, trivial⟩
            (compOkAt_ret (t := .bool) (P := fun _ => True) (cap := 0) trivial trivial (by
              dsimp only [exprWork]
              rw [m.siteD_opX]
              rfl))) (fun _ _ => trivial) (Nat.zero_le _),
        compQFit_shadowFstC (.ret (I := m.AI.toIface) (slotForgedAtomE .v0)) s.1 s.2
          (.cons (t := .bool) bv .nil) trivial⟩)
    (fun {b _ _} hs x =>
      prfInit_hon m hs (initLeg b)
        (.pair .unit (.pair (.pair (.fst .v0) emptyRoBothAvlE) (.snd .v0)))
        (prfM5StShpH n0N, slotMetaShpH n0N) (slotShadowStH n0N)
        (hEvalInit b).2 (hCapsInit b) (fun h => hLitsInit b h) x
        (fun _ h => ⟨trivial, ⟨⟨trivial, h⟩, trivial⟩⟩)
        (fun _ => by
          dsimp only [exprWork, Expr.v0]
          rw [m.honSiteD_opX]
          omega)
        (fun _ hp hEmp => ⟨⟨hp.1, hEmp⟩, hp.2⟩))
    (fun {b w n c} hs hsum {s} hR hH t ht v hv => by
      dsimp only [slotHandleC, wireEval] at hv
      split_ifs at hv
      · have hvEq := mem_gsupp_pure hv
        rw [hvEq]
        exact ⟨aNone_rdec_le hs.2.1 t, hH⟩
      · exact fam.dispatchHon hs hsum (slotSendArmC m S _) (slotRecvArmC m S tl cLegRecv _) s t ht hR hH
          (fun opk xv hCtx hN hS hFs hFq hxvH hFxv =>
            slotSend_hon m hSendNe hs hCtx hN opk t xv s hS hFs hFq hxvH hFxv)
          (fun opk msg xv hCtx hN hS hFs hFq hP v hv' => by
            rcases s with ⟨⟨⟨sMst, sAvl⟩, sMeta⟩, sSh⟩
            let Fu := AuthKindFuels.ofBudget S b
            have hC := hRecvCert Fu opk
            dsimp only [slotRecvArmC] at hv'
            obtain ⟨tv, htv, hp, hvSh⟩ := gsupp_shadowBindC (σR := m5SlotShadowStTy) _ _ xv ((sMst, sAvl), sMeta) sSh
              (.cons ((authCodec S).qenc t) .nil) hv'
            obtain ⟨hRlen, hFtv1, hResS, hSh'⟩ := prf_recv_hon_core m hs hsum (Fu := Fu) rfl
              (stPT := .prod authM5StateTy m5SlotMetaTy) (resPT := m5SlotResLegTy)
              (prfM5StShpH n0N, slotMetaShpH n0N)
              ((RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), prfM5StShpH nNext), slotMetaShpH nNext)
              ((respRecvOutH S, prfM5StShpH nNext), slotMetaShpH nNext)
              ((respRecvShortKemOutH S, prfM5StShpH nNext), slotMetaShpH nNext)
              (fun p => p.1.1) (fun h => h.1.1) (fun h => h.1.1) (mapComp tl (cLegRecv Fu opk))
              hC.honSt hC.hon hC.shortKem hC.caps
              (tagsSmall_prf ((by decide : 4 ≤ 4096).trans hN) opk).2.2.2.2.1 hC.lits
              t ht msg xv (sMst, sMeta) sSh ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hP.2.2.2.2.2⟩, hFs.2⟩, trivial⟩
              ⟨hS.1.1.1, hS.1.2⟩ hS.2 hP (slotResHon_le S) (gsupp_liftM5Comp1 tl (cLegRecv Fu opk) _ _ htv)
            obtain ⟨hv1, hv211, hv22, hSync⟩ := gsupp_slotSyncMeta_hon m (S := S) hCtx hN tv.1 xv
              ((sMst, sAvl), sMeta) ((authCodec S).qenc t) ⟨hFtv1, hP.2.2.2.2.2, hFs.1, hFq, trivial⟩
              hResS.1.2 hS.1.1.2 hp
            exact ⟨hv1.symm ▸ hRlen, ⟨prfN0 b (c + 1), sat_rshp_step_sameM fam.hHLe (prfN0_step b c)
              ⟨⟨⟨hv211.symm ▸ hResS.1.2, hSync⟩, hv22.symm ▸ hResS.2⟩, hvSh.symm ▸ hSh'⟩⟩⟩) v hv)

private theorem ckRecvInit_noQ (S : Setup) (b : QueryBudget) :
    compQPred (fun _ => false) (ckMode.initClamp (slotInitC ckMode (fun b => rawPrimLift1 (prfCkRecvInitLegC S b)) b)) = true :=
  (compQPred_eq_fast pqAuthPrimIface (fun _ => rfl) _).trans (by krfl)

private theorem mkRecvInit_noQ (S : Setup) (b : QueryBudget) :
    compQPred (fun _ => false) (slotInitC mkMode (fun b => rawMkLift1 (prfMkRecvInitLegC S b)) b) = true :=
  (compQPred_eq_fast pqPrfMkIface (fun _ => rfl) _).trans (by krfl)

/-- Dynamic shape, `exactX`, and honest-run bundle for Audit-M5 Arm 6 (`ckRecv`). -/
noncomputable def m5CkRecvShape (S : Setup) :
    M5PrfShapePack ckFlavor S (canonM5CkRecvR S) (m5CkRecvSplitNums S) :=
  mkSlotShapePack ckFlavor ckMode S tlAuthPrim le_rfl
    (fun b => rawPrimLift1 (prfCkRecvInitLegC S b))
    (fun Fu opk => m5SlotRecvPrimClosedHC S Fu.K_on Fu.K_ro opk) (m5CkRecvSplitNums S)
    (fun b => by
      rw [m5CkRecvSplitNums_cOn]
      omega)
    (fun b => by rw [m5CkRecvSplitNums_cOff])
    (ckRecvH_pqAuthMFOpB S) (fun b => ck_inRange_all_of (ckRecvH_inRange S b))
    (fun b w hw => (compQPred_reSampC_eq _ _ _).trans (compQPred_mapQueryComp_false _ _ (ckRecvInit_noQ S b)))
    (eval_ckRecvInit_ok S) (fun _ => trivial) (fun b {_} h => lits_ckRecvInit S b h) slotSendHC_prim_neLen
    (slotRecvP_cert S) (slotRecvP_ne32 S)

/-- Dynamic shape, `exactX`, and honest-run bundle for Audit-M5 Arm 8 (`mkRecv`). -/
noncomputable def m5MkRecvShape (S : Setup) :
    M5PrfShapePack mkFlavor S (canonM5MkRecvR S) (m5MkRecvSplitNums S) :=
  mkSlotShapePack mkFlavor mkMode S tlPrfMk (by decide)
    (fun b => rawMkLift1 (prfMkRecvInitLegC S b))
    (fun Fu opk => m5SlotRecvChalClosedHC S Fu.K_on Fu.K_ro opk) (m5MkRecvSplitNums S)
    (fun b => by
      rw [m5MkRecvSplitNums_cOn]
      omega)
    (fun b => by rw [m5MkRecvSplitNums_cOff])
    (mkRecvH_pqAuthMFOpB S) (fun b => mk_inRange_all_of (mkRecvH_inRange S b))
    (fun b w hw => (compQPred_reSampC_eq _ _ _).trans (compQPred_mapQueryComp_false _ _ (mkRecvInit_noQ S b)))
    (eval_mkRecvInit_ok S) (fun _ => trivial) (fun b {_} h => lits_mkRecvInit S b h) slotSendHC_mk_neLen
    (slotRecvC_cert S) (slotRecvC_ne32 S)

end SlotArms

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase
