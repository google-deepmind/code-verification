/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.StepSimUnder
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfCpaPrimBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShcrKHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElimQueryBound
import Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize
import Computational.Proofs.WordRAM.Form1.PqAuthAnsBg
import Computational.Proofs.WordRAM.Form1.PqPrimAnsBound
import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile

/-!
# Scoped Truncating `Auth.{sig, gdh}` Reductions, Static Fuels, & `AuthCanonExecHypsT` (`CanonAuFuelsT`)

Untrusted, proofs only (`Computational/Proofs/`). Parallel T-arm counterpart of the `Auth` side of
`CanonKiCompInst` + `CanonKiResT` + `CanonKiFuelsT`, routing **only** `Auth.sig` (`a1s2KindProgH`)
and `Auth.gdh` (`a1g2KindProgH`) through `CanonKiTrunc.canonKiTruncR` (`canonAuTSigR`,
`canonAuTGdhR`) while leaving `Auth.shcr`, `Auth.ck`, `Auth.msgk`, `Auth.cpa`, and `Auth.int`
(`canonAuthPrimR2`, `shcrAuth1KeyKindProgH`, `roFixedShadowArmC`) **100%
untouched**, at `canonAuthNatFuels` (`mult = 10850 = 35 * 310`, `pqCanonKindListOffOn` on
`sigKs` / `gdhKs`):

1. **Honest Truncation No-Op & Regime A / Regime B Non-Vacuity Witnesses (§1):**
   Proves `EqOnInv` and `RunEqD` agreement between `canonAuTSigR` / `canonAuSigR` and between
   `canonAuTGdhR` / `canonAuGdhR` on every `SigDdhAnsHonest` challenger (`ansDeclOn_of_sigDdhAnsHonest`)
   as well as concrete `sigReal` / `liftImpl gdhReal` / `capChalS` challengers, instantiated at
   **Regime A (`w = 64, n = 2 ^ 20`)** (including `UnboundedAuthSide`, `AuthAdvOK`, and the
   `2 ^ 64 < q_total * sigXS` uniform-fuel overflow witness) and **Regime B (`w = 192, n = 2 ^ 130`)**.
2. **`authPqMFRedsTOf` / `authPqMFRedsT`, `RedGenOK1 35`, & Tight `descBits ≤ 2 ^ 30` / `2 ^ 38` (§2):**
   Swaps only `.sig` and `.gdh` on `authPqMFRedsOf`, preserving `.shcr`, `.ck`, `.msgk`, `.cpa`, and
   `.int` definitionally (`rfl`), and closes `RedGenOK1 35` and `256 * descBits ≤ 2 ^ 38`.
3. **`AuthCanonKernelSimGT` & `AuthCompileSimHolesPqMFT` → `AuthAdvLinkSpqr` (§3):**
   Transfers `Auth.{sig, gdh}` through `DeclGood` + `reSampR_canonKiTruncR_runEqD` while keeping the
   remaining 5 `Auth` arms identical.
4. **`au_{sig, gdh}_fuels_okT` & `AuthCanonExecHypsT` → `Abstractδ` (§4):**
   Bounds `canonKiTruncC` on `pqAuthSigAndDdhIface` by `≤ 310 ×` (`58 ≤ 310` on `KiTruncTag` +
   `310` on `FirstMsgPTag`), closing all 23 static `Auth` fuel obligations at
   `PqCanonFuels.canonAuthNatFuels` (`pqCanonKindListOffOn` on `sigKs` / `gdhKs`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT

open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (sigCap_coin_false' gdhCap_coin_false' authAns_sigReal authAns_gdhReal authAns_mkReal authAns_intReal authAns_primDef authAns_primImp authAdvLinkAtP_core)

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMKindBudget
  RAMKindBudget2 RAMMacros RAMTwoStageTotalTime RAMWidthOK RAMWordWindow TwoStageRAMTransducer
  capQ capQ₀ natFieldBits ramTime wordsFor)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface Ops Sig
  TwoStageCostedReduction Ty atomicPureOps bits pqAtomicOps pqAtomicSig reductionSizeBudget)
open _root_.SignalPqxdh (AeadIndCpa AuthAdversary BoundedAdv Bytes CryptoWellFormedPrimitivesδ
  DdhQuery GapDhWithSign GapSigEufCma KemShCr KeyIndAdversary MessageKeys PrfChainKey PrfHmac
  PrfHmacQuery PrfMsgKeys PrfMsgKeysQuery PrimBaseSpec PrimQuery Primitives QueryBudget Setup
  SetupFits32 SigQuery authSpec isDdhChalQuery isPrimQuery isPrimQuery₀ isSigChalQuery prfHmacSpec
  prfMsgKeysSpec primBaseImpl primImpl primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (AuthPTag PB pqAuthPrimIface pqAuthSigAndDdhIface pqPrfHmacIface
  pqPrfMkIface sigAndDdhOracle)
open _root_.SignalPqxdh.Security (Auth1KeyReductionFamily authGdhQueryBudget authKindCounts
  authPrimIfacePrimQueryWeight gdhPrimQueryBudget primQueryBudget samplerZeroQueryWeight
  stepCostBudget stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin ckWire cpaWire gdhWire intWire mkWire
  pqxdhRAMTime shcrWire sigWire)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAbstractδ PqxdhAbstractδAt PqxdhAuth1KeyAbstractδ
  PqxdhAuth1KeyAbstractδAt PqxdhCorrectAndSecureAbstractδ PqxdhCorrectAndSecureAbstractδAt
  authAdviceBudget keyIndAdviceBudget)
open Computational.Proofs.ReductionDsl.StepSimUnder (simulateQ_simulateQ_of_absorb)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle (auth1KeyKindDslFamily)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfCpaPrimBoundsH
  (aeadCpa1KeyKindProgH_q_prim prfCk1KeyKindProgH_primBounded prfHmac1KeyKindProgH_primBounded
   prfMsgKeys1KeyKindProgH_primBounded)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
  (shcrAuth1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms
  (aeadCpa1KeyKindProg prfCk1KeyKindProg prfHmac1KeyKindProg prfMsgKeys1KeyKindProg
   shcrAuth1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH prfCk1KeyKindProgH prfHmac1KeyKindProgH prfMsgKeys1KeyKindProgH
   shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1g2KindProg a1s2KindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine
  (a1g2KindProgH_elim a1s2KindProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShcrKHRefine
  (shcrAuth1KeyKindProgH_eval1_elim shcrAuth1KeyKindProgH_eval2_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (absorb_primBaseImpl absorb_primBaseImpl_add absorb_primBaseImpl_liftTarget_add primBaseImpl_inr
   primElim0 primElimL primImpl_eq_pure primVal)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElimQueryBound
  (isQueryBoundP_simulateQ_primElimL)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB exprOpsB redOpsB
  redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1 compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW asmExtCodeC
  concreteCompMapCfmCode concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireBridge wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthEMF_extOKOn_opB
  pqAuthExtraOpB pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (a1g2H_finish_nb a1g2H_handle_nb
  a1g2H_init_nb a1s2H_finish_nb a1s2H_handle_nb a1s2H_init_nb)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB compNodes_le_of_nb)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (RedCodeShiftOK RedCodeSmall22 a1g2H_finish_pb
  a1g2H_handle_pb a1g2H_init_pb a1s2H_finish_pb a1s2H_handle_pb a1s2H_init_pb authPhaseB
  authPhaseB_clampPhase1 canonAuthSigDdhC_stats compNB_clampPhase1 compNodes_mapQueryComp_add
  compNodes_reSampC compQueries_mapQueryComp compQueries_reSampC compSamps_mapQueryComp
  compSamps_reSampC of_authPhaseB pqAuthTightCompLen pqAuthTightCompLen_mapQueryComp_add
  pqAuthTightCompLen_reSampC pqAuthTightExprLen pqAuthTightOpLen pqAuthTightRed1Len
  size_mapQueryComp_add two_pow_22_le_of_wordCap)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec (auth_handlePC_small22
  compLen_asmExtCodeC_le compReq_asmExtCodeC_le_7_nodes natFinishPC_small22 natInitPC_small22
  res1_descBits_le_asmExtCodeC_tight wordsFor_fb_hb2M_le_two_pow_192)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR
  reSampR2 size_reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif liftImpl run_liftImpl)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pqAuthSigDdhAnsBridge
  pqPrfHmacAnsBridge pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (boolLay_phaseDesLen boolSer_len layW_authQ
  layW_bool layW_pb layW_pbPair natRC pbPairLay_phaseDesLen pbPairSer_root_len pbPqLay_phaseDesLen
  pbSer_len sp_pbPairSer sp_pbSer sp_unitSer unitSer_len)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (authQLay authRSer boolLay pbPairLay
  pbPairSer pbPqLay pbSer unitSer)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthSigDdhQuerySer)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD RunEqD2 aeadIndCpa_eq_of_runEqD2
  capChalS cpaSplit gapDhWithSign_eq_of_runEqD gapDhWithSign_eq_of_runEqD_base
  gapSigEufCma_eq_of_runEqD gapSigEufCma_eq_of_runEqD_base gdhReal intReal
  kemShCr_eq_of_runEqD2 mkReal prfChainKey_eq_of_runEqD prfHmac_eq_of_runEqD prfMsgKeys_eq_of_runEqD
  shcrYOK sigReal)
open Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize (a1g2KindProgH_size_le a1s2KindProgH_size_le)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primSigDdh_domain)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort IntCacheShort MkCacheShort
  aeadEnc_length_le authBg authBg_aeadDec_of authBg_aeadEnc_of authBg_chainKdfNext authBg_chainKdfSeed
  authBg_default authBg_deriveMsgKeys authBg_primVal_inl authBg_rootCreateChain authBg_spqrInitRecv_of
  authBg_spqrInitSend_of authChalBg authChalBg_hm_default authChalBg_intReal_inr
  authChalBg_mk_default authChalBg_mkReal_inr authSigDdhBg authSigDdhBg_default
  authSigDdhBg_gdhReal_inr authSigDdhBg_sigReal_inr capDefault intCacheShort_nil
  intReal_preserves_short mkCacheShort_nil mkReal_preserves_short)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBound (codShort_primVal)
open Computational.Proofs.WordRAM.Form1.PqTagCapAuth (a1g2H_totalCost_le_RAM a1s2H_totalCost_le_RAM)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrim (PrimFree PrimOnly)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrimS (coinUnif_capChalS_prim0
  coinUnif_capChalS_primL cpaSplit_cpaAdvOf_choose implS_prim_liftTarget_add runEqD2_reSampR2
  runEqD_capQ_primElim)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferS (answersInSInv_capChalS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (AuthTransducerLinks KeyIndTransducerLinks pqxdhAbstractδAt_of_form1 pqxdhAbstractδ_of_form1 pqxdhAuth1KeyAbstractδAt_of_kindHyps pqxdhAuth1KeyAbstractδ_of_kindHyps_38 pqxdhCorrectAndSecureAbstractδAt_of_form1 pqxdhCorrectAndSecureAbstractδ_of_form1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (AuthReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthElimClosed (authPrfCpaHElim_proved)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthKernelSim (CompiledSim1 CompiledSim2Q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange CanonAuthSigDdhTag
  CanonWidths QueriesArgIn QueryCodeOKArgOn RedQueriesArgIn ansBridgeReSamp canonAuthPTag
  canonAuthPrimC_queries canonAuthPrimR canonAuthPrimR2 canonAuthSigDdhQuery canonAuthSigDdhR
  canonPrfHmacR canonPrfMkR gen_of_asmOps_argOn mapQueryComp mapQueryComp_compOpsB
  mapQueryComp_queriesIn mapQueryRed mapQueryRed2
  pqAuthPrimW_bridgeCompat pqAuthPrimWireSecW pqAuthSigDdhW_bridgeCompat pqAuthSigDdhW_ofQ_toQ
  pqAuthSigDdhWireSecW pqPrfHmacW_bridgeCompat pqPrfHmacWireSecW pqPrfMkW_bridgeCompat
  pqPrfMkWireSecW queriesArgIn_reSampC querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange a1s2H_inRange ckH_inRange
  reSampR2_canonAuthPrimR2_runEqD2 reSampR2_canon_cpaH_runEqD2 reSampR_canonAuthPrimR_eval
  reSampR_canonAuthSigDdhR_eval reSampR_canon_hmH_eval reSampR_canon_mkH_eval shcrAH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (ansDeclOn_capChalS ansDeclOn_gdhReal
  ansDeclOn_sigReal declLe_of_codShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (AnsDeclOn EqOnInv InvPres
  KiTruncTag canonKiTruncC canonKiTruncC_opsB canonKiTruncC_queriesIn canonKiTruncQuery
  cost_canonKiTruncQuery_ki pureEval?_canonKiTruncQuery
  reSampC_canonKiTruncQuery_eqOnInv reSampR_mapQueryRed_eqOnInv truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries compSamps isPqMFTbl0Op
  natFieldBits_le_of_lt_two_pow natFieldBits_two_pow_22_le redQueries1 redSamps1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthHmDomShort AuthMkDomShort
  AuthSigDdhDomShort CanonDom1 KernelSim2Q SpqrOutBounded2 auBg1 runEqD2_wire_of_kernelSim2Q
  runEqD_wire_of_kernelSim1_q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuGdhR canonAuSigR
  redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (AuthPrfCpaHElim AuthSigGdhHPrimCap KernelSim1
  a1g2KindProgH_ddh_sig_caps a1s2KindProgH_sig_ddh_caps aeadCpa1KeyKindProg_choose_len_le
  authSigGdhHPrimCap_proved capQ₀_eq_capQ coinUnif_gdhReal coinUnif_intReal coinUnif_mkReal
  coinUnif_primBaseImpl coinUnif_sigReal pqBaseSampFn pqBaseSampFn_deq primBaseImpl_inl
  reSampR2_authPrim_primBounded runEqD_of_authCoinDropRel_primElimL runEqD_of_primElim0
  runEqD_of_primElimL runEqD_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampExprCost clampExprSize
  clampFixedBounded_ck clampFixedBounded_gdh clampFixedBounded_of_shcrYOK clampFixedBounded_shcr1
  clampFixedBounded_sig clampIn1 clampIn1_eval clampIn2 clampTypeCost cost_clampPhase1_le
  redOpsB_pqAuthMFOpB_clampIn1 redQueriesIn2_clampIn2 redQueriesIn_clampIn1 runEqD2_clampIn2
  size_clampIn1_le totalQueries_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplit1OK AuthCkExecOK AuthCpaExecOK
  AuthIntExecOK AuthMkExecOK AuthShcrExecOK AuthSplitNums AuthSplitOK CanonArm1ExecOK
  KeyIndCanonExecHyps a1g2H_handleCost_le_RAM a1s2H_handleCost_le_RAM au_ck_fuels_ok au_cpa_fuels_ok
  au_int_fuels_ok au_mk_fuels_ok au_shcr_fuels_ok authNIO_ge_n canonAuSigDdhC_cost_le
  canonAuthNatFuels mapQueryComp_costAtS_le_mul mapQueryComp_cost_le_mul natRC_all_fuels_ok_offOn
  stepCostBudgetRAM_floor)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (a1g2H_pqAuthMFOpB a1s2H_pqAuthMFOpB
  canonAuthSigDdhC_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (CanonArm1PhaseOK CanonArm2PhaseOK KeyIndCanonPhaseHyps authPqMFReds authPqMFReds_of_ge64 dummyOracleRAMTransducer form1KeyIndForAbstract_35_of_canonPhaseHyps pqCanonTSplit pqCanonTUnif res1ForAbstract_of_canonArm1 res2ForAbstract_of_canonArm2 two_pow_18_le_authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels auBg1_le_auPTagCapG
  authAnsCap authPqMFRedsOf authPqMFRedsOf_ck_desc_le_38 authPqMFRedsOf_cpa_desc_le_38
  authPqMFRedsOf_int_desc_le_38 authPqMFRedsOf_msgk_desc_le_38 authPqMFRedsOf_r_le
  authPqMFRedsOf_shcr_desc_le_38 bits_stepCostBudget_le_408_of_unboundedAuthSide
  canonAuCkNatRC canonAuCpaNatRC2 canonAuHmNatRC canonAuMkNatRC canonAuShcrNatRC2
  fits_of_le_two_pow_24 spqrOutBounded2_2pow17_of_linear wordCap_lt_two_pow_w)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auAuthSigDdhCapG auAuthSigDdhCapG_le auPrfHmacCapG auPrfMkCapG nativeAnsAG nativeQueryCodeG pqECNatAuthPrimG pqECNatAuthSigDdhCapG pqECNatPrfHmacG pqECNatPrfMkG queryLG queryRG queryWG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Auth1KeyUnboundedRAMHyps
  AuthAdvLinkSpqr CkInHonest CpaIn₂Honest Form1Auth1KeyForAbstract GdhInHonest IntAnsHonest
  MkAnsHonest PrimAnsHonest ShcrIn₁Honest ShcrIn₂Honest SigDdhAnsHonest SigInHonest
  UnboundedAuthSide UnitInHonest authNIO cpaChOK gdhChalPreds intChalPreds mkChalPreds
  pqChalAnsBudget pqPrimAnsBudget pqxdhAuth1KeyForAbstract_of_kindHyps pqxdhRAMTimeMin
  primChalPreds sigChalPreds)

/-! ## 1. Scoped 32B-Guarded `canonAuTruncR`, Honest No-Op Equivalence, & Regime A / B Witnesses -/

/-- Option A 32-byte input-length-guarded `Auth.{sig, gdh}` query normalizer over
`pqAuthSigAndDdhIface`:
* On `.inl (.inl .isCanonical)` (`PB 32 → Bool`): binds `x ← ret e`, checks `ok := (x.length = 32)`,
  queries `.isCanonical (if ok then x else [])`, and returns `ok && y`.
* On `.inr (.inr ())` (`.ddh : PB 32 × PB 32 × PB 32 → Bool`): binds `t ← ret e`, checks
  `ok := (t.1.length = 32 && t.2.1.length = 32)` (**slots 1 & 2 only** — slot 3 `Z` is unguarded),
  queries `.ddh (if ok then t else ([], [], t.2.2))`, and returns `ok && y`.
* On all other tags `g`: delegates directly to `CanonKiTrunc.canonKiTruncQuery W g e`. -/
@[expose] def canonAuTruncQuery (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} :
    (g : pqAuthSigAndDdhIface.Tag) → Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g) →
      Comp pqAtomicOps pqAuthSigAndDdhIface Γ (pqAuthSigAndDdhIface.cod g)
  | .inl (.inl .isCanonical), e =>
      .bind (.ret e)
        (.bind (.ret (.eqN (.op (O := pqAtomicOps) (.pbytesLen 32) .v0) (.nat 32)))
          (.bind (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .isCanonical))
              (.ite .v0 .v1 (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit)))
            (.ret (.and .v1 .v0))))
  | .inr (.inr ()), e =>
      let z0 : Expr pqAtomicOps
        (.bool :: pqAuthSigAndDdhIface.dom (.inr (.inr ())) :: Γ) (PB 32) :=
        .op (O := pqAtomicOps) (.pbytesLit 32 []) .unit
      .bind (.ret e)
        (.bind (.ret (.and
            (.eqN (.op (O := pqAtomicOps) (.pbytesLen 32) (.fst .v0)) (.nat 32))
            (.eqN (.op (O := pqAtomicOps) (.pbytesLen 32) (.fst (.snd .v0))) (.nat 32))))
          (.bind (.query (I := pqAuthSigAndDdhIface) (Sum.inr (Sum.inr ()))
              (.ite .v0 .v1 (.pair z0 (.pair z0 (.snd (.snd .v1))))))
            (.ret (.and .v1 .v0))))
  | g, e => canonKiTruncQuery W g e

@[expose] def canonAuTruncC (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t :=
  mapQueryComp (fun g e => canonAuTruncQuery W g e) c

@[expose] def canonAuTruncR {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out) :
    CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out :=
  mapQueryRed (fun g e => canonAuTruncQuery W g e) R

/-- `canonAuSigR` with `canonAuTruncR` in place of `canonAuthSigDdhR`: truncates `KiTruncTag`
(`PTag`s and `sign`) answers to declared widths and enforces 32B input-length guards on
`.isCanonical` (`|pk| = 32`) and `.ddh` (`|X| = 32 ∧ |Y| = 32`). -/
@[expose] def canonAuTSigR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw) (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b)))

/-- `canonAuGdhR` with `canonAuTruncR` in place of `canonAuthSigDdhR`: truncates `KiTruncTag`
(`PTag`s and `sign`) answers to declared widths and enforces 32B input-length guards on
`.isCanonical` (`|pk| = 32`) and `.ddh` (`|X| = 32 ∧ |Y| = 32`). -/
@[expose] def canonAuTGdhR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw) (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b)))

/-- **CHT counterexample exclusion on `.isCanonical` (COORD Condition 4):** for **every** answer
predicate `Ans` (including `AnsPred.reSamp f Ans₀` and worst-case `W_chal`), whenever
`(e.eval ρ : Bytes).length ≠ 32`, every reachable output `y` in `gsupp` of
`wireEval (reSampC f (canonAuTruncQuery W (.inl (.inl .isCanonical)) e)) ρ` is `false`. -/
theorem canonAuTruncQuery_isCanonical_gsupp_eq_false (W : CanonWidths)
    (f : SampFn pqAuthSigAndDdhIface) (Ans : AnsPred (reSampI pqAuthSigAndDdhIface f))
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom (.inl (.inl .isCanonical))))
    (ρ : Env Γ) (hlen : (e.eval ρ : Bytes).length ≠ 32)
    {y : Bool}
    (hy : y ∈ gsupp (reSampI pqAuthSigAndDdhIface f) Ans
      (wireEval (reSampC f (canonAuTruncQuery W (.inl (.inl .isCanonical)) e)) ρ)) :
    y = false := by
  dsimp only [canonAuTruncQuery, reSampC, wireEval] at hy
  obtain ⟨x, hx, hy1⟩ := mem_gsupp_bind hy
  obtain rfl := mem_gsupp_pure hx
  obtain ⟨ok, hok, hy2⟩ := mem_gsupp_bind hy1
  obtain rfl := mem_gsupp_pure hok
  obtain ⟨y0, _, hy3⟩ := mem_gsupp_bind hy2
  obtain rfl := mem_gsupp_pure hy3
  have hokF : (Expr.eqN (.op (O := pqAtomicOps) (.pbytesLen 32) .v0) (.nat 32)).eval
      (.cons (e.eval ρ) ρ) = false := by
    change decide ((e.eval ρ : Bytes).length = 32) = false
    exact decide_eq_false hlen
  rw [hokF]
  rfl

/-- Length-rejection invariant on `PrimBaseSpec + sigAndDdhSpec` challengers for `canonAuTruncQuery`:
on `Inv` states, `.isCanonical pk` at `pk.length ≠ 32` behaves identically to querying `.isCanonical []`
and overriding the boolean output to `false`, and `.ddh (X, Y, Z)` at `(|X| == 32 && |Y| == 32) = false`
behaves identically to querying `.ddh ([], [], Z)` and overriding the boolean output to `false`. -/
@[expose] def AuSigDdhLenGuardOn {σ : Type}
    (impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp))
    (Inv : σ → Prop) : Prop :=
  (∀ (pk : Bytes) (s : σ), Inv s → pk.length ≠ 32 →
    (impl (.inl (.inr (.isCanonical pk)))).run s =
      ((impl (.inl (.inr (.isCanonical [])))).run s >>= fun p => pure (false, p.2))) ∧
  (∀ (X Y Z : Bytes) (s : σ), Inv s → (X.length == 32 && Y.length == 32) = false →
    (impl (.inr (.inr (X, Y, Z)))).run s =
      ((impl (.inr (.inr ([], [], Z)))).run s >>= fun p => pure (false, p.2)))

/-- Challenger implementations satisfying `InvPres`, `AnsDeclOn` (`KiTruncTag` declared widths),
and `AuSigDdhLenGuardOn` (32B `.isCanonical` / `.ddh` slot-1/2 length rejection) from `s`. -/
@[expose] def AuDeclGood : ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun _ impl s =>
  ∃ Inv, InvPres impl Inv ∧ AnsDeclOn impl Inv ∧ AuSigDdhLenGuardOn impl Inv ∧ Inv s

/-- Per-query `EqOnInv` agreement for `canonAuTruncQuery` under `AnsDeclOn` + `AuSigDdhLenGuardOn`. -/
theorem reSampC_canonAuTruncQuery_eqOnInv {σ : Type}
    {impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp)} {Inv : σ → Prop}
    (W : CanonWidths) (f : SampFn pqAuthSigAndDdhIface)
    (hA : AnsDeclOn impl Inv) (hL : AuSigDdhLenGuardOn impl Inv)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange W g) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (ρ : Env Γ) :
    EqOnInv impl Inv ((reSampC f (canonAuTruncQuery W g e)).eval ρ)
      ((reSampC f (Comp.query g e)).eval ρ) := by
  have hsim : ∀ i : (PrimBaseSpec + sigAndDdhSpec).Domain,
      simulateQ impl (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) i)) = impl i :=
    fun i => by rw [simulateQ_query]; simp
  rcases g with (t | t) | (m | u)
  · cases t with
    | isCanonical =>
      intro s hs
      let x : Bytes := e.eval ρ
      let ok : Bool := decide (x.length = 32)
      let i1 : (PrimBaseSpec + sigAndDdhSpec).Domain :=
        .inl (.inr (.isCanonical (if ok then x else [])))
      let i2 : (PrimBaseSpec + sigAndDdhSpec).Domain := .inl (.inr (.isCanonical x))
      change (simulateQ impl (((id : Bool → Bool) <$>
          liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) i1)) >>=
          fun y => pure (ok && y))).run s =
        (simulateQ impl ((id : Bool → Bool) <$>
          liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) i2))).run s
      rw [id_map, id_map, simulateQ_bind, hsim, hsim]
      simp only [StateT.run_bind, simulateQ_pure, StateT.run_pure]
      change (impl (.inl (.inr (.isCanonical (if decide ((e.eval ρ : Bytes).length = 32) = true
          then (e.eval ρ : Bytes) else []))))).run s >>=
          (fun p : Bool × σ => pure (decide ((e.eval ρ : Bytes).length = 32) && p.1, p.2)) =
        (impl (.inl (.inr (.isCanonical (e.eval ρ))))).run s
      cases hok : decide ((e.eval ρ : Bytes).length = 32)
      · dsimp only
        simp only [Bool.false_and]
        exact (hL.1 (e.eval ρ) s hs (of_decide_eq_false hok)).symm
      · dsimp only
        simp
    | _ => exact reSampC_canonKiTruncQuery_eqOnInv W f hA _ hg e ρ
  · exact reSampC_canonKiTruncQuery_eqOnInv W f hA _ hg e ρ
  · exact reSampC_canonKiTruncQuery_eqOnInv W f hA _ hg e ρ
  · cases u
    intro s hs
    let t : Bytes × Bytes × Bytes := e.eval ρ
    let ok : Bool := decide (t.1.length = 32) && decide (t.2.1.length = 32)
    let i1 : (PrimBaseSpec + sigAndDdhSpec).Domain :=
      .inr (.inr (if ok then t else ([], [], t.2.2)))
    let i2 : (PrimBaseSpec + sigAndDdhSpec).Domain := .inr (.inr t)
    change (simulateQ impl (((id : Bool → Bool) <$>
        liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) i1)) >>=
        fun y => pure (ok && y))).run s =
      (simulateQ impl ((id : Bool → Bool) <$>
        liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) i2))).run s
    rw [id_map, id_map, simulateQ_bind, hsim, hsim]
    simp only [StateT.run_bind, simulateQ_pure, StateT.run_pure]
    change (impl (.inr (.inr (if (decide (t.1.length = 32) && decide (t.2.1.length = 32)) = true
        then t else ([], [], t.2.2))))).run s >>=
        (fun p : Bool × σ => pure ((decide (t.1.length = 32) && decide (t.2.1.length = 32)) && p.1, p.2)) =
      (impl (.inr (.inr t))).run s
    rcases t with ⟨X, Y, Z⟩
    dsimp only
    have hbeq : (decide (X.length = 32) && decide (Y.length = 32)) =
        (X.length == 32 && Y.length == 32) := by simp
    rw [hbeq]
    cases hxy : (X.length == 32 && Y.length == 32)
    · simp only [Bool.false_and]
      exact (hL.2 X Y Z s hs hxy).symm
    · simp

/-- **`EqOnInv` agreement** for `canonAuTruncR` under `InvPres` + `AnsDeclOn` + `AuSigDdhLenGuardOn`. -/
theorem reSampR_canonAuTruncR_eqOnInv {σ : Type}
    {impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp)} {Inv : σ → Prop}
    {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (f : SampFn pqAuthSigAndDdhIface) (hP : InvPres impl Inv)
    (hA : AnsDeclOn impl Inv) (hL : AuSigDdhLenGuardOn impl Inv)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    (hR : RedQueriesIn (AuthSigDdhTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    EqOnInv impl Inv ((reSampR f (canonAuTruncR W R)).eval Adv x) ((reSampR f R).eval Adv x) :=
  reSampR_mapQueryRed_eqOnInv f (fun g e => canonAuTruncQuery W g e) hP
    (fun g hg e ρ => reSampC_canonAuTruncQuery_eqOnInv W f hA hL g hg e ρ) R hR Adv x

/-- **`RunEqD` on support** for `canonAuTruncR`, under any class inside `AuDeclGood`. -/
theorem reSampR_canonAuTruncR_runEqD {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (f : SampFn pqAuthSigAndDdhIface)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    (hR : RedQueriesIn (AuthSigDdhTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    {Good : ImplClass (PrimBaseSpec + sigAndDdhSpec)}
    (hG : ∀ σ impl s, Good σ impl s → AuDeclGood σ impl s) :
    RunEqD Good ((reSampR f (canonAuTruncR W R)).eval Adv x) ((reSampR f R).eval Adv x) := by
  intro σ impl s hg
  obtain ⟨Inv, hP, hA, hL, hs⟩ := hG σ impl s hg
  rw [reSampR_canonAuTruncR_eqOnInv W f hP hA hL R hR Adv x s hs]

private theorem isCanonical_eq_false_of_len_ne {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {pk : Bytes} (h : pk.length ≠ 32) :
    P.isCanonical pk = false := by
  rw [hP.isCanonical_eq_isCanonicalRef]
  unfold _root_.SignalPqxdh.isCanonicalRef
  have hb : (pk.length == 32) = false := beq_false_of_ne h
  simp [hb]

private theorem not_onCurveKey_of_len_ne {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {pk : Bytes} (h : pk.length ≠ 32) :
    ¬ _root_.SignalPqxdh.onCurveKey P pk := by
  rintro (hc | ⟨e, _, hpow⟩)
  · rw [isCanonical_eq_false_of_len_ne hP h] at hc
    exact Bool.noConfusion hc
  · exact h (hP.pow8_base_len pk e hpow)

private theorem isValidDhTriple_eq_false_of_not_len32 {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {X Y Z : Bytes}
    (h : (X.length == 32 && Y.length == 32) = false) :
    P.isValidDhTriple X Y Z = false := by
  by_cases ht : P.isValidDhTriple X Y Z = true
  · exfalso
    obtain ⟨hX, hY, _⟩ := (hP.isValidDhTriple_eq_ref X Y Z).mp ht
    cases hX32 : (X.length == 32)
    · exact hX.elim (not_onCurveKey_of_len_ne hP (beq_eq_false_iff_ne.mp hX32))
        (fun ⟨hLen, _⟩ => beq_eq_false_iff_ne.mp hX32 hLen)
    · cases hY32 : (Y.length == 32)
      · exact hY.elim (not_onCurveKey_of_len_ne hP (beq_eq_false_iff_ne.mp hY32))
          (fun ⟨hLen, _⟩ => beq_eq_false_iff_ne.mp hY32 hLen)
      · rw [hX32, hY32] at h; cases h
  · exact Bool.eq_false_iff.mpr ht

/-- Under `CryptoWellFormedPrimitivesδ P`, `sigReal P P.isValidDhTriple sk` satisfies
`AuSigDdhLenGuardOn` (`Inv := True`). -/
theorem auSigDdhLenGuardOn_sigReal {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) :
    AuSigDdhLenGuardOn (sigReal P P.isValidDhTriple sk) (fun _ => True) := by
  refine ⟨fun pk s _ hlen => ?_, fun X Y Z s _ hlen => ?_⟩
  · have h1 : (sigReal P P.isValidDhTriple sk (.inl (.inr (.isCanonical pk)))).run s =
        pure (P.isCanonical pk, s) := by
      change (StateT.lift (primImpl P (.isCanonical pk))).run s = _
      simp [primImpl, StateT.run_lift]
    have h2 : (sigReal P P.isValidDhTriple sk (.inl (.inr (.isCanonical [])))).run s =
        pure (P.isCanonical [], s) := by
      change (StateT.lift (primImpl P (.isCanonical []))).run s = _
      simp [primImpl, StateT.run_lift]
    rw [h1, h2, isCanonical_eq_false_of_len_ne hP hlen]
    simp
  · have h1 : (sigReal P P.isValidDhTriple sk (.inr (.inr (X, Y, Z)))).run s =
        pure (P.isValidDhTriple X Y Z, s) := rfl
    have h2 : (sigReal P P.isValidDhTriple sk (.inr (.inr ([], [], Z)))).run s =
        pure (P.isValidDhTriple [] [] Z, s) := rfl
    rw [h1, h2, isValidDhTriple_eq_false_of_not_len32 hP hlen]
    simp

/-- Under `CryptoWellFormedPrimitivesδ P`, `liftImpl (gdhReal P P.isValidDhTriple sc)` satisfies
`AuSigDdhLenGuardOn` (`Inv := True`). -/
theorem auSigDdhLenGuardOn_gdhReal {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sc : Bytes) :
    AuSigDdhLenGuardOn (liftImpl (gdhReal P P.isValidDhTriple sc)) (fun _ => True) := by
  refine ⟨fun pk s _ hlen => ?_, fun X Y Z s _ hlen => ?_⟩
  · have h1 : (liftImpl (gdhReal P P.isValidDhTriple sc) (.inl (.inr (.isCanonical pk)))).run s =
        pure (P.isCanonical pk, s) := by
      dsimp only [liftImpl, gdhReal]
      rw [StateT.run_lift, QueryImpl.add_apply_inl, primBaseImpl_inr]
      rfl
    have h2 : (liftImpl (gdhReal P P.isValidDhTriple sc) (.inl (.inr (.isCanonical [])))).run s =
        pure (P.isCanonical [], s) := by
      dsimp only [liftImpl, gdhReal]
      rw [StateT.run_lift, QueryImpl.add_apply_inl, primBaseImpl_inr]
      rfl
    rw [h1, h2, isCanonical_eq_false_of_len_ne hP hlen]
    simp
  · have h1 : (liftImpl (gdhReal P P.isValidDhTriple sc) (.inr (.inr (X, Y, Z)))).run s =
        pure (P.isValidDhTriple X Y Z, s) := by
      dsimp only [liftImpl, gdhReal]
      rw [StateT.run_lift]
      simp
    have h2 : (liftImpl (gdhReal P P.isValidDhTriple sc) (.inr (.inr ([], [], Z)))).run s =
        pure (P.isValidDhTriple [] [] Z, s) := by
      dsimp only [liftImpl, gdhReal]
      rw [StateT.run_lift]
      simp
    rw [h1, h2, isValidDhTriple_eq_false_of_not_len32 hP hlen]
    simp

/-- `AuSigDdhLenGuardOn` transports across `capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))`
for any tag-only cap predicate family `ps`. -/
theorem auSigDdhLenGuardOn_capChalS {k : ℕ}
    (ps : Fin k → (PrimBaseSpec + sigAndDdhSpec).Domain → Bool)
    (hpsCan : ∀ j pk, ps j (.inl (.inr (.isCanonical pk))) = ps j (.inl (.inr (.isCanonical []))))
    (hpsDdh : ∀ j X Y Z, ps j (.inr (.inr (X, Y, Z))) = ps j (.inr (.inr ([], [], Z))))
    {σ : Type} (impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp))
    (Inv : σ → Prop) (hL : AuSigDdhLenGuardOn impl Inv) :
    AuSigDdhLenGuardOn (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec)) impl)
      (fun bs => Inv bs.2) := by
  refine ⟨fun pk bs hs hlen => ?_, fun X Y Z bs hs hlen => ?_⟩
  · let i1 : (PrimBaseSpec + sigAndDdhSpec).Domain := .inl (.inr (.isCanonical pk))
    let i2 : (PrimBaseSpec + sigAndDdhSpec).Domain := .inl (.inr (.isCanonical []))
    have hblk : (∃ j, ps j i1 = true ∧ bs.1 j = 0) ↔ (∃ j, ps j i2 = true ∧ bs.1 j = 0) := by
      simp only [i1, i2, hpsCan]
    have hdec : _root_.MainSecurity.capDec ps i1 bs.1 = _root_.MainSecurity.capDec ps i2 bs.1 := by
      funext j; simp only [_root_.MainSecurity.capDec, i1, i2, hpsCan]
    change (if ∃ j, ps j i1 = true ∧ bs.1 j = 0 then
        pure (capDefault (PrimBaseSpec + sigAndDdhSpec) i1, bs)
      else (fun p => (p.1, (_root_.MainSecurity.capDec ps i1 bs.1, p.2))) <$>
        (impl i1).run bs.2) =
      ((if ∃ j, ps j i2 = true ∧ bs.1 j = 0 then
          pure (capDefault (PrimBaseSpec + sigAndDdhSpec) i2, bs)
        else (fun p => (p.1, (_root_.MainSecurity.capDec ps i2 bs.1, p.2))) <$>
          (impl i2).run bs.2) >>= fun p => pure (false, p.2))
    by_cases hb : ∃ j, ps j i2 = true ∧ bs.1 j = 0
    · have hb1 : ∃ j, ps j i1 = true ∧ bs.1 j = 0 := hblk.mpr hb
      simp only [hb1, hb, ↓reduceIte, pure_bind]; rfl
    · have hb1 : ¬ (∃ j, ps j i1 = true ∧ bs.1 j = 0) := fun h => hb (hblk.mp h)
      simp only [hb1, hb, ↓reduceIte, hdec]
      rw [hL.1 pk bs.2 hs hlen]
      simp [i2, map_eq_bind_pure_comp, bind_assoc]
  · let i1 : (PrimBaseSpec + sigAndDdhSpec).Domain := .inr (.inr (X, Y, Z))
    let i2 : (PrimBaseSpec + sigAndDdhSpec).Domain := .inr (.inr ([], [], Z))
    have hblk : (∃ j, ps j i1 = true ∧ bs.1 j = 0) ↔ (∃ j, ps j i2 = true ∧ bs.1 j = 0) := by
      simp only [i1, i2, hpsDdh]
    have hdec : _root_.MainSecurity.capDec ps i1 bs.1 = _root_.MainSecurity.capDec ps i2 bs.1 := by
      funext j; simp only [_root_.MainSecurity.capDec, i1, i2, hpsDdh]
    change (if ∃ j, ps j i1 = true ∧ bs.1 j = 0 then
        pure (capDefault (PrimBaseSpec + sigAndDdhSpec) i1, bs)
      else (fun p => (p.1, (_root_.MainSecurity.capDec ps i1 bs.1, p.2))) <$>
        (impl i1).run bs.2) =
      ((if ∃ j, ps j i2 = true ∧ bs.1 j = 0 then
          pure (capDefault (PrimBaseSpec + sigAndDdhSpec) i2, bs)
        else (fun p => (p.1, (_root_.MainSecurity.capDec ps i2 bs.1, p.2))) <$>
          (impl i2).run bs.2) >>= fun p => pure (false, p.2))
    by_cases hb : ∃ j, ps j i2 = true ∧ bs.1 j = 0
    · have hb1 : ∃ j, ps j i1 = true ∧ bs.1 j = 0 := hblk.mpr hb
      simp only [hb1, hb, ↓reduceIte, pure_bind]; rfl
    · have hb1 : ¬ (∃ j, ps j i1 = true ∧ bs.1 j = 0) := fun h => hb (hblk.mp h)
      simp only [hb1, hb, ↓reduceIte, hdec]
      rw [hL.2 X Y Z bs.2 hs hlen]
      simp [i2, map_eq_bind_pure_comp, bind_assoc]

/-- `AuDeclGood` at `capChalS ps (capDefault ...) (sigReal P P.isValidDhTriple sk)` for tag-only `ps`. -/
theorem auDeclGood_capChalS_sigReal {k : ℕ} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : Bytes) (ps : Fin k → (PrimBaseSpec + sigAndDdhSpec).Domain → Bool)
    (hpsCan : ∀ j pk, ps j (.inl (.inr (.isCanonical pk))) = ps j (.inl (.inr (.isCanonical []))))
    (hpsDdh : ∀ j X Y Z, ps j (.inr (.inr (X, Y, Z))) = ps j (.inr (.inr ([], [], Z))))
    (bs : (Fin k → ℕ) × List Bytes) :
    AuDeclGood _ (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (sigReal P P.isValidDhTriple sk)) bs :=
  ⟨fun _ => True, fun _ _ _ _ _ => trivial,
    ansDeclOn_capChalS ps _ (fun _ => True) (ansDeclOn_sigReal hP P.isValidDhTriple sk),
    auSigDdhLenGuardOn_capChalS ps hpsCan hpsDdh _ (fun _ => True) (auSigDdhLenGuardOn_sigReal hP sk),
    trivial⟩

/-- `AuDeclGood` at `capChalS ps (capDefault ...) (liftImpl (gdhReal P P.isValidDhTriple sc))` for tag-only `ps`. -/
theorem auDeclGood_capChalS_gdhReal {k : ℕ} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sc : Bytes) (ps : Fin k → (PrimBaseSpec + sigAndDdhSpec).Domain → Bool)
    (hpsCan : ∀ j pk, ps j (.inl (.inr (.isCanonical pk))) = ps j (.inl (.inr (.isCanonical []))))
    (hpsDdh : ∀ j X Y Z, ps j (.inr (.inr (X, Y, Z))) = ps j (.inr (.inr ([], [], Z))))
    (bs : (Fin k → ℕ) × Unit) :
    AuDeclGood _ (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (liftImpl (gdhReal P P.isValidDhTriple sc))) bs :=
  ⟨fun _ => True, fun _ _ _ _ _ => trivial,
    ansDeclOn_capChalS ps _ (fun _ => True) (ansDeclOn_gdhReal hP P.isValidDhTriple sc),
    auSigDdhLenGuardOn_capChalS ps hpsCan hpsDdh _ (fun _ => True) (auSigDdhLenGuardOn_gdhReal hP sc),
    trivial⟩

/-- **Stateful trace/distribution no-op theorem (`Auth.sig`):** on any challenger preserving `Inv`
with `AnsDeclOn impl Inv` and `AuSigDdhLenGuardOn impl Inv`, `canonAuTSigR` and `canonAuSigR`
induce **identical** `StateT σ ProbComp` runs from every `Inv` state. -/
theorem canonAuTSigR_eqOnInv_canonAuSigR {σ : Type}
    {impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hP : InvPres impl Inv) (hA : AnsDeclOn impl Inv) (hL : AuSigDdhLenGuardOn impl Inv)
    (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool) (pk : Bytes) :
    EqOnInv impl Inv ((canonAuTSigR S b w hw).eval Adv pk)
      ((canonAuSigR S b w hw).eval Adv pk) := by
  intro s hs
  have h1 := reSampR_canonAuTruncR_eqOnInv tightWidths (pqBaseSampFn w hw) hP hA hL
    (clampIn1 (a1s2KindProgH S b)) (redQueriesIn_clampIn1 _ _ (a1s2H_inRange S b)) Adv pk s hs
  have h2 := reSampR_canonAuthSigDdhR_eval tightWidths (pqBaseSampFn w hw)
    (clampIn1 (a1s2KindProgH S b)) (redQueriesIn_clampIn1 _ _ (a1s2H_inRange S b)) Adv pk
  dsimp only [canonAuTSigR, canonAuSigR]
  rw [h1, h2]

/-- **Stateful trace/distribution no-op theorem (`Auth.gdh`):** on any challenger preserving `Inv`
with `AnsDeclOn impl Inv` and `AuSigDdhLenGuardOn impl Inv`, `canonAuTGdhR` and `canonAuGdhR`
induce **identical** `StateT σ ProbComp` runs from every `Inv` state. -/
theorem canonAuTGdhR_eqOnInv_canonAuGdhR {σ : Type}
    {impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hP : InvPres impl Inv) (hA : AnsDeclOn impl Inv) (hL : AuSigDdhLenGuardOn impl Inv)
    (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool) (uv : Bytes × Bytes) :
    EqOnInv impl Inv ((canonAuTGdhR S b w hw).eval Adv uv)
      ((canonAuGdhR S b w hw).eval Adv uv) := by
  intro s hs
  have h1 := reSampR_canonAuTruncR_eqOnInv tightWidths (pqBaseSampFn w hw) hP hA hL
    (clampIn1 (a1g2KindProgH S b)) (redQueriesIn_clampIn1 _ _ (a1g2H_inRange S b)) Adv uv s hs
  have h2 := reSampR_canonAuthSigDdhR_eval tightWidths (pqBaseSampFn w hw)
    (clampIn1 (a1g2KindProgH S b)) (redQueriesIn_clampIn1 _ _ (a1g2H_inRange S b)) Adv uv
  dsimp only [canonAuTGdhR, canonAuGdhR]
  rw [h1, h2]

/-- Concrete honest `sigReal` trace/distribution equality between `canonAuTSigR` and `canonAuSigR`. -/
theorem canonAuTSigR_run_sigReal_eq {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool) (pk sk : Bytes) (s : List Bytes) :
    (simulateQ (sigReal P P.isValidDhTriple sk) ((canonAuTSigR S b w hw).eval Adv pk)).run s =
      (simulateQ (sigReal P P.isValidDhTriple sk) ((canonAuSigR S b w hw).eval Adv pk)).run s :=
  canonAuTSigR_eqOnInv_canonAuSigR (Inv := fun _ => True) (fun _ _ _ _ _ => trivial)
    (ansDeclOn_sigReal hP P.isValidDhTriple sk) (auSigDdhLenGuardOn_sigReal hP sk)
    S b w hw Adv pk s trivial

/-- Concrete honest `gdhReal` trace/distribution equality between `canonAuTGdhR` and `canonAuGdhR`. -/
theorem canonAuTGdhR_run_gdhReal_eq {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool) (uv : Bytes × Bytes) (sc : Bytes) :
    (simulateQ (liftImpl (gdhReal P P.isValidDhTriple sc))
        ((canonAuTGdhR S b w hw).eval Adv uv)).run () =
      (simulateQ (liftImpl (gdhReal P P.isValidDhTriple sc))
        ((canonAuGdhR S b w hw).eval Adv uv)).run () :=
  canonAuTGdhR_eqOnInv_canonAuGdhR (Inv := fun _ => True) (fun _ _ _ _ _ => trivial)
    (ansDeclOn_gdhReal hP P.isValidDhTriple sc) (auSigDdhLenGuardOn_gdhReal hP sc)
    S b w hw Adv uv () trivial

/-- Concrete `Setup` witness (`1024` identities, `SetupFits32`) for Regime A & Regime B checks. -/
@[expose] def auTWitnessSetup : Setup :=
  { N_id := 1024
    N_recv := 16
    N_opk := 64
    N_no_opk := 16
    N_send_opk := 64
    N_send_no_opk := 16 }

/-- Concrete Regime A `QueryBudget` (`q_total = 2 ^ 22`, `q_ro = 2 ^ 22`, `q_on = 16`). -/
@[expose] def auTWitnessBudgetA : QueryBudget :=
  { q_ro := 2 ^ 22
    q_roRoot := 0
    q_total := 2 ^ 22
    q_on := 16 }

/-- Concrete Regime B `QueryBudget` (`q_total = 2 ^ 30`, `q_ro = 2 ^ 30`, `q_on = 2 ^ 16`). -/
@[expose] def auTWitnessBudgetB : QueryBudget :=
  { q_ro := 2 ^ 30
    q_roRoot := 0
    q_total := 2 ^ 30
    q_on := 2 ^ 16 }

theorem auTWitnessSetup_fits32 : SetupFits32 auTWitnessSetup := by
  unfold SetupFits32 auTWitnessSetup; decide

/-- **Machine-checked Regime A (`w = 64, n = 2 ^ 20`) non-vacuity, `2 ^ 64` uniform-fuel overflow,
& honest-trace no-op witness:**
1. `UnboundedAuthSide auTWitnessSetup auTWitnessBudgetA 64 (2 ^ 20)` and `AuthAdvOK` hold.
2. Uniform step fuel `b.q_total * sigXS` overflows `2 ^ 64` (`¬ Fits 64 (b.q_total * sigXS)` and
   `2 ^ 64 < b.q_total * (4000000000 * (b.q_total + 1))`), whereas `sigXS` itself satisfies
   `Fits 64 sigXS` and per-kind `sigKs` avoids the `q_total * xOn` product.
3. On every `SigDdhAnsHonest` challenger and every `CryptoWellFormedPrimitivesδ P` `sigReal` /
   `gdhReal` challenger (including `capChalS`), `canonAuTSigR` and `canonAuTGdhR` produce the exact
   same stateful run distribution as `canonAuSigR` and `canonAuGdhR` at `(w = 64, n = 2 ^ 20)`. -/
theorem canonAuT_witness_regimeA_w64_n20 (N : AuthSplitNums) :
    let S := auTWitnessSetup
    let b := auTWitnessBudgetA
    let w := 64
    let n := 2 ^ 20
    let F := canonAuthNatFuels b n N
    UnboundedAuthSide S b w n ∧
    UnboundedAssembly.AuthAdvOK S b (pure false) ∧
    2 ^ 64 < b.q_total * (4000000000 * (b.q_total + 1)) ∧
    ¬ Fits 64 (b.q_total * F.sigXS) ∧
    Fits 64 F.sigXS ∧
    Fits 64 F.gdhXS ∧
    (∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool) (pk sk : Bytes) (s : List Bytes),
        (simulateQ (sigReal P P.isValidDhTriple sk)
            ((canonAuTSigR S b w (by decide)).eval Adv pk)).run s =
          (simulateQ (sigReal P P.isValidDhTriple sk)
            ((canonAuSigR S b w (by decide)).eval Adv pk)).run s) ∧
    (∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool) (uv : Bytes × Bytes) (sc : Bytes),
        (simulateQ (liftImpl (gdhReal P P.isValidDhTriple sc))
            ((canonAuTGdhR S b w (by decide)).eval Adv uv)).run () =
          (simulateQ (liftImpl (gdhReal P P.isValidDhTriple sc))
            ((canonAuGdhR S b w (by decide)).eval Adv uv)).run ()) := by
  dsimp only
  have hAU : UnboundedAuthSide auTWitnessSetup auTWitnessBudgetA 64 (2 ^ 20) := by
    refine ⟨⟨by decide, by decide⟩, by decide, by decide, auTWitnessSetup_fits32, ?_⟩
    unfold RAMWidthOK; decide
  have hAdv : UnboundedAssembly.AuthAdvOK auTWitnessSetup auTWitnessBudgetA (pure false) :=
    ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _,
      isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩
  have hOv : ¬ Fits 64
      (auTWitnessBudgetA.q_total * (canonAuthNatFuels auTWitnessBudgetA (2 ^ 20) N).sigXS) := by
    unfold Fits canonAuthNatFuels auTWitnessBudgetA
    dsimp only
    norm_num
  refine ⟨hAU, hAdv, by dsimp only [auTWitnessBudgetA]; norm_num, hOv,
    by unfold Fits canonAuthNatFuels auTWitnessBudgetA; dsimp only; norm_num,
    by unfold Fits canonAuthNatFuels auTWitnessBudgetA; dsimp only; norm_num,
    fun P hP Adv pk sk s => canonAuTSigR_run_sigReal_eq hP _ _ 64 (by decide) Adv pk sk s,
    fun P hP Adv uv sc => canonAuTGdhR_run_gdhReal_eq hP _ _ 64 (by decide) Adv uv sc⟩

/-- **Machine-checked Regime B (`w = 192, n = 2 ^ 130`, plus `UnboundedAuthSide` at `n = 2 ^ 20`)
non-vacuity & honest-trace no-op witness:**
1. `RAMWordWindow 192`, `SetupFits32`, `RAMWidthOK 192` at `authNIO (2 ^ 130)`, `UnboundedAuthSide`
   at `(w = 192, n = 2 ^ 20 = ramWireMax)`, and `Fits 192` (for both `sigXS` and uniform
   `q_total * sigXS` at `n = 2 ^ 130`) hold simultaneously.
2. On every `CryptoWellFormedPrimitivesδ P` `sigReal` / `gdhReal` challenger, `canonAuTSigR` and
   `canonAuTGdhR` produce the exact same stateful run distribution as `canonAuSigR` and
   `canonAuGdhR` at `w = 192`. -/
theorem canonAuT_witness_regimeB_w192_n130 (N : AuthSplitNums) :
    let S := auTWitnessSetup
    let b := auTWitnessBudgetB
    let w := 192
    let n := 2 ^ 130
    let F := canonAuthNatFuels b n N
    RAMWordWindow w ∧
    SetupFits32 S ∧
    RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n) ∧
    UnboundedAuthSide S b w (2 ^ 20) ∧
    UnboundedAssembly.AuthAdvOK S b (pure false) ∧
    Fits 192 F.sigXS ∧
    Fits 192 (b.q_total * F.sigXS) ∧
    (∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool) (pk sk : Bytes) (s : List Bytes),
        (simulateQ (sigReal P P.isValidDhTriple sk)
            ((canonAuTSigR S b w (by decide)).eval Adv pk)).run s =
          (simulateQ (sigReal P P.isValidDhTriple sk)
            ((canonAuSigR S b w (by decide)).eval Adv pk)).run s) ∧
    (∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool) (uv : Bytes × Bytes) (sc : Bytes),
        (simulateQ (liftImpl (gdhReal P P.isValidDhTriple sc))
            ((canonAuTGdhR S b w (by decide)).eval Adv uv)).run () =
          (simulateQ (liftImpl (gdhReal P P.isValidDhTriple sc))
            ((canonAuGdhR S b w (by decide)).eval Adv uv)).run ()) := by
  dsimp only
  have hcB : stepCostBudgetRAM auTWitnessSetup auTWitnessBudgetB ≤ 2 ^ 80 := by decide
  have hrtLe : ∀ nIO : ℕ, nIO ≤ 2 ^ 131 →
      pqxdhRAMTime auTWitnessSetup auTWitnessBudgetB nIO ≤ 2 ^ 173 := by
    intro nIO hnIO
    unfold pqxdhRAMTime ramTime MainSecurity.RAMBound.ramTimeK MainSecurity.RAMBound.ramQueryIOK
      MainSecurity.RAMBound.ramTime0
    have hq : auTWitnessBudgetB.q_total = 2 ^ 30 := rfl
    rw [hq]; omega
  have hwOf : ∀ q_off nIO : ℕ, nIO ≤ 2 ^ 131 →
      RAMWidthOK 192 (2 * pqxdhRAMTimeMin auTWitnessSetup auTWitnessBudgetB q_off nIO) nIO := by
    intro q_off nIO hnIO
    unfold RAMWidthOK
    have hm : pqxdhRAMTimeMin auTWitnessSetup auTWitnessBudgetB q_off nIO ≤ 2 ^ 173 :=
      le_trans (Nat.min_le_left _ _) (hrtLe nIO hnIO)
    have hlt : (2 * pqxdhRAMTimeMin auTWitnessSetup auTWitnessBudgetB q_off nIO + nIO + 1) *
        (192 + 1) < 2 ^ 191 := by omega
    have hlog := Nat.log_lt_of_lt_pow (b := 2) (by omega) hlt
    omega
  have hnAU : authNIO (2 ^ 130) ≤ 2 ^ 131 := by unfold authNIO; norm_num
  have hwAU := hwOf (auTWitnessBudgetB.q_ro + auTWitnessBudgetB.q_roRoot) (authNIO (2 ^ 130)) hnAU
  have hAU20 : UnboundedAuthSide auTWitnessSetup auTWitnessBudgetB 192 (2 ^ 20) := by
    refine ⟨⟨by decide, by decide⟩, by decide, by decide, auTWitnessSetup_fits32, ?_⟩
    unfold RAMWidthOK; decide
  have hAdv : UnboundedAssembly.AuthAdvOK auTWitnessSetup auTWitnessBudgetB (pure false) :=
    ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _,
      isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩
  refine ⟨⟨by decide, by decide⟩, auTWitnessSetup_fits32, hwAU, hAU20, hAdv,
    by unfold Fits canonAuthNatFuels auTWitnessBudgetB; dsimp only; norm_num,
    by unfold Fits canonAuthNatFuels auTWitnessBudgetB; dsimp only; norm_num,
    fun P hP Adv pk sk s => canonAuTSigR_run_sigReal_eq hP _ _ 192 (by decide) Adv pk sk s,
    fun P hP Adv uv sc => canonAuTGdhR_run_gdhReal_eq hP _ _ 192 (by decide) Adv uv sc⟩

/-! ## 2. Native `RedCode`s, `authPqMFRedsTOf` / `authPqMFRedsT`, `RedGenOK1 35`, & Tight `descBits` -/

/-- Native `RedCode` for `canonAuTSigR` over `(pqAuthEMF w, pqECNatAuthSigDdhCapG w hw authAnsCap)`. -/
@[expose] def canonAuTSigNatRCG (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : AuthNatFuels) : RedCode :=
  let FB := wordsFor w (authNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
    (canonAuTSigR S b w (by omega))
    FB HB F.sigXI F.sigXS F.sigXF F.sigTDI F.sigTSI F.sigTDS F.sigTSS F.sigTDF F.sigTSF
    (pbPqLay 32) (layW_pb (by omega) 32) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (pbPairSer w 1569 64 []) 3

/-- Native `RedCode` for `canonAuTGdhR` over `(pqAuthEMF w, pqECNatAuthSigDdhCapG w hw authAnsCap)`. -/
@[expose] def canonAuTGdhNatRCG (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : AuthNatFuels) : RedCode :=
  let FB := wordsFor w (authNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
    (canonAuTGdhR S b w (by omega))
    FB HB F.gdhXI F.gdhXS F.gdhXF F.gdhTDI F.gdhTSI F.gdhTDS F.gdhTSS F.gdhTDF F.gdhTSF
    (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (pbSer w 32 []) 3

/-- **Truncating canonical hoisted macro-free `AuthReds` (`pqAuthEMF w`, `Bm = 35`):** swaps **only**
`.sig` (`canonAuTSigR`) and `.gdh` (`canonAuTGdhR`) on `authPqMFRedsOf`, keeping `.shcr`, `.ck`,
`.msgk`, `.cpa`, and `.int` definitionally identical (`rfl`) to `authPqMFRedsOf`. -/
@[expose] def authPqMFRedsTOf (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : AuthNatFuels) : AuthReds :=
  { (authPqMFRedsOf S b hw n F) with
    sig := withKindFuels
      (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
        (canonAuTSigR S b w (by omega)) (canonAuTSigNatRCG S b hw n F))
      F.sigKs
    gdh := withKindFuels
      (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
        (canonAuTGdhR S b w (by omega)) (canonAuTGdhNatRCG S b hw n F))
      F.gdhKs }

/-- **Total `(b, w, n)` truncating canonical hoisted macro-free `AuthReds` family.** -/
@[expose] def authPqMFRedsT (S : Setup) (F : QueryBudget → ℕ → ℕ → AuthNatFuels)
    (b : QueryBudget) (w n : ℕ) : AuthReds :=
  if hw : 64 ≤ w then
    authPqMFRedsTOf S b hw n (F b w n)
  else
    { (authPqMFReds S F b w n) with
      sig := dummyOracleRAMTransducer
      gdh := dummyOracleRAMTransducer }

theorem authPqMFRedsT_of_ge64 (S : Setup) (F : QueryBudget → ℕ → ℕ → AuthNatFuels)
    (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    authPqMFRedsT S F b w n = authPqMFRedsTOf S b hw n (F b w n) := by
  simp [authPqMFRedsT, hw]

theorem authPqMFRedsTOf_r_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : AuthNatFuels) :
    (authPqMFRedsTOf S b hw n F).sig.r ≤ 256 ∧
      (authPqMFRedsTOf S b hw n F).shcr.r ≤ 256 ∧
      (authPqMFRedsTOf S b hw n F).gdh.r ≤ 256 ∧
      (authPqMFRedsTOf S b hw n F).ck.r ≤ 256 ∧
      (authPqMFRedsTOf S b hw n F).msgk.r ≤ 256 ∧
      (authPqMFRedsTOf S b hw n F).cpa.r ≤ 256 ∧
      (authPqMFRedsTOf S b hw n F).int.r ≤ 256 :=
  ⟨show 16 ≤ 256 by decide, show 16 ≤ 256 by decide, show 16 ≤ 256 by decide,
   show 16 ≤ 256 by decide, show 16 ≤ 256 by decide, show 16 ≤ 256 by decide,
   show 16 ≤ 256 by decide⟩

theorem canonKiTruncC_pqAuthMFOpB (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compOpsB pqAuthMFOpB (canonKiTruncC W c) = compOpsB pqAuthMFOpB c :=
  canonKiTruncC_opsB W pqAuthMFOpB (fun _ => rfl)
    (fun g e => canonAuthSigDdhC_pqAuthMFOpB W (Comp.query g e)) c

theorem canonAuTruncC_queriesIn (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    QueriesIn (CanonAuthSigDdhTag W) (canonAuTruncC W c) :=
  mapQueryComp_queriesIn _ (fun g e => by
    rcases g with (t0 | t0) | (m | u)
    · cases t0 with
      | isCanonical =>
        dsimp only [canonAuTruncQuery, QueriesIn]
        exact ⟨trivial, trivial, trivial, trivial⟩
      | _ => exact canonKiTruncC_queriesIn W (Comp.query _ e)
    · exact canonKiTruncC_queriesIn W (Comp.query _ e)
    · exact canonKiTruncC_queriesIn W (Comp.query _ e)
    · cases u
      dsimp only [canonAuTruncQuery, QueriesIn]
      exact ⟨trivial, trivial, trivial, trivial⟩) c

theorem canonAuTruncR_queriesIn {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out) :
    RedQueriesIn (CanonAuthSigDdhTag W) (canonAuTruncR W R) :=
  ⟨canonAuTruncC_queriesIn W R.init, canonAuTruncC_queriesIn W R.handle,
    canonAuTruncC_queriesIn W R.finish⟩

theorem canonAuTruncC_pqAuthMFOpB (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compOpsB pqAuthMFOpB (canonAuTruncC W c) = compOpsB pqAuthMFOpB c :=
  mapQueryComp_compOpsB (p := pqAuthMFOpB) _ (fun g e => by
    have hpLen : pqAuthMFOpB (.pbytesLen 32) = true := rfl
    have hpLit : pqAuthMFOpB (.pbytesLit 32 []) = true := rfl
    rcases g with (t0 | t0) | (m | u)
    · cases t0 with
      | isCanonical =>
        simp [canonAuTruncQuery, compOpsB, exprOpsB, Expr.v0, Expr.v1, hpLen, hpLit]
      | _ => exact canonKiTruncC_pqAuthMFOpB W (Comp.query _ e)
    · exact canonKiTruncC_pqAuthMFOpB W (Comp.query _ e)
    · exact canonKiTruncC_pqAuthMFOpB W (Comp.query _ e)
    · cases u
      simp [canonAuTruncQuery, compOpsB, exprOpsB, Expr.v0, Expr.v1, hpLen, hpLit]) c

theorem redOpsB_canonAuTruncR_pqAuthMFOpB {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out) :
    redOpsB pqAuthMFOpB (canonAuTruncR W R) = redOpsB pqAuthMFOpB R := by
  show (compOpsB pqAuthMFOpB (canonAuTruncC W R.init) &&
      (compOpsB pqAuthMFOpB (canonAuTruncC W R.handle) &&
        compOpsB pqAuthMFOpB (canonAuTruncC W R.finish))) = _
  simp [redOpsB, canonAuTruncC_pqAuthMFOpB]

private theorem size_truncE_ki_le (g : pqAuthSigAndDdhIface.Tag) (hg : KiTruncTag g)
    {Γ : List (Ty pqAtomicSig)} :
    (truncE (pqAuthSigAndDdhIface.cod g) (.var .zero) :
      Expr pqAtomicOps (pqAuthSigAndDdhIface.cod g :: Γ) _).size ≤ 13 := by
  rcases g with (t | t) | (m | u)
  · cases t <;> simp [truncE, Expr.size, pqAtomicOps, atomicPureOps, AtomicPureOp.opSize]
  · exact hg.elim
  · simp [truncE, Expr.size, pqAtomicOps, atomicPureOps, AtomicPureOp.opSize, sigAndDdhOracle]
  · exact hg.elim

private theorem exprNodes_truncE_ki_le (g : pqAuthSigAndDdhIface.Tag) (hg : KiTruncTag g)
    {Γ : List (Ty pqAtomicSig)} :
    exprNodes (truncE (pqAuthSigAndDdhIface.cod g) (.var .zero) :
      Expr pqAtomicOps (pqAuthSigAndDdhIface.cod g :: Γ) _) ≤ 13 := by
  rcases g with (t | t) | (m | u)
  · cases t <;> simp [truncE, exprNodes]
  · exact hg.elim
  · simp [truncE, exprNodes, sigAndDdhOracle]
  · exact hg.elim

private theorem pqAuthTightExprLen_truncE_ki_le (g : pqAuthSigAndDdhIface.Tag) (hg : KiTruncTag g)
    {Γ : List (Ty pqAtomicSig)} :
    pqAuthTightExprLen (truncE (pqAuthSigAndDdhIface.cod g) (.var .zero) :
      Expr pqAtomicOps (pqAuthSigAndDdhIface.cod g :: Γ) _) ≤ 394 := by
  rcases g with (t | t) | (m | u)
  · cases t <;>
      simp [truncE, pqAuthTightExprLen, pqAuthTightOpLen, isPqMFTbl0Op, pqAuthExtraOpB]
  · exact hg.elim
  · simp [truncE, pqAuthTightExprLen, pqAuthTightOpLen, isPqMFTbl0Op, pqAuthExtraOpB,
      sigAndDdhOracle]
  · exact hg.elim

/-- Unified additive size/node/length bounds across `canonAuTruncC W c` over `pqAuthEMF`:
`size ≤ +45 * Q`, `compNodes ≤ +40 * Q`, `pqAuthTightCompLen ≤ +900 * Q`. -/
theorem canonKiTruncC_auth_stats (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compSamps (canonAuTruncC W c) = compSamps c ∧
      compQueries (canonAuTruncC W c) = compQueries c ∧
      (canonAuTruncC W c).size ≤ c.size + 45 * compQueries c ∧
      compNodes (canonAuTruncC W c) ≤ compNodes c + 40 * compQueries c ∧
      pqAuthTightCompLen (canonAuTruncC W c) ≤ pqAuthTightCompLen c + 900 * compQueries c := by
  have hb32 : bits 32 = 6 := by decide
  have hopL1 : pqAuthTightOpLen (.pbytesLen 32) = 48 := rfl
  have hopL2 : pqAuthTightOpLen (.pbytesLit 32 []) = 98 := rfl
  have hQKi : ∀ {Δ} (g : pqAuthSigAndDdhIface.Tag) (e : Expr pqAtomicOps Δ _),
      compSamps (canonKiTruncQuery W g e) = 0 ∧
      compQueries (canonKiTruncQuery W g e) = 1 ∧
      (canonKiTruncQuery W g e).size ≤ e.size + 1 + 45 ∧
      compNodes (canonKiTruncQuery W g e) ≤ exprNodes e + 1 + 40 ∧
      pqAuthTightCompLen (canonKiTruncQuery W g e) ≤ pqAuthTightExprLen e + 1145 + 900 := by
    intro Δ g e
    obtain ⟨hs0, hq0, hsz0, hn0, hl0⟩ := canonAuthSigDdhC_stats W (Comp.query g e)
    simp only [Comp.size, compNodes, pqAuthTightCompLen, compSamps, compQueries, Nat.mul_one]
      at hs0 hq0 hsz0 hn0 hl0
    change compSamps (canonAuthSigDdhQuery W g e) = 0 at hs0
    change compQueries (canonAuthSigDdhQuery W g e) = 1 at hq0
    change (canonAuthSigDdhQuery W g e).size ≤ _ at hsz0
    change compNodes (canonAuthSigDdhQuery W g e) ≤ _ at hn0
    change pqAuthTightCompLen (canonAuthSigDdhQuery W g e) ≤ _ at hl0
    rcases g with (t0 | t0) | (m | u)
    · have hts := size_truncE_ki_le (Sum.inl (Sum.inl t0)) trivial (Γ := Δ)
      have htn' := exprNodes_truncE_ki_le (Sum.inl (Sum.inl t0)) trivial (Γ := Δ)
      have htl := pqAuthTightExprLen_truncE_ki_le (Sum.inl (Sum.inl t0)) trivial (Γ := Δ)
      dsimp only [pqAuthSigAndDdhIface, _root_.SignalPqxdh.Costed.pqAuthChalIface] at hts htn' htl
      refine ⟨by simp [canonKiTruncQuery, truncQ, compSamps, hs0],
        by simp [canonKiTruncQuery, truncQ, compQueries, hq0], ?_, ?_, ?_⟩ <;>
        (simp only [canonKiTruncQuery, truncQ, Comp.size, compNodes, pqAuthTightCompLen]; omega)
    · exact ⟨hs0, hq0, by dsimp only [canonKiTruncQuery]; omega,
        by dsimp only [canonKiTruncQuery]; omega, by dsimp only [canonKiTruncQuery]; omega⟩
    · have hts := size_truncE_ki_le (Sum.inr (Sum.inl m)) trivial (Γ := Δ)
      have htn := exprNodes_truncE_ki_le (Sum.inr (Sum.inl m)) trivial (Γ := Δ)
      have htl := pqAuthTightExprLen_truncE_ki_le (Sum.inr (Sum.inl m)) trivial (Γ := Δ)
      dsimp only [pqAuthSigAndDdhIface, _root_.SignalPqxdh.Costed.pqAuthChalIface] at hts htn htl
      refine ⟨by simp [canonKiTruncQuery, truncQ, compSamps, hs0],
        by simp [canonKiTruncQuery, truncQ, compQueries, hq0], ?_, ?_, ?_⟩ <;>
        (simp only [canonKiTruncQuery, truncQ, Comp.size, compNodes, pqAuthTightCompLen]; omega)
    · exact ⟨hs0, hq0, by dsimp only [canonKiTruncQuery]; omega,
        by dsimp only [canonKiTruncQuery]; omega, by dsimp only [canonKiTruncQuery]; omega⟩
  have hQ : ∀ {Δ} (g : pqAuthSigAndDdhIface.Tag) (e : Expr pqAtomicOps Δ _),
      compSamps (canonAuTruncQuery W g e) = 0 ∧
      compQueries (canonAuTruncQuery W g e) = 1 ∧
      (canonAuTruncQuery W g e).size ≤ e.size + 1 + 45 ∧
      compNodes (canonAuTruncQuery W g e) ≤ exprNodes e + 1 + 40 ∧
      pqAuthTightCompLen (canonAuTruncQuery W g e) ≤ pqAuthTightExprLen e + 1145 + 900 := by
    intro Δ g e
    rcases g with (t0 | t0) | (m | u)
    · cases t0 with
      | isCanonical =>
        refine ⟨rfl, rfl, ?_, ?_, ?_⟩
        · dsimp only [canonAuTruncQuery, Comp.size, Expr.size, Expr.v0, Expr.v1,
            pqAtomicOps, atomicPureOps, AtomicPureOp.opSize]
          rw [hb32]; simp only [List.length_nil]; omega
        · dsimp only [canonAuTruncQuery, compNodes, exprNodes, Expr.v0, Expr.v1]
          omega
        · dsimp only [canonAuTruncQuery, pqAuthTightCompLen, pqAuthTightExprLen, Expr.v0, Expr.v1]
          rw [hopL1, hopL2]; omega
      | _ => exact hQKi _ e
    · exact hQKi _ e
    · exact hQKi _ e
    · cases u
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩
      · dsimp only [canonAuTruncQuery, Comp.size, Expr.size, Expr.v0, Expr.v1,
          pqAtomicOps, atomicPureOps, AtomicPureOp.opSize]
        rw [hb32]; simp only [List.length_nil]; omega
      · dsimp only [canonAuTruncQuery, compNodes, exprNodes, Expr.v0, Expr.v1]
        omega
      · dsimp only [canonAuTruncQuery, pqAuthTightCompLen, pqAuthTightExprLen, Expr.v0, Expr.v1]
        rw [hopL1, hopL2]; omega
  exact ⟨compSamps_mapQueryComp _ (fun g e => (hQ g e).1) c,
    compQueries_mapQueryComp _ (fun g e => (hQ g e).2.1) c,
    size_mapQueryComp_add _ (fun g e => (hQ g e).2.2.1) c,
    compNodes_mapQueryComp_add _ (fun g e => (hQ g e).2.2.2.1) c,
    pqAuthTightCompLen_mapQueryComp_add _ (fun g e => (hQ g e).2.2.2.2) c⟩

private theorem phase_le_trunc_qc {w L0 S0 Q0 N0 : ℕ} (Lcap : ℕ)
    (hw : 64 ≤ w) (hw0 : 0 < w)
    (qc : QueryCode (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)))
    (hqL : QueryL 1145 qc) (hqR : QueryR 3 qc)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c0 : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (hPB : authPhaseB L0 S0 Q0 c0 = true)
    (hNB : compNB N0 c0 = true)
    (hLcap : L0 + 900 * Q0 ≤ Lcap) (hRcap : 7 * (N0 + 40 * Q0) ≤ 2000000) :
    let f : SampFn pqAuthSigAndDdhIface := pqBaseSampFn w hw0
    let EC := asmExtCodeC (atomicSampCodeR w hw0 rfl) qc concreteCompMapCfmCode
    compLen (pqAuthEMF w) EC (reSampC f (canonAuTruncC tightWidths c0)) ≤ Lcap ∧
      compReq (pqAuthEMF w) EC (reSampC f (canonAuTruncC tightWidths c0)) ≤ 2000000 := by
  intro f EC
  obtain ⟨pL, _, pQ⟩ := of_authPhaseB hPB
  have mN := compNodes_le_of_nb hNB
  obtain ⟨_, _, _, hN, hT⟩ := canonKiTruncC_auth_stats tightWidths c0
  have cL := compLen_asmExtCodeC_le hw hw0 f rfl qc hqL (reSampC f (canonAuTruncC tightWidths c0))
  have cR := compReq_asmExtCodeC_le_7_nodes hw hw0 f rfl qc hqR
    (reSampC f (canonAuTruncC tightWidths c0))
  simp only [pqAuthTightCompLen_reSampC] at cL
  simp only [compNodes_reSampC] at cR
  have h1 : pqAuthTightCompLen (canonAuTruncC tightWidths c0) ≤ L0 + 900 * Q0 :=
    le_trans hT (Nat.add_le_add pL (Nat.mul_le_mul_left _ pQ))
  have h2 : compNodes (canonAuTruncC tightWidths c0) ≤ N0 + 40 * Q0 :=
    le_trans hN (Nat.add_le_add mN (Nat.mul_le_mul_left _ pQ))
  dsimp only [EC]
  exact ⟨by omega, by omega⟩

private theorem generic_trunc_res1_desc_30 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    {S : Setup} {b : QueryBudget} (hB : bits (stepCostBudget S b) ≤ 408)
    {N w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (hNw : N < 2 ^ w) (hwc : wordCap w ≤ N)
    (qc : QueryCode (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)))
    (hqW : QueryW N qc) (hqL : QueryL 1145 qc) (hqR : QueryR 3 qc)
    (P0 : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List ℕ) (hrc : RedCodeSmall22 12000 776 rc)
    {L1 S1 Q1 N1 L2 S2 Q2 N2 L3 S3 Q3 N3 : ℕ}
    (pb1 : authPhaseB L1 S1 Q1 P0.init = true)
    (pb2 : authPhaseB L2 S2 Q2 P0.handle = true)
    (pb3 : authPhaseB L3 S3 Q3 P0.finish = true)
    (nb1 : compNB N1 P0.init = true)
    (nb2 : compNB N2 P0.handle = true)
    (nb3 : compNB N3 P0.finish = true)
    (hSz0 : P0.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) + 100)
    (hc1 : L1 + 900 * Q1 ≤ 4150000) (hr1 : 7 * (N1 + 40 * Q1) ≤ 2000000)
    (hc2 : L2 + 900 * Q2 ≤ 4150000) (hr2 : 7 * (N2 + 40 * Q2) ≤ 2000000)
    (hc3 : L3 + 900 * Q3 ≤ 4150000) (hr3 : 7 * (N3 + 40 * Q3) ≤ 2000000)
    (hTotL : (L1 + L2 + L3) + 900 * (Q1 + Q2 + Q3) ≤ 3000000)
    (hTotS : S1 + S2 + S3 ≤ 500) (hTotQ : Q1 + Q2 + Q3 ≤ 800)
    (_hTotSz : 45 * (Q1 + Q2 + Q3) + 100 ≤ 200000) :
    let f : SampFn pqAuthSigAndDdhIface := pqBaseSampFn w hw0
    let R := reSampR f (canonAuTruncR tightWidths P0)
    let EC := asmExtCodeC (atomicSampCodeR w hw0 rfl) qc concreteCompMapCfmCode
    (withKindFuels (compileRedB 35 w (pqAuthEMF w) EC R rc) ks).descBits ≤ 2 ^ 30 ∧
      256 * (withKindFuels (compileRedB 35 w (pqAuthEMF w) EC R rc) ks).descBits ≤ 2 ^ 38 := by
  intro f R EC
  obtain ⟨s1, q1, sz1, _, t1⟩ := canonKiTruncC_auth_stats tightWidths P0.init
  obtain ⟨s2, q2, sz2, _, t2⟩ := canonKiTruncC_auth_stats tightWidths P0.handle
  obtain ⟨s3, q3, sz3, _, t3⟩ := canonKiTruncC_auth_stats tightWidths P0.finish
  obtain ⟨pl1, pr1⟩ := phase_le_trunc_qc 4150000 hw hw0 qc hqL hqR P0.init pb1 nb1 hc1 hr1
  obtain ⟨pl2, pr2⟩ := phase_le_trunc_qc 4150000 hw hw0 qc hqL hqR P0.handle pb2 nb2 hc2 hr2
  obtain ⟨pl3, pr3⟩ := phase_le_trunc_qc 4150000 hw hw0 qc hqL hqR P0.finish pb3 nb3 hc3 hr3
  have hShift : RedCodeShiftOK (pqAuthEMF w) EC R (2 ^ 22) 12000 776 rc :=
    ⟨hrc.init.toShiftOK le_rfl pl1 pr1,
     hrc.step.toShiftOK le_rfl pl2 pr2,
     hrc.fin.toShiftOK le_rfl pl3 pr3⟩
  obtain ⟨p1L, p1S, p1Q⟩ := of_authPhaseB pb1
  obtain ⟨p2L, p2S, p2Q⟩ := of_authPhaseB pb2
  obtain ⟨p3L, p3S, p3Q⟩ := of_authPhaseB pb3
  have hSzMax : P0.size ≤ 2 ^ 24 + 2 ^ 12 * 408 + 100 := by
    unfold reductionSizeBudget at hSz0; omega
  have mL1 : 900 * compQueries P0.init ≤ 900 * Q1 := Nat.mul_le_mul_left _ p1Q
  have mL2 : 900 * compQueries P0.handle ≤ 900 * Q2 := Nat.mul_le_mul_left _ p2Q
  have mL3 : 900 * compQueries P0.finish ≤ 900 * Q3 := Nat.mul_le_mul_left _ p3Q
  have mZ1 : 45 * compQueries P0.init ≤ 45 * Q1 := Nat.mul_le_mul_left _ p1Q
  have mZ2 : 45 * compQueries P0.handle ≤ 45 * Q2 := Nat.mul_le_mul_left _ p2Q
  have mZ3 : 45 * compQueries P0.finish ≤ 45 * Q3 := Nat.mul_le_mul_left _ p3Q
  have hLen : pqAuthTightRed1Len R ≤ 3000000 := by
    dsimp only [R, canonAuTruncR, mapQueryRed, pqAuthTightRed1Len, reSampR]
    simp only [pqAuthTightCompLen_reSampC]
    change pqAuthTightCompLen (canonAuTruncC tightWidths P0.init) +
      pqAuthTightCompLen (canonAuTruncC tightWidths P0.handle) +
      pqAuthTightCompLen (canonAuTruncC tightWidths P0.finish) ≤ 3000000
    omega
  have hSmp : redSamps1 R ≤ 500 := by
    dsimp only [R, canonAuTruncR, mapQueryRed, redSamps1, reSampR]
    simp only [compSamps_reSampC]
    change compSamps (canonAuTruncC tightWidths P0.init) +
      compSamps (canonAuTruncC tightWidths P0.handle) +
      compSamps (canonAuTruncC tightWidths P0.finish) ≤ 500
    omega
  have hQry : redQueries1 R ≤ 800 := by
    dsimp only [R, canonAuTruncR, mapQueryRed, redQueries1, reSampR]
    simp only [compQueries_reSampC]
    change compQueries (canonAuTruncC tightWidths P0.init) +
      compQueries (canonAuTruncC tightWidths P0.handle) +
      compQueries (canonAuTruncC tightWidths P0.finish) ≤ 800
    omega
  have hSz : R.size ≤ 2 ^ 24 + 2 ^ 12 * 408 + 200000 := by
    dsimp only [R]; rw [size_reSampR]
    unfold CostedReduction.size at hSzMax ⊢
    dsimp only [canonAuTruncR, mapQueryRed]
    change (canonAuTruncC tightWidths P0.init).size +
      (canonAuTruncC tightWidths P0.handle).size +
      (canonAuTruncC tightWidths P0.finish).size ≤ _
    omega
  have hNN := two_pow_22_le_of_wordCap hw hwc
  have hD := res1_descBits_le_asmExtCodeC_tight (N₀ := 2 ^ 22) 35 hw hw192 hw0 (by decide)
    (by omega) hNN hNw hwc f rfl qc hqW hqL R rc ks hShift
  have hnfb0 : 44 + natFieldBits (2 ^ 22) ≤ 92 := by
    have := natFieldBits_two_pow_22_le; omega
  have hnfb85 : 85 + natFieldBits (2 ^ 22) ≤ 133 := by
    have := natFieldBits_two_pow_22_le; omega
  have hnfb : natFieldBits (2 ^ 22 + 12000 + 1) ≤ 48 :=
    natFieldBits_le_of_lt_two_pow (k := 23) (by omega)
  have hcPM : (12000 + 1) * (44 + natFieldBits (2 ^ 22)) ≤ 12001 * 92 :=
    Nat.mul_le_mul le_rfl hnfb0
  have hLM : pqAuthTightRed1Len R * (85 + natFieldBits (2 ^ 22)) ≤ 3000000 * 133 :=
    Nat.mul_le_mul hLen hnfb85
  have hSM : redSamps1 R * (47 * 386) ≤ 500 * (47 * 386) := Nat.mul_le_mul_right _ hSmp
  have hQM : redQueries1 R * (1145 * 386) ≤ 800 * (1145 * 386) := Nat.mul_le_mul_right _ hQry
  have h30 : (withKindFuels (compileRedB 35 w (pqAuthEMF w) EC R rc) ks).descBits ≤ 2 ^ 30 := by
    have hnum : 3 * (12 + 48 + 12001 * 92 + 776) + 3000000 * 133 +
        4 * (2 ^ 24 + 2 ^ 12 * 408 + 200000) +
        500 * (47 * 386) + 800 * (1145 * 386) ≤ 2 ^ 30 := by decide
    dsimp only [EC]
    omega
  have h38 : 256 * (2 ^ 30 : ℕ) = 2 ^ 38 := by decide
  exact ⟨h30, by omega⟩

private theorem authPqMFRedsTOf_truncArm_desc_le_38 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {Cd : GameCodec pqAtomicSig (authSpec S)} {rIn out : Ty pqAtomicSig}
    (Pbase : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) Cd rIn .unit .bool out)
    (rc : RedCode) (ks : List ℕ)
    {L1 S1 Q1 N1 L2 S2 Q2 N2 L3 S3 Q3 N3 : ℕ}
    (hPB1 : authPhaseB L1 S1 Q1 Pbase.init = true)
    (hPB2 : authPhaseB L2 S2 Q2 Pbase.handle = true)
    (hPB3 : authPhaseB L3 S3 Q3 Pbase.finish = true)
    (hNB1 : compNB N1 Pbase.init = true)
    (hNB2 : compNB N2 Pbase.handle = true)
    (hNB3 : compNB N3 Pbase.finish = true)
    (hSz : (clampIn1 Pbase).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) + 100)
    (hc1 : L1 + PqCanonClampIn.clampExprTightLen 6 rIn + 6 + 900 * Q1 ≤ 4150000)
    (hr1 : 7 * (N1 + clampExprSize 1 rIn + 2 + 40 * Q1) ≤ 2000000)
    (hc2 : L2 + 900 * Q2 ≤ 4150000) (hr2 : 7 * (N2 + 40 * Q2) ≤ 2000000)
    (hc3 : L3 + 900 * Q3 ≤ 4150000) (hr3 : 7 * (N3 + 40 * Q3) ≤ 2000000)
    (hTotL : (L1 + PqCanonClampIn.clampExprTightLen 6 rIn + 6 + L2 + L3) + 900 * (Q1 + Q2 + Q3) ≤ 3000000)
    (hTotS : S1 + S2 + S3 ≤ 500) (hTotQ : Q1 + Q2 + Q3 ≤ 800)
    (hTotSz : 45 * (Q1 + Q2 + Q3) + 100 ≤ 200000)
    (hRc : wordsFor w (authNIO n) + 2 ≤ 2 ^ 192 →
      wordsFor w (authNIO n) + 2 + 3 + 2000000 ≤ 2 ^ 192 →
      compLen (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by have := hs.1.1; omega) authAnsCap)
        (reSampC (pqBaseSampFn w (by have := hs.1.1; omega)) (canonAuTruncC tightWidths (clampIn1 Pbase).init)) ≤ 4150000 →
      compLen (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by have := hs.1.1; omega) authAnsCap)
        (reSampC (pqBaseSampFn w (by have := hs.1.1; omega)) (canonAuTruncC tightWidths (clampIn1 Pbase).handle)) ≤ 4150000 →
      compLen (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by have := hs.1.1; omega) authAnsCap)
        (reSampC (pqBaseSampFn w (by have := hs.1.1; omega)) (canonAuTruncC tightWidths (clampIn1 Pbase).finish)) ≤ 4150000 →
      RedCodeSmall22 12000 776 rc) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let R := withKindFuels (compileRedB 35 w (pqAuthEMF w)
      (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
      (reSampR (pqBaseSampFn w hw0) (canonAuTruncR tightWidths (clampIn1 Pbase))) rc) ks
    R.descBits ≤ 2 ^ 30 ∧ 256 * R.descBits ≤ 2 ^ 38 := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  have hw192 : w ≤ 192 := hs.1.2
  have hwc22 := two_pow_22_le_of_wordCap hs.1.1 (le_rfl : wordCap w ≤ wordCap w)
  have hcapW : ∀ g, auAuthSigDdhCapG authAnsCap g ≤ wordCap w := fun g =>
    le_trans (auAuthSigDdhCapG_le (by decide) g) (fits_of_le_two_pow_24 hs.1.1 (by decide)).2
  let qc := nativeQueryCodeG (querySerReSamp (pqAuthSigDdhQuerySer hw0) (pqBaseSampFn w hw0)) hw0
    (auAuthSigDdhCapG authAnsCap)
  have hqL := queryLG (querySerReSamp (pqAuthSigDdhQuerySer hw0) (pqBaseSampFn w hw0)) hw0
    (auAuthSigDdhCapG authAnsCap)
  have hqR := queryRG (querySerReSamp (pqAuthSigDdhQuerySer hw0) (pqBaseSampFn w hw0)) hw0
    (auAuthSigDdhCapG authAnsCap)
  let P0 := clampIn1 Pbase
  obtain ⟨l1, _⟩ := phase_le_trunc_qc 4150000 hs.1.1 hw0 qc hqL hqR P0.init
    (authPhaseB_clampPhase1 hPB1) (compNB_clampPhase1 hNB1) hc1 hr1
  obtain ⟨l2, _⟩ := phase_le_trunc_qc 4150000 hs.1.1 hw0 qc hqL hqR P0.handle hPB2 hNB2 hc2 hr2
  obtain ⟨l3, _⟩ := phase_le_trunc_qc 4150000 hs.1.1 hw0 qc hqL hqR P0.finish hPB3 hNB3 hc3 hr3
  exact generic_trunc_res1_desc_30 (bits_stepCostBudget_le_408_of_unboundedAuthSide hs)
    hs.1.1 hs.1.2 hw0 (wordCap_lt_two_pow_w hs.1.1) le_rfl qc
    (queryWG _ hw0 (by omega) (by omega) hcapW)
    hqL hqR P0 rc ks (hRc hFB hHB l1 l2 l3)
    (authPhaseB_clampPhase1 hPB1) hPB2 hPB3 (compNB_clampPhase1 hNB1) hNB2 hNB3 hSz
    hc1 hr1 hc2 hr2 hc3 hr3 hTotL hTotS hTotQ hTotSz

/-- Tight `descBits ≤ 2 ^ 30 ∧ 256 * descBits ≤ 2 ^ 38` for `authPqMFRedsTOf.sig`. -/
theorem authPqMFRedsTOf_sig_desc_le_38 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    (authPqMFRedsTOf S b hs.1.1 n F).sig.descBits ≤ 2 ^ 30 ∧
      256 * (authPqMFRedsTOf S b hs.1.1 n F).sig.descBits ≤ 2 ^ 38 := by
  dsimp only [authPqMFRedsTOf, canonAuTSigR]
  exact authPqMFRedsTOf_truncArm_desc_le_38 hs (a1s2KindProgH S b)
    (canonAuTSigNatRCG S b hs.1.1 n F) F.sigKs
    (a1s2H_init_pb S b) (a1s2H_handle_pb S b) (a1s2H_finish_pb S b)
    (a1s2H_init_nb S b) (a1s2H_handle_nb S b) (a1s2H_finish_nb S b)
    (by have h0 := size_clampIn1_le (a1s2KindProgH S b); have h1 := a1s2KindProgH_size_le S b
        dsimp only [clampExprSize] at h0; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (fun hFB hHB l1 l2 l3 =>
      ⟨natInitPC_small22 hs.1.1 hs.1.2 (by have := hs.1.1; omega) _ _ _ _ _ _ _ 3 hFB hHB l1
          (by decide) (pbPqLay 32) (layW_pb (by have := hs.1.1; omega) 32) rfl (by decide)
          (by rw [pbPqLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
       auth_handlePC_small22 hs.1.1 hs.1.2 (by have := hs.1.1; omega) _ _ _ _ _ _ 3 hFB l2
          (by decide) (layW_authQ hs.1.1),
       natFinishPC_small22 hs.1.1 hs.1.2 (by have := hs.1.1; omega) _ _ _ _ _ _ 3 hFB l3
          (by decide) boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
          (pbPairSer w 1569 64 []) (by rw [pbPairSer_root_len]; decide) (sp_pbPairSer 1569 64 [])⟩)

/-- Tight `descBits ≤ 2 ^ 30 ∧ 256 * descBits ≤ 2 ^ 38` for `authPqMFRedsTOf.gdh`. -/
theorem authPqMFRedsTOf_gdh_desc_le_38 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    (authPqMFRedsTOf S b hs.1.1 n F).gdh.descBits ≤ 2 ^ 30 ∧
      256 * (authPqMFRedsTOf S b hs.1.1 n F).gdh.descBits ≤ 2 ^ 38 := by
  dsimp only [authPqMFRedsTOf, canonAuTGdhR]
  exact authPqMFRedsTOf_truncArm_desc_le_38 hs (a1g2KindProgH S b)
    (canonAuTGdhNatRCG S b hs.1.1 n F) F.gdhKs
    (a1g2H_init_pb S b) (a1g2H_handle_pb S b) (a1g2H_finish_pb S b)
    (a1g2H_init_nb S b) (a1g2H_handle_nb S b) (a1g2H_finish_nb S b)
    (by have h0 := size_clampIn1_le (a1g2KindProgH S b); have h1 := a1g2KindProgH_size_le S b
        dsimp only [clampExprSize] at h0; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (fun hFB hHB l1 l2 l3 =>
      ⟨natInitPC_small22 hs.1.1 hs.1.2 (by have := hs.1.1; omega) _ _ _ _ _ _ _ 3 hFB hHB l1
          (by decide) (pbPairLay 32 32) (layW_pbPair (by have := hs.1.1; omega) 32 32) rfl (by decide)
          (by rw [pbPairLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
       auth_handlePC_small22 hs.1.1 hs.1.2 (by have := hs.1.1; omega) _ _ _ _ _ _ 3 hFB l2
          (by decide) (layW_authQ hs.1.1),
       natFinishPC_small22 hs.1.1 hs.1.2 (by have := hs.1.1; omega) _ _ _ _ _ _ 3 hFB l3
          (by decide) boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
          (pbSer w 32 []) (by rw [pbSer_len]; decide) (sp_pbSer 32 [])⟩)

/-! ## 3. `AuthCanonKernelSimGT` & `AuthCompileSimHolesPqMFT` → `AuthAdvLinkSpqr` -/

/-- Per-tag `AnsPred`-parameterized `Auth` kernel simulation bundle with **only** `sig` and `gdh`
re-pointed to `canonAuTruncR` (leaving `shcr`, `ck`, `msgk`, `cpa`, and `int` identical to
`AuthCanonKernelSimAns`). -/
structure AuthCanonKernelSimAnsT (S : Setup) (b : QueryBudget) (w n B_msg B_pt B_ct : ℕ)
    (hw : 0 < w) (AnsPrim : AnsPred pqAuthPrimIface) (AnsSigDdh : AnsPred pqAuthSigAndDdhIface)
    (AnsMk : AnsPred pqPrfMkIface) (AnsHm : AnsPred pqPrfHmacIface)
    (R : AuthReds) (A : BoundedAdv (AuthAdversary S) b) : Prop where
  sig_kernel :
    ∀ pk : Bytes, SigInHonest pk →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw) AnsSigDdh
        (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b)))
        (sigWire (authGame S)) R.sig w b.q_total A.1.run pk
  sig_dom :
    ∀ pk : Bytes, SigInHonest pk →
      CanonDom1 (pqBaseSampFn w hw) AnsSigDdh (AuthSigDdhDomShort B_msg B_pt B_ct)
        (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b))) A.1.run pk
  shcr_kernel :
    ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) → ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) AnsPrim
        (AuthDomShort B_msg B_pt B_ct)
        (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) (shcrYOK P)
        (shcrWire (authGame S)) R.shcr w b.q_total A.1.run (pk, sk)
  gdh_kernel :
    ∀ U V : Bytes, GdhInHonest (U, V) →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw) AnsSigDdh
        (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b)))
        (gdhWire (authGame S)) R.gdh w b.q_total A.1.run (U, V)
  gdh_dom :
    ∀ U V : Bytes, GdhInHonest (U, V) →
      CanonDom1 (pqBaseSampFn w hw) AnsSigDdh (AuthSigDdhDomShort B_msg B_pt B_ct)
        (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b))) A.1.run (U, V)
  ck_kernel :
    ∀ a c : Bytes, CkInHonest (a, c) →
      KernelSim1 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) AnsPrim
        (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b)))
        (ckWire (authGame S)) R.ck w b.q_total A.1.run (a, c)
  ck_dom :
    ∀ a c : Bytes, CkInHonest (a, c) →
      CanonDom1 (pqBaseSampFn w hw) AnsPrim (AuthDomShort B_msg B_pt B_ct)
        (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))) A.1.run (a, c)
  mk_kernel :
    KernelSim1 (pqPrfMkWireSecW tightWidths) (pqBaseSampFn w hw) AnsMk
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b))
      (mkWire (authGame S)) R.msgk w b.q_total A.1.run ()
  mk_dom :
    CanonDom1 (pqBaseSampFn w hw) AnsMk (AuthMkDomShort B_msg B_pt B_ct)
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)) A.1.run ()
  cpa_kernel :
    KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) AnsPrim
      (AuthDomShort B_msg B_pt B_ct)
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) R.cpa w b.q_total A.1.run ()
  int_kernel :
    KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w hw) AnsHm
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
      (intWire (authGame S)) R.int w b.q_total A.1.run ()
  int_dom :
    CanonDom1 (pqBaseSampFn w hw) AnsHm (AuthHmDomShort B_msg B_pt B_ct)
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) A.1.run ()

/-- Per-tag RES-compatible `Auth` kernel simulation contract (`AuthCanonKernelSimGT`) with `sig`
and `gdh` against `canonAuTruncR` (parallel to `PqCanonSimHoles.AuthCanonKernelSimG`). -/
abbrev AuthCanonKernelSimGT (S : Setup) (b : QueryBudget)
    (w n nAns B_msg B_pt B_ct : ℕ) (hw : 0 < w) (R : AuthReds)
    (A : BoundedAdv (AuthAdversary S) b) : Prop :=
  AuthCanonKernelSimAnsT S b w n B_msg B_pt B_ct hw
    (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG nAns))
    (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG nAns))
    (nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG nAns))
    (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG nAns)) R A

/-- Compiled 7-arm `Auth` simulation package over `authPqMFRedsTOf S b hw n F` (swapping only
`sig_sim` and `gdh_sim` to `canonAuTruncR` + `canonAuT{Sig,Gdh}NatRCG`, keeping `shcr_sim`,
`ck_sim`, `mk_sim`, `cpa_sim`, and `int_sim` identical to `AuthCompileSimHolesPqMF`). -/
structure AuthCompileSimHolesPqMFT (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : AuthNatFuels) (A : BoundedAdv (AuthAdversary S) b) where
  sig_sim : ∀ pk : Bytes, SigInHonest pk →
    CompiledSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b))) (sigWire (authGame S))
      (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
      (canonAuTSigNatRCG S b hw n F) F.sigKs w b.q_total A.1.run pk
  shcr_sim : ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
    CompiledSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) (shcrYOK P)
      (shcrWire (authGame S))
      (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
      (canonAuShcrNatRC2 S b hw n F) F.shcrKsPre F.shcrKsPost w b.q_total A.1.run (pk, sk)
  gdh_sim : ∀ U V : Bytes, GdhInHonest (U, V) →
    CompiledSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b))) (gdhWire (authGame S))
      (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
      (canonAuTGdhNatRCG S b hw n F) F.gdhKs w b.q_total A.1.run (U, V)
  ck_sim : ∀ a0 c0 : Bytes, CkInHonest (a0, c0) →
    CompiledSim1 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))) (ckWire (authGame S))
      (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
      (canonAuCkNatRC S b hw n F) F.ckKs w b.q_total A.1.run (a0, c0)
  mk_sim :
    CompiledSim1 (pqPrfMkWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap))
      (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)) (mkWire (authGame S))
      (pqAuthEMF w) (pqECNatPrfMkG w (by omega) authAnsCap)
      (canonAuMkNatRC S b hw n F) F.mkKs w b.q_total A.1.run ()
  cpa_sim :
    CompiledSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
      (canonAuCpaNatRC2 S b hw n F) F.cpaKsPre F.cpaKsPost w b.q_total A.1.run ()
  int_sim :
    CompiledSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) (intWire (authGame S))
      (pqAuthEMF w) (pqECNatPrfHmacG w (by omega) authAnsCap)
      (canonAuHmNatRC S b hw n F) F.intKs w b.q_total A.1.run ()

private theorem runEqD_wire_trunc1 {ιG ιW : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso.WireSec W
      (PrimBaseSpec + sigAndDdhSpec) pqAuthSigAndDdhIface)
    {br : _root_.MainSecurity.TargetWireBridge W (PrimBaseSpec + sigAndDdhSpec)}
    (hB : Computational.Proofs.WordRAM.Form1.Pqxdh.Link.WireCompat B br)
    (f : SampFn pqAuthSigAndDdhIface)
    (hf : ∀ s x, f s x =ᵈ pqAuthSigAndDdhIface.smp.samp s x)
    (Ans : AnsPred pqAuthSigAndDdhIface)
    (Q : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd0 : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn .unit .bool out)
    (hQ0 : RedQueriesIn (AuthSigDdhTagInRange tightWidths) Rd0)
    (wire : _root_.MainSecurity.TransducerWireSpec G W (PrimBaseSpec + sigAndDdhSpec)
      rIn.denote Unit Bool out.denote)
    (hw_br : wire.bridge = br)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim1 B f Ans (canonAuTruncR tightWidths Rd0) wire R w qFuel oa x)
    (hQW : CanonDom1 f Ans Q (canonAuTruncR tightWidths Rd0) oa x) :
    RunEqD
      (fun σ chal s =>
        (CoinUnif (fun m => (reSampI pqAuthSigAndDdhIface f).fwdU m) chal ∧
          ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge (reSampI pqAuthSigAndDdhIface f))
            (fun g x' y => Q g x' → Ans g x' y) Inv ∧ Inv s) ∧
        AuDeclGood σ chal s)
      (R.eval w RAMMacros.none wire (fun _ => oa) x qFuel)
      (Rd0.eval (fun _ => oa) x) := by
  let Good₁ : ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun σ chal s =>
    (CoinUnif (fun m => (reSampI pqAuthSigAndDdhIface f).fwdU m) chal ∧
      ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge (reSampI pqAuthSigAndDdhIface f))
        (fun g x' y => Q g x' → Ans g x' y) Inv ∧ Inv s) ∧
    AuDeclGood σ chal s
  have hWire : RunEqD Good₁
      (R.eval w RAMMacros.none wire (fun _ => oa) x qFuel)
      ((reSampR f (canonAuTruncR tightWidths Rd0)).eval (fun _ => oa) x) :=
    runEqD_wire_of_kernelSim1_q B hB f Ans Q (canonAuTruncR tightWidths Rd0) wire hw_br
      R w qFuel oa x hSim hQW.out (fun _ _ _ hg => hg.1.2)
  have hTr : RunEqD Good₁
      ((reSampR f (canonAuTruncR tightWidths Rd0)).eval (fun _ => oa) x)
      ((reSampR f Rd0).eval (fun _ => oa) x) :=
    reSampR_canonAuTruncR_runEqD tightWidths f Rd0 hQ0 (fun _ => oa) x (fun _ _ _ hg => hg.2)
  have hSamp : RunEqD Good₁
      ((reSampR f Rd0).eval (fun _ => oa) x)
      (Rd0.eval (fun _ => oa) x) :=
    runEqD_reSampR f hf Rd0 oa x (fun _ _ _ hg => hg.1.1)
  exact hWire.trans (hTr.trans hSamp)

/-- Per-`P` `w`-free `Auth` advantage equalities from `AuthCanonKernelSimAnsT` (parallel to
`KernelSimCompile.authAdvLinkAtP_of_canonKernelSimAns`, routing `sig` and `gdh` through
`DeclGood` + `reSampR_canonAuTruncR_runEqD`). -/
theorem authAdvLinkAtP_of_canonKernelSimAnsT {S : Setup} {b : QueryBudget}
    {w n nAns B_msg B_st B_pt B_ct : ℕ} (hw : 0 < w) (h17 : 2 ^ 17 ≤ nAns)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {AnsPrim : AnsPred pqAuthPrimIface} {AnsSigDdh : AnsPred pqAuthSigAndDdhIface}
    {AnsMk : AnsPred pqPrfMkIface} {AnsHm : AnsPred pqPrfHmacIface}
    (hPrim : ∀ g x y,
      (@BitCodec.encode _ ((pqAuthPrimIface.cod g).wordCodec 1) y).length ≤ auBg1 nAns g →
      AnsPrim g x y)
    (hSigDdh : ∀ g x y,
      (@BitCodec.encode _ ((pqAuthSigAndDdhIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 nAns t | .inr c => authSigDdhBg 1 (2 ^ 17) (.inr c)) →
      AnsSigDdh g x y)
    (hMk : ∀ g x y,
      (@BitCodec.encode _ ((pqPrfMkIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 nAns t | .inr s => authChalBg 1 (2 ^ 17) (.inr s)) →
      AnsMk g x y)
    (hHm : ∀ g x y,
      (@BitCodec.encode _ ((pqPrfHmacIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 nAns t | .inr m => authChalBg 1 (2 ^ 17) (.inr m)) →
      AnsHm g x y)
    {R : AuthReds} {A : BoundedAdv (AuthAdversary S) b} (hFit : AllGameQueriesFit n A.1.run)
    (hSim : AuthCanonKernelSimAnsT S b w n B_msg B_pt B_ct hw AnsPrim AnsSigDdh AnsMk AnsHm R A)
    (hPrimSG : AuthSigGdhHPrimCap S b A)
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded2 P B_msg B_st)
    (hElimPC : AuthPrfCpaHElim S P b A) :
    let RD : Auth1KeyReductionFamily S := (auth1KeyKindDslFamily S).R.eval
    GapSigEufCma P P.isValidDhTriple (R.sigAdv S b w A) =
        GapSigEufCma P P.isValidDhTriple (RD.sig b A) ∧
      KemShCr P (R.shcrAdv S b w A) = KemShCr P (RD.shcr b A) ∧
      GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhAdv S b w A) =
        GapDhWithSign P P.isValidDhTriple P.pow8 (RD.gdh b A) ∧
      PrfChainKey P (R.ckAdv S b w A) = PrfChainKey P (RD.ck b A) ∧
      PrfMsgKeys P (R.mkAdv S b w A) = PrfMsgKeys P (RD.mk b A) ∧
      AeadIndCpa P (R.cpaAdv S b w A) = AeadIndCpa P (RD.cpa b A) ∧
      PrfHmac P (R.intAdv S b w A) = PrfHmac P (RD.int b A) :=
  authAdvLinkAtP_core hw hFit hPrimSG hP hElimPC
    (authAns_primDef h17 hPrim) (authAns_primImp hP hSpqr h17 hB_spqr hB_pt hB_ct hPrim)
    (fun pk hpkLen => clampIn1_eval _ _ (clampFixedBounded_sig hpkLen) ▸
      runEqD_wire_trunc1 (pqAuthSigDdhWireSecW tightWidths)
        (pqAuthSigDdhW_bridgeCompat tightWidths) (pqBaseSampFn w hw) (pqBaseSampFn_deq w hw)
        AnsSigDdh (AuthSigDdhDomShort B_msg B_pt B_ct)
        (clampIn1 (a1s2KindProgH S b)) (redQueriesIn_clampIn1 _ _ (a1s2H_inRange S b))
        (sigWire (authGame S)) rfl R.sig w b.q_total A.1.run pk
        (hSim.sig_kernel pk hpkLen) (hSim.sig_dom pk hpkLen))
    (fun sk => ⟨⟨coinUnif_capChalS_primL _ _ sigCap_coin_false' _
        (coinUnif_sigReal P P.isValidDhTriple sk),
      fun _ => True, authAns_sigReal hP hSpqr P.isValidDhTriple sk h17 hB_spqr hB_pt hB_ct hSigDdh _,
      trivial⟩,
      auDeclGood_capChalS_sigReal hP sk _ (fun j _ => by fin_cases j <;> rfl)
        (fun j _ _ _ => by fin_cases j <;> rfl) _⟩)
    (fun U V hUVLen => clampIn1_eval _ _ (clampFixedBounded_gdh (uv := (U, V)) hUVLen) ▸
      runEqD_wire_trunc1 (pqAuthSigDdhWireSecW tightWidths)
        (pqAuthSigDdhW_bridgeCompat tightWidths) (pqBaseSampFn w hw) (pqBaseSampFn_deq w hw)
        AnsSigDdh (AuthSigDdhDomShort B_msg B_pt B_ct)
        (clampIn1 (a1g2KindProgH S b)) (redQueriesIn_clampIn1 _ _ (a1g2H_inRange S b))
        (gdhWire (authGame S)) rfl R.gdh w b.q_total A.1.run (U, V)
        (hSim.gdh_kernel U V hUVLen) (hSim.gdh_dom U V hUVLen))
    (fun sc => ⟨⟨coinUnif_capChalS_primL _ _ gdhCap_coin_false' _
        (coinUnif_gdhReal P P.isValidDhTriple sc),
      fun _ => True, authAns_gdhReal hP hSpqr P.isValidDhTriple sc h17 hB_spqr hB_pt hB_ct hSigDdh _,
      trivial⟩,
      auDeclGood_capChalS_gdhReal hP sc _ (fun j _ => by fin_cases j <;> rfl)
        (fun j _ _ _ => by fin_cases j <;> rfl) _⟩)
    (fun c mkSeed _ ps => authAns_mkReal hP hSpqr c mkSeed h17 hB_spqr hB_pt hB_ct hMk ps)
    (fun c key _ ps => authAns_intReal hP hSpqr c key h17 hB_spqr hB_pt hB_ct hHm ps)
    (fun pk sk hkp => hSim.shcr_kernel pk sk hkp P hP)
    hSim.ck_kernel hSim.ck_dom hSim.mk_kernel hSim.mk_dom
    hSim.cpa_kernel hSim.int_kernel hSim.int_dom

/-- **Unconditional `AuthAdvLinkSpqr` directly from `AuthCanonKernelSimGT`** at `authAnsCap = 2 ^ 23`
and `(B_msg, B_pt, B_ct) = (2 ^ 17, 2 ^ 17, 2 ^ 17)`. -/
theorem authAdvLinkSpqr_of_canonKernelSimT {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hW : RAMWordWindow w) {R : AuthReds} {A : BoundedAdv (AuthAdversary S) b}
    (hFit : AllGameQueriesFit n A.1.run)
    (hSim : AuthCanonKernelSimGT S b w n authAnsCap (2 ^ 17) (2 ^ 17) (2 ^ 17)
      (by have := hW.1; omega) R A) :
    AuthAdvLinkSpqr S (auth1KeyKindDslFamily S).R.eval b w R A :=
  fun P hP hSpqr =>
    authAdvLinkAtP_of_canonKernelSimAnsT (B_st := 2 ^ 17 + 8192) (by have := hW.1; omega)
      (by decide : 2 ^ 17 ≤ authAnsCap)
      (by decide : 9 * ((2 ^ 17 + 8192) + 2 ^ 17) + 296 ≤ authAnsCap)
      (by decide : 9 * (2 ^ 17 + 24) + 2 ≤ authAnsCap)
      (by decide : 9 * 2 ^ 17 + 3 ≤ authAnsCap)
      (fun g _ y hy => le_trans
        (pqAuthPrimAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos g y hy)
        (auBg1_le_auPTagCapG authAnsCap g))
      (fun g _ y hy => le_trans
        (pqAuthSigDdhAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos g y hy)
        (by rcases g with t | (_ | ⟨⟩)
            · exact auBg1_le_auPTagCapG authAnsCap t
            · exact le_rfl
            · dsimp only [auAuthSigDdhCapG, authSigDdhBg]; decide))
      (fun g _ y hy => le_trans
        (pqPrfMkAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos g y hy)
        (by rcases g with t | _
            · exact auBg1_le_auPTagCapG authAnsCap t
            · exact le_rfl))
      (fun g _ y hy => le_trans
        (pqPrfHmacAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos g y hy)
        (by rcases g with t | _
            · exact auBg1_le_auPTagCapG authAnsCap t
            · exact le_rfl))
      hFit hSim (authSigGdhHPrimCap_proved S b A) hP
      (spqrOutBounded2_2pow17_of_linear hSpqr.1 hSpqr.2)
      (authPrfCpaHElim_proved S P b A)

/-! ## 4. Unchanged-Fuel `au_{sig, gdh}_fuels_okT` & `AuthCanonExecHypsT` → `Abstractδ` -/

private theorem authKindCounts_le_q_total (b : QueryBudget) :
    authKindCounts b 0 ≤ b.q_total ∧ authKindCounts b 1 ≤ b.q_total :=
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

/-- Per-query dynamic cost bound on `canonKiTruncQuery` across **all** `AuthSigDdhTagInRange` tags:
`58 ≤ 310` on `KiTruncTag` (`PTag`s + `sign`/`ddh`) and `310` on untouched `FirstMsgPTag`s, keeping
`mult = 35 * 310 = 10850` (`canonAuthNatFuels`) **100% unchanged**. -/
theorem pureEval?_canonAuTruncQuery (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (ρ : Env Γ) : (canonAuTruncQuery W g e).pureEval? ρ = none := by
  rcases g with (t | t) | (m | u)
  · cases t with
    | isCanonical => rfl
    | _ => exact pureEval?_canonKiTruncQuery W _ e ρ
  · exact pureEval?_canonKiTruncQuery W _ e ρ
  · exact pureEval?_canonKiTruncQuery W _ e ρ
  · cases u; rfl

theorem cost_canonKiTruncQuery_au {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (hg : AuthSigDdhTagInRange tightWidths g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) :
    (canonAuTruncQuery tightWidths g e).cost ≤ 310 * (Comp.query g e).cost := by
  have hb32 : bits 32 = 6 := by decide
  have hcLen : _root_.ReductionDsl.AtomicPureOp.cost 0 (.pbytesLen 32) ≤ 40 := by decide
  have hcLit : _root_.ReductionDsl.AtomicPureOp.cost 0 (.pbytesLit 32 []) ≤ 40 := by decide
  rcases g with (t | t) | (m | u)
  · have hki := le_trans (cost_canonKiTruncQuery_ki (Sum.inl (Sum.inl t)) hg e)
      (Nat.mul_le_mul_right _ (by decide : 58 ≤ 310))
    cases t with
    | isCanonical =>
      have hq1 : AuthPTag.qCost (Sum.inl .isCanonical) = 33 := rfl
      dsimp only [canonAuTruncQuery, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
        pqAtomicOps, atomicPureOps]
      rw [hq1, hb32]
      omega
    | _ => exact hki
  · exact canonAuSigDdhC_cost_le (Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inr t)) e) hg
  · exact le_trans (cost_canonKiTruncQuery_ki (Sum.inr (Sum.inl m)) hg e)
      (Nat.mul_le_mul_right _ (by decide))
  · cases u
    have hq2 : sigAndDdhOracle.qCost (Sum.inr ()) = 97 := rfl
    dsimp only [canonAuTruncQuery, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
      pqAtomicOps, atomicPureOps]
    rw [hq2, hb32]
    omega

/-- Worst-case `Comp.cost` bound `≤ 310 ×` for `canonAuTruncC` on `pqAuthSigAndDdhIface`. -/
theorem canonAuKiTruncC_cost_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (hc : QueriesIn (AuthSigDdhTagInRange tightWidths) c) :
    (canonAuTruncC tightWidths c).cost ≤ 310 * c.cost :=
  mapQueryComp_cost_le_mul (K := 310) (by decide)
    (fun g e => canonAuTruncQuery tightWidths g e)
    (fun g hg e => cost_canonKiTruncQuery_au g hg e) c hc

/-- Per-input `costAtS` bound `≤ 310 ×` for `canonAuTruncC` on `pqAuthSigAndDdhIface`. -/
theorem canonAuKiTruncC_costAtS_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (hc : QueriesIn (AuthSigDdhTagInRange tightWidths) c) (ρ : Env Γ) :
    costAtS (canonAuTruncC tightWidths c) ρ ≤ 310 * costAtS c ρ :=
  mapQueryComp_costAtS_le_mul (K := 310) (by decide)
    (fun g e => canonAuTruncQuery tightWidths g e)
    (fun g e ρ' => pureEval?_canonAuTruncQuery tightWidths g e ρ')
    (fun g hg e => cost_canonKiTruncQuery_au g hg e) c hc ρ

private theorem au_truncArm_costs (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    {Cd : GameCodec pqAtomicSig (authSpec S)} {rIn out : Ty pqAtomicSig}
    (P0 : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) Cd rIn .unit .bool out)
    (hT : RedQueriesIn (AuthSigDdhTagInRange tightWidths) P0)
    (hHdl0 : P0.handle.cost ≤ stepCostBudgetRAM S b)
    (hTot0 : P0.totalCost b.q_total ≤ stepCostBudgetRAM S b)
    (hct : clampTypeCost rIn ≤ 10000) {cFix : ℕ}
    (hFix0 : P0.init.cost + P0.finish.cost ≤ cFix) :
    let R0 := reSampR (pqBaseSampFn w hw0) (canonAuTruncR tightWidths (clampIn1 P0))
    35 * R0.handle.cost ≤ 12000 * stepCostBudgetRAM S b ∧
    35 * (R0.init.cost + b.q_total * R0.handle.cost + R0.finish.cost) ≤ 12000 * stepCostBudgetRAM S b ∧
    35 * (R0.init.cost + R0.finish.cost) ≤ 10850 * cFix + 200000000 := by
  have hFl := stepCostBudgetRAM_floor S b
  have hTc := redQueriesIn_clampIn1 _ _ hT
  have hi0 := cost_clampPhase1_le P0.init
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [reSampR]; rw [cost_reSampC]
    exact le_trans (Nat.mul_le_mul_left 35 (le_trans (canonAuKiTruncC_cost_le _ hT.handle)
      (Nat.mul_le_mul_left 310 hHdl0))) (by omega)
  · dsimp only [reSampR]; rw [cost_reSampC, cost_reSampC, cost_reSampC]
    have hi := canonAuKiTruncC_cost_le _ hTc.init
    have hh := canonAuKiTruncC_cost_le _ hT.handle
    have hf := canonAuKiTruncC_cost_le _ hT.finish
    have hm := Nat.mul_le_mul_left b.q_total hh
    rw [Nat.mul_left_comm] at hm
    have hs0 := totalCost1_sum_le P0 b.q_total
    dsimp only [canonAuTruncR, mapQueryRed, canonAuTruncC, clampIn1] at hi hh hf hm ⊢
    omega
  · dsimp only [reSampR]; rw [cost_reSampC, cost_reSampC]
    have hi := canonAuKiTruncC_cost_le _ hTc.init
    have hf := canonAuKiTruncC_cost_le _ hT.finish
    dsimp only [canonAuTruncR, mapQueryRed, canonAuTruncC, clampIn1] at hi hf ⊢
    omega

/-- Static fuel obligations (`tStep_le`, `total_le`, `kind_le`) for `authPqMFRedsTOf.sig`
(`canonAuTSigR`) at `canonAuthNatFuels` (`pqCanonKindListOffOn` on `sigKs`). -/
theorem au_sig_fuels_okT (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (N : AuthSplitNums) (hSp : ArmSplit1OK (a1s2KindProgH S b) (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.sig) :
    let R := (authPqMFRedsTOf S b hs.1.1 n (canonAuthNatFuels b n N)).sig
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  obtain ⟨hHdl, hTot, hFix⟩ := au_truncArm_costs S b (w := w) (by have := hs.1.1; omega)
    (rIn := _root_.ReductionDsl.PB 32) (a1s2KindProgH S b) (a1s2H_inRange S b)
    (a1s2H_handleCost_le_RAM S b) (a1s2H_totalCost_le_RAM S b) (by decide) hSp.fix_le
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  dsimp only [authPqMFRedsTOf, canonAuTSigNatRCG, canonAuthNatFuels]
  exact natRC_all_fuels_ok_offOn S b hs.1.1 (le_trans (by unfold authWireMin; decide) hs.2.1)
    (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide) (Nat.le_add_right _ _)
    N.sig hHdl hTot hFix hSp.split_le

/-- Static fuel obligations (`tStep_le`, `total_le`, `kind_le`) for `authPqMFRedsTOf.gdh`
(`canonAuTGdhR`) at `canonAuthNatFuels` (`pqCanonKindListOffOn` on `gdhKs`). -/
theorem au_gdh_fuels_okT (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (N : AuthSplitNums) (hSp : ArmSplit1OK (a1g2KindProgH S b) (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.gdh) :
    let R := (authPqMFRedsTOf S b hs.1.1 n (canonAuthNatFuels b n N)).gdh
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  obtain ⟨hHdl, hTot, hFix⟩ := au_truncArm_costs S b (w := w) (by have := hs.1.1; omega)
    (rIn := .prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)) (a1g2KindProgH S b)
    (a1g2H_inRange S b) (a1g2H_handleCost_le_RAM S b) (a1g2H_totalCost_le_RAM S b) (by decide)
    hSp.fix_le
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  dsimp only [authPqMFRedsTOf, canonAuTGdhNatRCG, canonAuthNatFuels]
  exact natRC_all_fuels_ok_offOn S b hs.1.1 (le_trans (by unfold authWireMin; decide) hs.2.1)
    (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)
    N.gdh hHdl hTot hFix hSp.split_le

/-- Parallel T-arm `Auth` phase-execution & kernel-simulation package over `authPqMFRedsT`
(identical shape to `PqCanonRes.AuthCanonPhaseHyps`, swapping only `sig` and `gdh` to
`authPqMFRedsTOf` / `AuthCanonKernelSimGT`). -/
structure AuthCanonPhaseHypsT (S : Setup) where
  fuels : QueryBudget → ℕ → ℕ → AuthNatFuels
  sig_phase : ∀ b w n (hs : UnboundedAuthSide S b w n),
    CanonArm1PhaseOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      SigInHonest SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (authGame S)) (authPqMFRedsTOf S b hs.1.1 n (fuels b w n)).sig
      (UnboundedAssembly.AuthAdvOK S b)
  gdh_phase : ∀ b w n (hs : UnboundedAuthSide S b w n),
    CanonArm1PhaseOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      GdhInHonest SigDdhAnsHonest gdhChalPreds
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (authGame S)) (authPqMFRedsTOf S b hs.1.1 n (fuels b w n)).gdh
      (UnboundedAssembly.AuthAdvOK S b)
  shcr_phase : ∀ b w n (hs : UnboundedAuthSide S b w n),
    CanonArm2PhaseOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (primQueryBudget S b) (shcrWire (authGame S))
      (authPqMFRedsTOf S b hs.1.1 n (fuels b w n)).shcr (fun _ => True)
      (UnboundedAssembly.AuthAdvOK S b)
  ck_phase : ∀ b w n (hs : UnboundedAuthSide S b w n),
    CanonArm1PhaseOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqPrimAnsBudget
      CkInHonest PrimAnsHonest primChalPreds ![primQueryBudget S b]
      (ckWire (authGame S)) (authPqMFRedsTOf S b hs.1.1 n (fuels b w n)).ck
      (UnboundedAssembly.AuthAdvOK S b)
  mk_phase : ∀ b w n (hs : UnboundedAuthSide S b w n),
    CanonArm1PhaseOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      UnitInHonest MkAnsHonest mkChalPreds ![S.N_recv_tot + 1, primQueryBudget S b]
      (mkWire (authGame S)) (authPqMFRedsTOf S b hs.1.1 n (fuels b w n)).msgk
      (UnboundedAssembly.AuthAdvOK S b)
  cpa_phase : ∀ b w n (hs : UnboundedAuthSide S b w n),
    CanonArm2PhaseOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) UnitInHonest
      CpaIn₂Honest (primQueryBudget S b) (cpaWire (authGame S))
      (authPqMFRedsTOf S b hs.1.1 n (fuels b w n)).cpa (cpaChOK n)
      (UnboundedAssembly.AuthAdvOK S b)
  int_phase : ∀ b w n (hs : UnboundedAuthSide S b w n),
    CanonArm1PhaseOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      UnitInHonest IntAnsHonest intChalPreds ![S.N_recv_tot + 1, primQueryBudget S b]
      (intWire (authGame S)) (authPqMFRedsTOf S b hs.1.1 n (fuels b w n)).int
      (UnboundedAssembly.AuthAdvOK S b)
  kernel_sim : ∀ b w n (hs : UnboundedAuthSide S b w n) (A : BoundedAdv (AuthAdversary S) b),
    AllGameQueriesFit n A.1.run →
    AuthCanonKernelSimGT S b w n authAnsCap (2 ^ 17) (2 ^ 17) (2 ^ 17) (by have := hs.1.1; omega)
      (authPqMFRedsTOf S b hs.1.1 n (fuels b w n)) A

/-- Tight `2 ^ 38` `Auth1KeyUnboundedRAMHyps` instantiation through `authPqMFRedsT`. -/
def authUnboundedRAMHyps_38_of_canonPhaseHypsT {S : Setup} (H : AuthCanonPhaseHypsT S) :
    Auth1KeyUnboundedRAMHyps (2 ^ 38) S (auth1KeyKindDslFamily S).R.eval
      (UnboundedAssembly.AuthAdvOK S) where
  reds := authPqMFRedsT S H.fuels
  sigRes b w n hs := by
    rw [authPqMFRedsT_of_ge64 S H.fuels b hs.1.1 n]
    exact res1ForAbstract_of_canonArm1
      (authPqMFRedsTOf_sig_desc_le_38 hs (H.fuels b w n)).2
      (authPqMFRedsTOf_r_le S b hs.1.1 n (H.fuels b w n)).1
      (two_pow_18_le_authNIO n) le_rfl le_rfl (H.sig_phase b w n hs)
  gdhRes b w n hs := by
    rw [authPqMFRedsT_of_ge64 S H.fuels b hs.1.1 n]
    exact res1ForAbstract_of_canonArm1
      (authPqMFRedsTOf_gdh_desc_le_38 hs (H.fuels b w n)).2
      (authPqMFRedsTOf_r_le S b hs.1.1 n (H.fuels b w n)).2.2.1
      (two_pow_18_le_authNIO n) le_rfl le_rfl (H.gdh_phase b w n hs)
  shcrRes b w n hs := by
    rw [authPqMFRedsT_of_ge64 S H.fuels b hs.1.1 n]
    exact res2ForAbstract_of_canonArm2
      (authPqMFRedsOf_shcr_desc_le_38 hs (H.fuels b w n)).2
      (authPqMFRedsOf_r_le S b hs.1.1 n (H.fuels b w n)).2.1
      (two_pow_18_le_authNIO n) le_rfl le_rfl (H.shcr_phase b w n hs)
  ckRes b w n hs := by
    rw [authPqMFRedsT_of_ge64 S H.fuels b hs.1.1 n]
    exact res1ForAbstract_of_canonArm1
      (authPqMFRedsOf_ck_desc_le_38 hs (H.fuels b w n)).2
      (authPqMFRedsOf_r_le S b hs.1.1 n (H.fuels b w n)).2.2.2.1
      (two_pow_18_le_authNIO n) le_rfl le_rfl (H.ck_phase b w n hs)
  mkRes b w n hs := by
    rw [authPqMFRedsT_of_ge64 S H.fuels b hs.1.1 n]
    exact res1ForAbstract_of_canonArm1
      (authPqMFRedsOf_msgk_desc_le_38 hs (H.fuels b w n)).2
      (authPqMFRedsOf_r_le S b hs.1.1 n (H.fuels b w n)).2.2.2.2.1
      (two_pow_18_le_authNIO n) le_rfl le_rfl (H.mk_phase b w n hs)
  cpaRes b w n hs := by
    rw [authPqMFRedsT_of_ge64 S H.fuels b hs.1.1 n]
    exact res2ForAbstract_of_canonArm2
      (authPqMFRedsOf_cpa_desc_le_38 hs (H.fuels b w n)).2
      (authPqMFRedsOf_r_le S b hs.1.1 n (H.fuels b w n)).2.2.2.2.2.1
      (two_pow_18_le_authNIO n) le_rfl le_rfl (H.cpa_phase b w n hs)
  intRes b w n hs := by
    rw [authPqMFRedsT_of_ge64 S H.fuels b hs.1.1 n]
    exact res1ForAbstract_of_canonArm1
      (authPqMFRedsOf_int_desc_le_38 hs (H.fuels b w n)).2
      (authPqMFRedsOf_r_le S b hs.1.1 n (H.fuels b w n)).2.2.2.2.2.2
      (two_pow_18_le_authNIO n) le_rfl le_rfl (H.int_phase b w n hs)
  link b w n hs A hFit := by
    rw [authPqMFRedsT_of_ge64 S H.fuels b hs.1.1 n]
    exact authAdvLinkSpqr_of_canonKernelSimT hs.1 hFit (H.kernel_sim b w n hs A hFit)

/-- Tight `2 ^ 38` `Form1Auth1KeyForAbstract` from `AuthCanonPhaseHypsT`. -/
theorem form1Auth1KeyForAbstract_38_of_canonPhaseHypsT {S : Setup} (H : AuthCanonPhaseHypsT S) :
    Form1Auth1KeyForAbstract (2 ^ 38) S :=
  pqxdhAuth1KeyForAbstract_of_kindHyps (2 ^ 38) S (authUnboundedRAMHyps_38_of_canonPhaseHypsT H)

/-- Legacy `Form1Auth1KeyForAbstract (2 ^ 38) S` from `AuthCanonPhaseHypsT`. -/
theorem form1Auth1KeyForAbstract_of_canonPhaseHypsT {S : Setup} (H : AuthCanonPhaseHypsT S) :
    Form1Auth1KeyForAbstract (2 ^ 38) S :=
  form1Auth1KeyForAbstract_38_of_canonPhaseHypsT H

/-- Abstract Word-RAM Lemma 1b (`Auth`) at `D_red = 2 ^ 38` via `AuthCanonPhaseHypsT`. -/
theorem pqxdhAuth1KeyAbstractδAt_38_of_canonPhaseHypsT {S : Setup}
    (HA : AuthCanonPhaseHypsT S) (HTL : AuthTransducerLinks S (2 ^ 38)) :
    PqxdhAuth1KeyAbstractδAt (2 ^ 38) S :=
  pqxdhAuth1KeyAbstractδAt_of_kindHyps (by decide) (authUnboundedRAMHyps_38_of_canonPhaseHypsT HA)
    HTL

/-- Legacy Abstract Word-RAM Lemma 1b (`Auth`) at `2 ^ 38` via `AuthCanonPhaseHypsT`. -/
theorem pqxdhAuth1KeyAbstractδ_of_canonPhaseHypsT {S : Setup}
    (HA : AuthCanonPhaseHypsT S) (HTL : AuthTransducerLinks S (2 ^ 38)) :
    PqxdhAuth1KeyAbstractδAt (2 ^ 38) S :=
  pqxdhAuth1KeyAbstractδ_of_kindHyps_38 (authUnboundedRAMHyps_38_of_canonPhaseHypsT HA) HTL

structure AuthSigExecOKT (S : Setup) (splits : QueryBudget → AuthSplitNums) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    CanonArm1ExecOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      SigInHonest SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (authGame S))
      (authPqMFRedsT S (fun b' _ n' => canonAuthNatFuels b' n' (splits b')) b w n).sig
      (UnboundedAssembly.AuthAdvOK S b)

structure AuthGdhExecOKT (S : Setup) (splits : QueryBudget → AuthSplitNums) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    CanonArm1ExecOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      GdhInHonest SigDdhAnsHonest gdhChalPreds
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (authGame S))
      (authPqMFRedsT S (fun b' _ n' => canonAuthNatFuels b' n' (splits b')) b w n).gdh
      (UnboundedAssembly.AuthAdvOK S b)

structure AuthSimHolesOKT (S : Setup) (splits : QueryBudget → AuthSplitNums) where
  ok : ∀ b w n (hs : UnboundedAuthSide S b w n) (A : BoundedAdv (AuthAdversary S) b),
    AllGameQueriesFit n A.1.run →
    AuthCanonKernelSimGT S b w n authAnsCap (2 ^ 17) (2 ^ 17) (2 ^ 17) (by have := hs.1.1; omega)
      (authPqMFRedsT S (fun b' _ n' => canonAuthNatFuels b' n' (splits b')) b w n) A

/-- Parallel T-arm `Auth` execution & simulation hypothesis bundle at `canonAuthNatFuels`
(reusing `AuthShcrExecOK`, `AuthCkExecOK`, `AuthMkExecOK`, `AuthCpaExecOK`, and `AuthIntExecOK`
verbatim from `PqCanonFuels`). -/
structure AuthCanonExecHypsT (S : Setup) where
  splits : QueryBudget → AuthSplitNums
  splits_ok : ∀ b, AuthSplitOK S b (splits b)
  sig_exec : AuthSigExecOKT S splits
  gdh_exec : AuthGdhExecOKT S splits
  shcr_exec : AuthShcrExecOK S splits
  ck_exec : AuthCkExecOK S splits
  mk_exec : AuthMkExecOK S splits
  cpa_exec : AuthCpaExecOK S splits
  int_exec : AuthIntExecOK S splits
  sim_holes : AuthSimHolesOKT S splits

/-- Assembles `AuthCanonPhaseHypsT S` from `AuthCanonExecHypsT S` by discharging all 23 static
`Auth` fuel obligations at unchanged `canonAuthNatFuels`. -/
def AuthCanonExecHypsT.toPhaseHyps {S : Setup} (H : AuthCanonExecHypsT S) :
    AuthCanonPhaseHypsT S where
  fuels b _ n := canonAuthNatFuels b n (H.splits b)
  sig_phase b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_sig_fuels_okT S b hs (H.splits b) (H.splits_ok b).sig
    have hE := H.sig_exec.ok b w n hs
    rw [authPqMFRedsT_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  gdh_phase b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_gdh_fuels_okT S b hs (H.splits b) (H.splits_ok b).gdh
    have hE := H.gdh_exec.ok b w n hs
    rw [authPqMFRedsT_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  shcr_phase b w n hs := by
    obtain ⟨h1, h2, h3, h4⟩ := au_shcr_fuels_ok S b hs (H.splits b) (H.splits_ok b).shcr
    have hE := H.shcr_exec.ok b w n hs
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, h4, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  ck_phase b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_ck_fuels_ok S b hs (H.splits b) (H.splits_ok b).ck
    have hE := H.ck_exec.ok b w n hs
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  mk_phase b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_mk_fuels_ok S b hs (H.splits b) (H.splits_ok b).msgk
    have hE := H.mk_exec.ok b w n hs
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  cpa_phase b w n hs := by
    obtain ⟨h1, h2, h3, h4⟩ := au_cpa_fuels_ok S b hs (H.splits b) (H.splits_ok b).cpa
    have hE := H.cpa_exec.ok b w n hs
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, h4, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  int_phase b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_int_fuels_ok S b hs (H.splits b) (H.splits_ok b).int
    have hE := H.int_exec.ok b w n hs
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  kernel_sim b w n hs A hFit := by
    have hK := H.sim_holes.ok b w n hs A hFit
    rwa [authPqMFRedsT_of_ge64 _ _ _ hs.1.1] at hK

/-- Combined Abstract Word-RAM Lemma 1 at tight `(2 ^ 35, 2 ^ 38)` (`KeyInd` reused from
`PqCanonRes`, `Auth.{sig, gdh}` routed through `AuthCanonPhaseHypsT`). -/
theorem pqxdhAbstractδAt_35_38_of_canonPhaseHypsAuT {S : Setup}
    (HK : KeyIndCanonPhaseHyps S) (HTLKi : KeyIndTransducerLinks S (2 ^ 35))
    (HA : AuthCanonPhaseHypsT S) (HTLAu : AuthTransducerLinks S (2 ^ 38)) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδAt_of_form1 (by decide) (by decide)
    (form1KeyIndForAbstract_35_of_canonPhaseHyps HK) HTLKi
    (form1Auth1KeyForAbstract_38_of_canonPhaseHypsT HA) HTLAu

/-- Legacy combined Abstract Word-RAM Lemma 1 at `(2 ^ 35, 2 ^ 38)` (`KeyInd`
reused from `PqCanonRes`, `Auth.{sig, gdh}` routed through `AuthCanonPhaseHypsT`). -/
theorem pqxdhAbstractδ_of_canonPhaseHypsAuT {S : Setup}
    (HK : KeyIndCanonPhaseHyps S) (HTLKi : KeyIndTransducerLinks S (2 ^ 35))
    (HA : AuthCanonPhaseHypsT S) (HTLAu : AuthTransducerLinks S (2 ^ 38)) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδAt_35_38_of_canonPhaseHypsAuT HK HTLKi HA HTLAu

/-- Top-level PQXDH correctness + Abstract Word-RAM Security (Lemma 1) at `(2 ^ 35, 2 ^ 38)`
from `KeyIndCanonExecHyps` and `AuthCanonExecHypsT`. -/
theorem pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonExecHypsAuT
    (HK : ∀ S : Setup, KeyIndCanonExecHyps S)
    (HTLKi : ∀ S : Setup, KeyIndTransducerLinks S (2 ^ 35))
    (HA : ∀ S : Setup, AuthCanonExecHypsT S)
    (HTLAu : ∀ S : Setup, AuthTransducerLinks S (2 ^ 38)) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_of_form1 (by decide) (by decide)
    (fun S => form1KeyIndForAbstract_35_of_canonPhaseHyps (HK S).toPhaseHyps) HTLKi
    (fun S => form1Auth1KeyForAbstract_38_of_canonPhaseHypsT (HA S).toPhaseHyps) HTLAu

/-- Legacy top-level PQXDH correctness + Abstract Word-RAM Security (Lemma 1) at
`(2 ^ 35, 2 ^ 38)` from `KeyIndCanonExecHyps` and `AuthCanonExecHypsT`. -/
theorem pqxdhCorrectAndSecureAbstractδ_of_canonExecHypsAuT
    (HK : ∀ S : Setup, KeyIndCanonExecHyps S)
    (HTLKi : ∀ S : Setup, KeyIndTransducerLinks S (2 ^ 35))
    (HA : ∀ S : Setup, AuthCanonExecHypsT S)
    (HTLAu : ∀ S : Setup, AuthTransducerLinks S (2 ^ 38)) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonExecHypsAuT HK HTLKi HA HTLAu

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT
