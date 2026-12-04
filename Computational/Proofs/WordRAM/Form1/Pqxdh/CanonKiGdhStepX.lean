/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiStepXCommon  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTPhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindHandle  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.GenOKCAt  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.GdhHgKindTagCap
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore

/-!
# Dynamic `exactX`, Per-Kind `stepFuel`, State/Response Invariants, & `PhaseOKG` for `canonKiTGdhR` (#12, `CanonKiGdhStepX`)

Untrusted, proof-side only. Discharges the dynamic `handle` obligations for leaf **`#12`
(`PQ-KI-SIM-gdh`, `canonKiTGdhR`)** (`K_ki = 58 ≤ 232 = L5 budget (mult 8120), 4×`):

1. **Legacy-to-atomic `kiEX` / `kiLX` / `kiGX` / `kiPX` engine (`§1`):** homomorphic `exprExtra`,
   `exactX`, and `gsupp` combinators across `AtomicLift.mapExpr` / `mapComp tlSigDdhKeyInd`,
   `liftGdhComp`, `s1Prim = liftGdhComp ∘ gPrim`, `dispatchKeyIndQ`, `liftSigDdhNoFgArm`,
   `liftSigDdhSessArm`, and `KeyInd` wire-length extraction (`kemCt ≤ 116508`).
2. **State, query, & response invariants (`§2`):** `KiBaseShort`, `KiSimShort`, `KiShadowShort`,
   `ParamsShort`, `GdhStepStateShort` (projecting directly to `gdhTargetV s ≤ 32 ≤ kiArgLenPre`),
   `KeyIndRespShort`, `NoDhSecretsKeyInd`, and `keyIndRSer` bit/time bounds (`≤ 1,200,000`).
3. **Shared primitive, GapDH, & AVL RO helper bounds (`§3`):** `kiPX` / `kiGX` / `kiTX` +
   postcondition preservation for all hoisted `KeyIndHoist` helpers, `fgPatchShadowC`,
   `roParsedShadowAtomicC`, and delegated non-FG arms (`corruptB`, `testB`, `revealB`,
   `revealSpkB`, `registerGdhB`).
4. **`gdh`-specific init & handle legs (`§4`):** `gdh1KeyKindInitC`, `gdhKindInitPrinLeg`,
   `gdhKindGenSpkLegH` (`sigChalQ_dsl` + `genSpkGdhActiveBH`), `gdhKindGenOpkLeg`,
   `initiateGdhActiveShadowInnerBH` + `gdhKindInitiateSessLegH`, `acceptOpkGdhCoreShadowBH` +
   `acceptOpkGdh2ShadowBH` + `gdhKindAcceptOpkSessLegH`, `acceptNoOpkGdhShadowBH` +
   `gdhKindAcceptNoOpkSessLegH`, and `gdhKindRoArm`.
5. **Top-level `#12` theorems (`§5`):** `canonKiTGdh_init_short`, `canonKiTGdh_handle_short`,
   per-kind (`kind = 0` and `kind = 1`) and uniform (`≤ 4_000_000_000 * (b.q_total + 1)`)
   `exactX` bounds, `stepFuel` bounds at `mult = 8120` (valid for `(280, 100)` and `(215, 215)`
   slopes), `canonKiTGdh_xStep`, `kiTGdh_genAt_handle` (`GenOKCF`), `kiTGdh_dsStep_at`
   (`DesSerOKG`), and `kiTGdh_phaseOKG_handle` (`PhaseOKG`).
-/

public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiGdhStepX

open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore
  (bundleValShort_of_not_initGuardOkE_false initGuardOkE kiEX_not_initGuardOkE_le
   kiGX_acceptNoOpkGdhShadowBH_le kiGX_acceptOpkGdh2ShadowBH_le
   mem_kiGSupp_acceptNoOpkGdhShadowBH_log mem_kiGSupp_acceptOpkGdh2ShadowBH_log)

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMMacros RAMSnapshot nativeWire packBits ramWireMax
  stepFuel)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface Ops PTag Sig
  Ty UniformSamplerTag Var bits bundleT drKeyT hdrT keyIndRT pqAtomicOps pqAtomicSig pqKeyIndCodec
  pqSigAndDdhIface sidT)
open _root_.SignalPqxdh (Bytes F_X25519 HandshakeHdr KeyIndQuery PreKeyBundleInput QueryBudget
  Setup TAG_EC_DJB TAG_KYBER_1024 activeIdCount activeOpkCount activeSendCount activeSendOpkCount
  activeSpkCount keyIndSpec)
open _root_.SignalPqxdh.Costed (PB pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (gdh1KeyStateTy liftGdhComp
  sigChalQ_dsl)
open Computational.Proofs.SignalPqxdh.AtomicLift (TagLift aiSigDdh aop compRename embedCtx
  embedEnv embedEnv_get embedTy embedVal embedVal_projVal embedVar exprRename exprRename_eval
  finSidToNatExpr liftRen mapComp mapExpr mapExpr_eval mapOpExpr projVal projVal_embedVal
  tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget
  fgActiveTotalIndexCount gdh1KeyActiveStateTy genOpkActiveGdhB
  initPrin1KeyActiveGdhB optNatMatchesE)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdh1KeyActiveKindStateTy
  gdh1KeyKindBaseInit gdh1KeyKindInitC gdhKindGenOpkLeg gdhKindInitPrinLeg
  gdhKindRoArm gdhWrapDelegNoFgLeg initParams1KeyKindC liftSigDdhNoFgArm liftSigDdhSessArm)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH gdh1KeyKindHandleCH gdhKindAcceptNoOpkSessLegH
   gdhKindAcceptOpkSessLegH gdhKindGenSpkLegH gdhKindInitiateSessLegH
   genSpk1KeyActiveGdhBH genSpkGdhActiveBH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (accPayToNatE
  atomicRNoneE dispatchKeyIndQ emptyVarRen finPairToNatE finTripleToNatE initPayToNatE
  keyIndSentinel ren1 ren2 ren3 ren4 runAt2 runAt3 runAt4 wkRen1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels
  dfltFgRoValE emptyFgShadowE fgListAndShadowTy fgPatchShadowC fgRoValAtomicTy fgSessCtrTy
  fgSessScanC fgSessScanPackC fgShadowAtomicTy gdhLift1Key keyIndKFuelsOfBudget liftGdhAtomic
  parsedMissRespSimE rawMissRespSimE rawRoValAtomicTy roHitRespSimE roLenEqE roNotPrefixE
  roParsedPostPosShadowAtomicC roParsedPrePos160C roParsedPrePos192C roParsedShadowAtomicC
  roPosPackTy roRawFallbackShadowAtomicC runAt1 sampleDrKey96LiftC seqFgEntryDkE seqFgEntryTy
  sessScanMinPredC simShadowAtomicTy wkSndVar)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH
  (acceptNoOpkGdhShadowBH acceptOpkGdh2ShadowBH acceptOpkGdhCoreShadowBH
   initiateGdhActiveShadowInnerBH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlEmptyE
  avlHeightCap avlInsertAtPathC avlPathItemTy avlSearchB192C avlSearchResTy avlShapeTy avlTy
  dfltB192E dfltDrKeyE sampleDrKey96AtomicC samplePbytes32C)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn asmCompileComp_ok_on)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB exprOpsB redOpsB
  redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode compilePhase phaseFuel
  phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG PhaseOKG)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra loopX)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode CompMapCfmOK QueryCode
  SampCode SampCodeOK asmExtCodeC concreteCompMapCfmCode concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqEMF_extOKOn_opB pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.GenOKCAt (GenOKC.toF GenOKCF GenOKCF.mono asmExtOKCAt
  costAtS costAtS_le_cost eq_of_mem_gsupp_of_pureEval? genCF_bind)
open Computational.Proofs.WordRAM.Form1.KindFuel (le_stepFuel)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primSigDdh_domain)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange CanonAuthSigDdhTag
  CanonWidths PrimOKCOn QueryCodeOKArgOn QueriesArgIn RedQueriesArgIn ansBridgeReSamp
  asmCompileComp_ok_ops_argOn decode_encode_of_retract pqAuthSigDdhW_ofQ_toQ pqAuthSigDdhWireSecW
  queriesArgIn_reSampC querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (gdhKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (canonKiTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (canonKiTGdhNatRCG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (exprExtra_eq_zero_of_noOp exprExtra_exprRename kiTComp kiTSupp kiTSupp_compRename kiTX kiTX_anyM_le kiTX_avlInsertAtPathC_le kiTX_avlSearchB192C_le kiTX_bind_le kiTX_bind_ret kiTX_caseOpt kiTX_caseSum kiTX_compRename kiTX_findM_le kiTX_foldM_le kiTX_ite kiTX_iter_le kiTX_mapM_le kiTX_query_ddh_32 kiTX_query_ddh_lin kiTX_query_isCanonical_32 kiTX_query_kemDecaps_lin kiTX_query_kemEncaps_lin kiTX_query_kemKeyGen_lin kiTX_query_pow8_32 kiTX_query_pow8_lin kiTX_query_sigPkGen_32 kiTX_query_sigSign_lin kiTX_query_sigVerify_lin kiTX_query_sign_lin kiTX_query_x25519Base_32 kiTX_query_x25519_32 kiTX_ret kiTX_runAt1 kiTX_runAt2 kiTX_runAt3 kiTX_runAt4 kiTX_samplePbytes32C_le kiTX_sample_le loopX_congr_eq loopX_le_mul mem_kiTSupp_bind mem_kiTSupp_query_ptag_declLe mem_kiTSupp_query_sign_len mem_kiTSupp_ret mem_kiTSupp_runAt1 mem_kiTSupp_runAt2 mem_kiTSupp_samplePbytes32C_len)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTPhase (kiTGdh_layoutOK_step)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC canonKiTruncC_costAtS_le
  canonKiTruncR redOpsB_canonKiTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (canonKiTGdh_fitsStep_of_short
  fits_of_ge64_keyIndAnsCap widenRoom_of_ge64_2pow18 widenRoom_of_ge64_keyIndAnsCap_div9)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns
  redOpsB_pqSigDdhToAuthR redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenBOps (gdhTargetV kiArgLenPre)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenCtx (keyIndQBundleLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns (KiSigDdhTag NonRootSigDdhTag
  keyIndNativeSigDdhAns_iff_capG primOKCOnG_of_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampFixedVal clampFixedVal_bounded clampPhase1 renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums costAtS_reSampC
  pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiFinite (kiNRAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase (four_mul_two_pow_15 kiGdhEC
  kiGdhFB kiGdhHB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin (canonKiTGdhR_compXB_handle
  canonKiTrunc_queriesIn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (gdhKH_pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (KeyIndNatFuels keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
  (fgKeyInd1KeyGapDhKindAtomicProgH_splitCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auSigDdhCapG auSigDdhCapG_le nativeQueryCodeG pqECNatAuthSigDdhG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (bytes_encode_length keyIndGame_roQuery_len_le_wireMax keyIndQBundleLen_of_encQ_le pqEMF_opX_bv256ToPbytes32 pqEMF_opX_finVal_le_10k pqEMF_opX_pbytesCat pqEMF_opX_pbytesCons pqEMF_opX_pbytesDrop pqEMF_opX_pbytesEq_le pqEMF_opX_pbytesLen pqEMF_opX_pbytesLit_le pqEMF_opX_pbytesTakeK pqEMF_opX_pbytesToBytes pqEMF_opX_pbytesWiden pqEMF_opX_pu32Eq_le pqEMF_opX_pu32OfNat)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_keyIndQ natHandlePC)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt NatWidthAt keyInd_dsStep_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd keyIndQLay keyIndRSer
  keyIndRSer_time_le)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthSigDdhQuerySer)

open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiStepXCommon (BundleValShort DrKeyShort
  FgEntryShort FgPosShort HdrValShort KeyIndRespShort KiBaseShort KiLogShort KiShadowShort
  KiSimShort LegacyRespShort OpkEntryShort ParamsShort PrinEntryShort SessEntryShort SpkEntryShort
  eval_v_step eval_v_zero exprExtra_accPayToNatE_le exprExtra_finPairToNatE_le
  exprExtra_finSidToNatExpr_le exprExtra_finTripleToNatE_le exprExtra_initPayToNatE_le
  keyIndGame_acceptNoOPK_kemCt_len_le keyIndGame_acceptOPK_kemCt_len_le keyIndRSer_time_le_1200k
  keyIndRespShort_embedVal kiEX kiEX_add kiEX_and kiEX_bool kiEX_cons kiEX_eCaseOpt kiEX_encEC
  kiEX_encKEM kiEX_eqU32_le kiEX_eq_zero_of_noOp kiEX_fst kiEX_inl kiEX_inr kiEX_ite
  kiEX_kyberCheckE_le kiEX_lenB kiEX_litB_32_32 kiEX_litB_32_nil kiEX_nat kiEX_natEq
  kiEX_nonZero32_le kiEX_none kiEX_not kiEX_optU32Eq_le kiEX_pair kiEX_snd kiEX_some kiEX_takeKB
  kiEX_u32OfNat kiEX_v kiEX_var kiGSupp kiGSupp_gPrim kiGX kiGX_bindV_le kiGX_caseOptV kiGX_gPrim
  kiGX_ite kiGX_letV kiGX_ret kiGX_wrapBase2_le kiGX_wrapSim2_le kiLSupp kiLX kiLX_bindV_le
  kiLX_caseOptV kiLX_ite kiLX_letV kiLX_ret kiPSupp kiPX kiPX_caseOptV kiPX_ite kiPX_qIsCanonical_32
  kiPX_qKemDecaps_lin kiPX_qKemEncaps_1568 kiPX_qKemKeyGen_64 kiPX_qPow8_32 kiPX_qSigSign_lin
  kiPX_qSigVerify_lin kiPX_qX25519Base_32 kiPX_qX25519_32 kiPX_ret kiPX_sBytes32_le
  kiPX_sRandom64_le kiShadowShort_empty kiTSupp_dispatchKeyIndQ kiTX_dispatchKeyIndQ
  kiTX_liftSigDdhNoFgArm_le kiTX_liftSigDdhSessArm_le legacyNoOpB mem_eMap_eval mem_kiGSupp_bindV
  mem_kiGSupp_caseOptV mem_kiGSupp_computeOptPosInitC mem_kiGSupp_computePosC mem_kiGSupp_ite
  mem_kiGSupp_letV mem_kiGSupp_mkSecretPosC mem_kiGSupp_ret mem_kiLSupp_bindV
  mem_kiLSupp_caseOptV mem_kiLSupp_ite mem_kiLSupp_letV mem_kiLSupp_ret mem_kiPSupp_bundleP8C
  mem_kiPSupp_qKemDecaps_len mem_kiPSupp_qKemEncaps_len mem_kiPSupp_qKemKeyGen_len
  mem_kiPSupp_qPow8_len mem_kiPSupp_qSigSign_len mem_kiPSupp_qX25519Base_len
  mem_kiPSupp_qX25519_len mem_kiPSupp_sBytes32_len mem_kiPSupp_sRandom64_len
  mem_kiTSupp_liftSigDdhNoFgArm mem_kiTSupp_liftSigDdhSessArm noDhSecretsKeyInd_of_respShort
  projVal_mem_kiLSupp)
open _root_.SignalPqxdh.LegacyCosted (B U32 pqGapDhIface pqPrimIface pqSig pqSigAndDdhIface
  pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT accQTy bernoulliRatioGdhC bindV
  buIkB buMk buOpkB buPqspkB buPqspkId buPqspkSig buSpkB buSpkId buSpkSig bundleP8C caseOptV
  checkProvHC chooseArm2C chooseRespRandHC chooseInitRandHC computeOptPosInitC computePosC corruptB
  drKeyTy eAny eCaseOpt eFind eMap emptySimE emptyStE encEC encKEM eqU32 fgPatchEntryTy fgPosTy
  findHonestHC finishAcceptGdhHC gPrim gdhState2Ty handshakeHdrTy hdEkAPk hdIkAPk hdKemCt hdMk
  hdOpkId hdPqspkId
  hdSpkId honestPeerHC initQTy initSidE isSomeE keyIndRespTy keyIndSessionEntryTy keyIndStateTy koskBundleOkPowsHC
  koskSenderOkPowsHC kyberCheckE kyberEq lenB letV litB lookupSpkSkHC mkSecretPosC nat2Eq nat3Eq
  natEq nonZero32 oeConsumed oeMk oeOpkPk oeOpkSk oeUpd opkEntryTy optFst optU32Eq pa2Mk pa2OpkMode
  paDhFlag paEphIdx paMk paOpkIdx paOpkMode paPrinFlag paPrinIdx paSpkIdx paU paUp paV params2Ty
  paramsTy peIkAPk peMk peSecIKA0 peSecIKAsign preKeyBundleTy principalEntryTy qHdr qIsCanonical qJ
  qK qKJO qKemDecaps qKemEncaps qKemKeyGen qO qPow8 qSigSign qSigVerify qX25519 qX25519Base
  rAccFresh rBundle rDrKey rInitPrin rInitUnfresh rHdr rNone rPk reMk reSid reUpd registerGdhB
  resolveSigPkHC revealB revealSpkB sBool sBytes32 sIndex sRandom64 sbMk sbPqspkSk sbSpkPk sbSpkSk
  seMk seSid seUpd sessionIdTy sidEq simTy smBase smFgL smLog smMk smPows smRaw smUpd
  spkBundleEntryTy stAdv stKyb stMk stOpks stPrin stResps stRo stSecb stSess stSpks stUpd stUsedN
  stUsedO takeKB testB u32OfNat v wrapBase2 wrapSim2)

/-! ## 1–3. `gdh`-Specific Engine Combinators, `GdhStepStateShort`, & Delegated Leg Helpers -/

public section GdhCore

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
private theorem kiLX_liftGdhComp {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) (ρ : Env Γ) :
    kiLX w hw (liftGdhComp c) ρ = kiGX w hw c ρ := rfl

private theorem kiLSupp_liftGdhComp {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t) (ρ : Env Γ) :
    kiLSupp w hw (liftGdhComp c) ρ = kiGSupp w hw c ρ := rfl

private theorem mem_of_eFind_eval_some {Γ : List (Ty pqSig)} {t : Ty pqSig} (K : ℕ)
    (l : Expr pqxdhOps Γ (.list t)) (p : Var (t :: Γ) t → Expr pqxdhOps (t :: Γ) .bool)
    (ρ : Env Γ) {x : t.denote}
    (hx : (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eFind K l p).eval ρ = some x) :
    x ∈ l.eval ρ := by
  change ((l.eval ρ).take K).find? (fun z => (p .zero).eval (.cons z ρ)) = some x at hx
  exact List.mem_of_mem_take (List.mem_of_find?_eq_some hx)

@[simp] private theorem kiEX_subE (w : ℕ) {Γ : List (Ty pqSig)}
    (x y : Expr pqxdhOps Γ .nat) (ρ : Env Γ) :
    kiEX w (.sub x y) ρ = kiEX w x ρ + kiEX w y ρ := rfl

private theorem kiLX_sigChalQ_dsl_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) (m : ℕ+)
    (hm : m.val ≤ tightWidths.sig.val) {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ (B m))
    (ρ : Env Γ) :
    kiLX w hw (sigChalQ_dsl m e) ρ ≤ kiEX w e ρ + 2205 * (e.eval ρ).length + 20137000 := by
  have h := kiTX_query_sign_lin hw hw192 m hm (mapExpr e) (embedEnv ρ)
  rw [mapExpr_eval] at h; exact h

private theorem mem_kiLSupp_sigChalQ_dsl_len {w : ℕ} (hw : 0 < w) (m : ℕ+)
    {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ (B m)) (ρ : Env Γ) {y : Bytes}
    (hy : y ∈ kiLSupp w hw (sigChalQ_dsl m e) ρ) : y.length ≤ 64 :=
  mem_kiTSupp_query_sign_len hw m (mapExpr e) (embedEnv ρ) hy

set_option allowUnsafeReducibility true in
attribute [local irreducible] CanonKiStepXCommon.kiPSupp CanonKiStepXCommon.kiGSupp
  CanonKiStepXCommon.kiLSupp roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC
  roParsedShadowAtomicC

private theorem kiPX_qPow8_32_noOp {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ (B 32)) (ρ : Env Γ)
    (he : (e.eval ρ).length ≤ 32) (h0 : legacyNoOpB e = true := by rfl) :
    kiPX w hw (qPow8 e) ρ ≤ 20300000 := by
  have h := kiPX_qPow8_32 hw hw192 e ρ he
  rw [kiEX_eq_zero_of_noOp w e h0 ρ, Nat.zero_add] at h; exact h

private theorem kiPX_qX25519Base_32_noOp {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ (B 32)) (ρ : Env Γ)
    (he : (e.eval ρ).length ≤ 32) (h0 : legacyNoOpB e = true := by rfl) :
    kiPX w hw (qX25519Base e) ρ ≤ 20300000 := by
  have h := kiPX_qX25519Base_32 hw hw192 e ρ he
  rw [kiEX_eq_zero_of_noOp w e h0 ρ, Nat.zero_add] at h; exact h

private theorem kiPX_qIsCanonical_32_noOp {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ (B 32)) (ρ : Env Γ)
    (he : (e.eval ρ).length ≤ 32) (h0 : legacyNoOpB e = true := by rfl) :
    kiPX w hw (qIsCanonical e) ρ ≤ 3700000 := by
  have h := kiPX_qIsCanonical_32 hw hw192 e ρ he
  rw [kiEX_eq_zero_of_noOp w e h0 ρ, Nat.zero_add] at h; exact h

private theorem kiPX_qKemKeyGen_64_noOp {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ (B 64)) (ρ : Env Γ)
    (he : (e.eval ρ).length ≤ 64) (h0 : legacyNoOpB e = true := by rfl) :
    kiPX w hw (qKemKeyGen e) ρ ≤ 41300000 := by
  have h := kiPX_qKemKeyGen_64 hw hw192 e ρ he
  rw [kiEX_eq_zero_of_noOp w e h0 ρ, Nat.zero_add] at h; exact h

private theorem kiPX_qKemEncaps_1568_noOp {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ (.prod (B 1568) (B 32))) (ρ : Env Γ)
    (h1 : (e.eval ρ).1.length ≤ 1568) (h2 : (e.eval ρ).2.length ≤ 32)
    (h0 : legacyNoOpB e = true := by rfl) :
    kiPX w hw (qKemEncaps e) ρ ≤ 52000000 := by
  have h := kiPX_qKemEncaps_1568 hw hw192 e ρ h1 h2
  rw [kiEX_eq_zero_of_noOp w e h0 ρ, Nat.zero_add] at h; exact h

private theorem kiEX_le_of_noOp {w : ℕ} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {e : Expr pqxdhOps Γ t} {ρ : Env Γ} {B : ℕ} (he : legacyNoOpB e = true := by rfl) :
    kiEX w e ρ ≤ B := by
  rw [kiEX_eq_zero_of_noOp w e he ρ]; exact Nat.zero_le B

private theorem kiTX_bind_step {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)}
    {a b : Ty pqAtomicSig} (c : Comp pqAtomicOps pqSigAndDdhIface Γ a)
    (k : Comp pqAtomicOps pqSigAndDdhIface (a :: Γ) b) (ρ : Env Γ) (B₁ B₂ B : ℕ)
    (hB : B₁ + B₂ ≤ B) (h₁ : kiTX w hw c ρ ≤ B₁)
    (h₂ : ∀ x ∈ kiTSupp w hw c ρ, kiTX w hw k (.cons x ρ) ≤ B₂) :
    kiTX w hw (.bind c k) ρ ≤ B :=
  (kiTX_bind_le hw c k ρ h₁ h₂).trans hB

private theorem kiGX_letV_noOp {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (e : Expr pqxdhOps Γ a) (k : Var (a :: Γ) a → Comp pqxdhOps pqGapDhIface (a :: Γ) b)
    (he : legacyNoOpB e = true) (ρ : Env Γ) :
    kiGX w hw (letV e k) ρ = kiGX w hw (k .zero) (.cons (e.eval ρ) ρ) := by
  rw [kiGX_letV hw, kiEX_eq_zero_of_noOp w e he ρ, Nat.zero_add]

private theorem kiLX_letV_noOp {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (e : Expr pqxdhOps Γ a) (k : Var (a :: Γ) a → Comp pqxdhOps pqSigAndDdhIface (a :: Γ) b)
    (he : legacyNoOpB e = true) (ρ : Env Γ) :
    kiLX w hw (letV e k) ρ = kiLX w hw (k .zero) (.cons (e.eval ρ) ρ) := by
  rw [kiLX_letV hw, kiEX_eq_zero_of_noOp w e he ρ, Nat.zero_add]

private theorem kiGX_bindV_step {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ a) (k : Var (a :: Γ) a → Comp pqxdhOps pqGapDhIface (a :: Γ) b)
    (ρ : Env Γ) (B₁ B₂ B : ℕ) (hB : B₁ + B₂ ≤ B) (h₁ : kiGX w hw c ρ ≤ B₁)
    (h₂ : ∀ x ∈ kiGSupp w hw c ρ, kiGX w hw (k .zero) (.cons x ρ) ≤ B₂) :
    kiGX w hw (bindV c k) ρ ≤ B :=
  (kiGX_bindV_le hw c k ρ h₁ h₂).trans hB

private theorem kiLX_bindV_step {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface Γ a)
    (k : Var (a :: Γ) a → Comp pqxdhOps pqSigAndDdhIface (a :: Γ) b)
    (ρ : Env Γ) (B₁ B₂ B : ℕ) (hB : B₁ + B₂ ≤ B) (h₁ : kiLX w hw c ρ ≤ B₁)
    (h₂ : ∀ x ∈ kiLSupp w hw c ρ, kiLX w hw (k .zero) (.cons x ρ) ≤ B₂) :
    kiLX w hw (bindV c k) ρ ≤ B :=
  (kiLX_bindV_le hw c k ρ h₁ h₂).trans hB

/-- Full reachable-state invariant on `gdh1KeyActiveKindStateTy.denote` (`canonKiTGdhR.σ`),
preserving `ParamsShort`, `KiSimShort`, `KiLogShort`, and `KiShadowShort`. -/
@[expose] def GdhStepStateShort (s : gdh1KeyActiveKindStateTy.denote) : Prop :=
  let stA := projVal gdh1KeyActiveStateTy s.1
  ParamsShort stA.1.1.1 ∧ KiSimShort stA.1.1.2 ∧ KiLogShort stA.1.1.2 ∧ KiShadowShort s.2

theorem gdhTargetV_le_of_short {S : Setup} {b : QueryBudget}
    {s : (fgKeyInd1KeyGapDhKindAtomicProgH S b).σ.denote} (hs : GdhStepStateShort s) :
    (gdhTargetV s).length ≤ kiArgLenPre :=
  hs.1.2.1.trans (by decide)

private theorem kiLX_gdhWrapDelegNoFgLeg_le {w : ℕ} (hw : 0 < w) {qPayTy : PT}
    (gdhBody : Var [params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] params2Ty →
      Var [simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] keyIndStateTy →
      Var [gdh1KeyActiveStateTy, qPayTy] qPayTy →
      Comp pqxdhOps pqGapDhIface
        [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy]
        (.prod keyIndRespTy gdhState2Ty))
    (stA : gdh1KeyActiveStateTy.denote) (pay : qPayTy.denote) {B : ℕ}
    (hb : ∀ ρ', ρ'.get .zero = stA.1.1.2.1 → ρ'.get (.succ .zero) = stA.1.1.2 →
      kiGX w hw (gdhBody .zero .zero .zero (.succ .zero)) ρ' ≤ B) :
    kiLX w hw (gdhWrapDelegNoFgLeg gdhBody) (.cons stA (.cons pay .nil)) ≤ B := by
  unfold gdhWrapDelegNoFgLeg
  rw [kiLX_letV_noOp hw _ _ rfl, kiLX_letV_noOp hw _ _ rfl, kiLX_letV_noOp hw _ _ rfl,
    kiLX_letV_noOp hw _ _ rfl, kiLX_letV_noOp hw _ _ rfl]
  refine kiLX_bindV_step hw _ _ _ B 0 B (by omega) ?_
    fun _ _ => by rw [kiLX_ret]; exact kiEX_le_of_noOp
  exact hb _ rfl rfl

private theorem mem_kiLSupp_gdhWrapDelegNoFgLeg {w : ℕ} (hw : 0 < w) {qPayTy : PT}
    (gdhBody : Var [params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] params2Ty →
      Var [simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy,
        gdh1KeyActiveStateTy, qPayTy] keyIndStateTy →
      Var [gdh1KeyActiveStateTy, qPayTy] qPayTy →
      Comp pqxdhOps pqGapDhIface
        [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy]
        (.prod keyIndRespTy gdhState2Ty))
    (stA : gdh1KeyActiveStateTy.denote) (pay : qPayTy.denote) (hpa : ParamsShort stA.1.1.1)
    (hb : ∀ ρ' r, ρ'.get .zero = stA.1.1.2.1 → ρ'.get (.succ .zero) = stA.1.1.2 →
      r ∈ kiGSupp w hw (gdhBody .zero .zero .zero (.succ .zero)) ρ' →
      LegacyRespShort r.1 ∧ KiSimShort r.2.2 ∧ KiLogShort r.2.2)
    {out : keyIndRespTy.denote × gdh1KeyActiveStateTy.denote}
    (hy : out ∈ kiLSupp w hw (gdhWrapDelegNoFgLeg gdhBody) (.cons stA (.cons pay .nil))) :
    LegacyRespShort out.1 ∧ ParamsShort out.2.1.1.1 ∧ KiSimShort out.2.1.1.2 ∧
      KiLogShort out.2.1.1.2 := by
  unfold gdhWrapDelegNoFgLeg at hy
  have hy5 := mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _
    (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ hy))))
  obtain ⟨res, hres, hret⟩ := mem_kiLSupp_bindV hw _ _ _ hy5
  have hr := mem_kiLSupp_ret hw _ _ hret; subst hr
  rw [kiLSupp_liftGdhComp] at hres
  obtain ⟨hR, hS, hL⟩ := hb _ res rfl rfl hres
  exact ⟨hR, hpa, hS, hL⟩

end GdhCore

/-! ## 4. `gdh`-Specific Init & Handle Legs (`gdh1KeyKindInitC` & `gdh1KeyKindHandleCH`) -/

public section GdhLegs

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
set_option allowUnsafeReducibility true in
attribute [local irreducible] kiLSupp

/-! ### `gdh1KeyKindInitC`: `GdhInHonest uv → GdhStepStateShort` -/

section GdhLegsIrred
set_option allowUnsafeReducibility true in
attribute [local irreducible] kiTSupp kiTX

private theorem mem_kiGSupp_chooseArm2C {w : ℕ} (hw : 0 < w)
    {Γ₁ Δ : List PT} {α : PT} [Ext Γ₁ Δ] (w1 w2 : ℕ)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' α)
    (ρ : Env Δ) (P : α.denote → Prop)
    (h1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'] (ρ' : Env Δ'),
      (∀ {τ} (x : Var Γ₁ τ), (v (Δ := Δ') x).eval ρ' = (v (Δ := Δ) x).eval ρ) →
      ∀ y ∈ kiGSupp w hw c1 ρ', P y)
    (h2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'] (ρ' : Env Δ'),
      (∀ {τ} (x : Var Γ₁ τ), (v (Δ := Δ') x).eval ρ' = (v (Δ := Δ) x).eval ρ) →
      ∀ y ∈ kiGSupp w hw c2 ρ', P y)
    {y : α.denote} (hy : y ∈ kiGSupp w hw (chooseArm2C (Γ₁ := Γ₁) w1 w2 c1 c2) ρ) :
    P y := by
  unfold chooseArm2C at hy
  split_ifs at hy with hw1 hw2
  · exact h2 ρ (fun _ => rfl) y hy
  · exact h1 ρ (fun _ => rfl) y hy
  · obtain ⟨b0, _, hite⟩ := mem_kiGSupp_bindV hw _ _ _ hy
    rcases mem_kiGSupp_ite hw _ _ _ _ hite with ⟨_, hc1⟩ | ⟨_, hc2⟩
    · exact h1 (.cons b0 ρ) (fun _ => rfl) y hc1
    · exact h2 (.cons b0 ρ) (fun _ => rfl) y hc2

theorem mem_kiGSupp_initParams1KeyKindC (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    {Γ₁ Δ : List PT} [Ext Γ₁ Δ] (uv : Var Γ₁ (.prod (B 32) (B 32))) (ρ : Env Δ)
    (huv : ((v uv).eval ρ).1.length ≤ 32 ∧ ((v uv).eval ρ).2.length ≤ 32)
    {pa : paramsTy.denote} (hy : pa ∈ kiGSupp w hw (initParams1KeyKindC S b uv) ρ) :
    ParamsShort pa := by
  unfold initParams1KeyKindC at hy
  split_ifs at hy with htot
  · have hr := mem_kiGSupp_ret hw _ _ hy; subst hr; exact ⟨huv.1, huv.2, huv.1⟩
  · refine mem_kiGSupp_chooseArm2C (Γ₁ := Γ₁) hw _ _ _ _ ρ ParamsShort ?_ ?_ hy
    all_goals
      intro Δ1 _ ρ1 hρ1 pa1 hpa1
      refine mem_kiGSupp_chooseArm2C (Γ₁ := Γ₁) hw _ _ _ _ ρ1 ParamsShort ?_ ?_ hpa1
      all_goals
        intro Δ2 _ ρ2 hρ2 pa0 hpa0
        have heq := (hρ2 uv).trans (hρ1 uv)
        split_ifs at hpa0
        · have hr := mem_kiGSupp_ret hw _ _ hpa0; subst hr
          first
          | (change (((v uv).eval ρ2).1.length ≤ 32 ∧ ((v uv).eval ρ2).2.length ≤ 32 ∧ ((v uv).eval ρ2).1.length ≤ 32); rw [heq]; exact ⟨huv.1, huv.2, huv.1⟩)
          | (change (((v uv).eval ρ2).2.length ≤ 32 ∧ ((v uv).eval ρ2).1.length ≤ 32 ∧ ((v uv).eval ρ2).1.length ≤ 32); rw [heq]; exact ⟨huv.2, huv.1, huv.1⟩)
        · obtain ⟨o1, _, hb1⟩ := mem_kiGSupp_bindV hw _ _ _ hpa0
          obtain ⟨o2, _, hb2⟩ := mem_kiGSupp_bindV hw _ _ _ hb1
          have hr := mem_kiGSupp_ret hw _ _ hb2; subst hr
          first
          | (change (((v (Δ := .nat :: .nat :: Δ2) uv).eval (.cons o2 (.cons o1 ρ2))).1.length ≤ 32 ∧
              ((v (Δ := .nat :: .nat :: Δ2) uv).eval (.cons o2 (.cons o1 ρ2))).2.length ≤ 32 ∧
              ((v (Δ := .nat :: .nat :: Δ2) uv).eval (.cons o2 (.cons o1 ρ2))).1.length ≤ 32); simp only [eval_v_step, heq]; exact ⟨huv.1, huv.2, huv.1⟩)
          | (change (((v (Δ := .nat :: .nat :: Δ2) uv).eval (.cons o2 (.cons o1 ρ2))).2.length ≤ 32 ∧
              ((v (Δ := .nat :: .nat :: Δ2) uv).eval (.cons o2 (.cons o1 ρ2))).1.length ≤ 32 ∧
              ((v (Δ := .nat :: .nat :: Δ2) uv).eval (.cons o2 (.cons o1 ρ2))).1.length ≤ 32); simp only [eval_v_step, heq]; exact ⟨huv.2, huv.1, huv.1⟩)

theorem mem_kiTSupp_gdh1KeyKindInitC (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (uv : Bytes × Bytes) (huv : GdhInHonest uv)
    {out : Unit × gdh1KeyActiveKindStateTy.denote}
    (hy : out ∈ kiTSupp w hw (gdh1KeyKindInitC S b) (.cons uv .nil)) :
    GdhStepStateShort out.2 := by
  unfold gdh1KeyKindInitC at hy
  obtain ⟨z, hz, hret⟩ := mem_kiTSupp_bind hw _ _ _ hy
  have hre := mem_kiTSupp_ret hw _ _ hret
  have hzL := projVal_mem_kiLSupp hw (gdh1KeyKindBaseInit S b) (.cons (t := .prod (B 32) (B 32)) uv .nil) hz
  unfold gdh1KeyKindBaseInit at hzL
  obtain ⟨pa, hpa, hz1⟩ := mem_kiLSupp_bindV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ hzL)
  obtain ⟨secb, _, hz2⟩ := mem_kiLSupp_bindV hw _ _ _ hz1
  have hz_eq := mem_kiLSupp_ret hw _ _ hz2
  have hpaS := mem_kiGSupp_initParams1KeyKindC S b hw .zero
    (.cons (t := .prod (B 32) (B 32)) (uv.1, uv.2)
      (.cons (t := .prod (B 32) (B 32)) uv .nil)) (by exact huv) hpa
  subst hre
  change ParamsShort (projVal gdh1KeyActiveStateTy z.2).1.1.1 ∧
    KiSimShort (projVal gdh1KeyActiveStateTy z.2).1.1.2 ∧
    KiLogShort (projVal gdh1KeyActiveStateTy z.2).1.1.2 ∧
    KiShadowShort (emptyFgShadowE.eval (.cons z (.cons (t := .prod (PB 32) (PB 32)) uv .nil)))
  have hz2_proj : projVal gdh1KeyActiveStateTy z.2 = (projVal (.prod .unit gdh1KeyActiveStateTy) z).2 :=
    rfl
  rw [hz2_proj, hz_eq]
  dsimp only [KiSimShort, KiBaseShort, KiLogShort, emptySimE, emptyStE, smMk, stMk,
    Expr.eval, eval_v_step, eval_v_zero]
  refine And.intro hpaS (And.intro ?_ (And.intro (fun _ h => nomatch h) (kiShadowShort_empty _)))
  exact ⟨⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem ite_len_le {α : Type*} {c : Prop} [Decidable c] {x y : List α} {n : ℕ}
    (hx : x.length ≤ n) (hy : y.length ≤ n) :
    (if c then x else y).length ≤ n := by
  by_cases h : c <;> simp [h, hx, hy]

private theorem ite_le_of_cases {c : Prop} [Decidable c] {a b m : ℕ}
    (ht : c → a ≤ m) (hf : ¬c → b ≤ m) :
    (if c then a else b) ≤ m := by
  by_cases h : c <;> simp [h, ht, hf]

/-! ### `gdhKindInitPrinLeg`, `gdhKindGenSpkLegH`, `gdhKindGenOpkLeg` -/

theorem kiLX_gdhKindInitPrinLeg_le {w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192) (K : ℕ)
    (stA : gdh1KeyActiveStateTy.denote) (u : ℕ) :
    kiLX w (by omega) (gdhKindInitPrinLeg K) (.cons stA (.cons u .nil)) ≤ 21000000 := by
  have hw0 : 0 < w := by omega
  unfold gdhKindInitPrinLeg initPrin1KeyActiveGdhB
  rw [kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl,
    kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl]
  rw [kiLX_ite hw0, kiEX_eq_zero_of_noOp w _ rfl _, Nat.zero_add]
  split_ifs
  · rw [kiLX_ret]; exact kiEX_le_of_noOp
  · rw [kiLX_letV_noOp hw0 _ _ rfl]
    refine kiLX_bindV_step hw0 _ _ _ 1442 20400000 21000000 (by decide)
      (by rw [kiLX_liftGdhComp, kiGX_gPrim hw0]; exact kiPX_sBytes32_le hw0 _)
      fun sk0 hsk0 => ?_
    rw [kiLSupp_liftGdhComp, kiGSupp_gPrim hw0] at hsk0
    have hsk32 : sk0.length ≤ 32 := (mem_kiPSupp_sBytes32_len hw0 _ hsk0).le
    refine kiLX_bindV_step hw0 _ _ _ 20300000 50000 20400000 (by decide)
      (by rw [kiLX_liftGdhComp, kiGX_gPrim hw0]; exact kiPX_qX25519Base_32_noOp hw0 hw192 _ _ hsk32)
      fun pk0 _ => ?_
    rw [kiLX_letV hw0, kiLX_letV_noOp hw0 _ _ rfl, kiLX_ret,
      kiEX_eq_zero_of_noOp w (.pair _ _) rfl _, Nat.add_zero]
    refine le_trans ?_ (show 46818 ≤ 50000 by decide)
    rw [kiEX_ite, kiEX_eq_zero_of_noOp w _ (by rfl) _, Nat.zero_add]
    exact Nat.max_le.mpr ⟨kiEX_litB_32_nil hw _, kiEX_le_of_noOp⟩

theorem mem_kiLSupp_gdhKindInitPrinLeg {w : ℕ} (hw : 0 < w) (K : ℕ)
    (stA : gdh1KeyActiveStateTy.denote) (u : ℕ)
    (hpa : ParamsShort stA.1.1.1) (hsm : KiSimShort stA.1.1.2) (hlog : KiLogShort stA.1.1.2)
    {out : keyIndRespTy.denote × gdh1KeyActiveStateTy.denote}
    (hy : out ∈ kiLSupp w hw (gdhKindInitPrinLeg K) (.cons stA (.cons u .nil))) :
    LegacyRespShort out.1 ∧ ParamsShort out.2.1.1.1 ∧ KiSimShort out.2.1.1.2 ∧
      KiLogShort out.2.1.1.2 := by
  unfold gdhKindInitPrinLeg initPrin1KeyActiveGdhB at hy
  have hy4 := mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _
    (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ hy)))
  rcases mem_kiLSupp_ite hw _ _ _ _ hy4 with ⟨_, ht⟩ | ⟨_, hf⟩
  · have ht' := mem_kiLSupp_ret hw _ _ ht; subst ht'; exact ⟨trivial, hpa, hsm, hlog⟩
  · obtain ⟨sk0, hsk0, hf1⟩ := mem_kiLSupp_bindV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ hf)
    rw [kiLSupp_liftGdhComp, kiGSupp_gPrim hw] at hsk0
    have hsk32 : sk0.length ≤ 32 := (mem_kiPSupp_sBytes32_len hw _ hsk0).le
    obtain ⟨pk0, hpk0, hf2⟩ := mem_kiLSupp_bindV hw _ _ _ hf1
    rw [kiLSupp_liftGdhComp, kiGSupp_gPrim hw] at hpk0
    have hpk32 : pk0.length ≤ 32 := mem_kiPSupp_qX25519Base_len hw _ _ hpk0
    have hr := mem_kiLSupp_ret hw _ _ (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ hf2))
    subst hr
    dsimp only [LegacyRespShort, KiSimShort, KiBaseShort, PrinEntryShort,
      rInitPrin, smUpd, smMk, stUpd, stMk, peMk, paUp,
      Expr.eval, eval_v_step, eval_v_zero]
    refine ⟨⟨ite_len_le hpa.2.2 hpk32, ite_len_le hpa.2.2 hpk32⟩,
      hpa, ⟨⟨?_, hsm.1.2.1, hsm.1.2.2.1, hsm.1.2.2.2.1, hsm.1.2.2.2.2⟩,
      hsm.2.1, hsm.2.2⟩, hlog⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · dsimp only [PrinEntryShort]
      refine ⟨ite_len_le (by dsimp only [litB, Expr.eval]; decide) hsk32,
        ite_len_le hpa.2.2 hpk32,
        ite_len_le (by dsimp only [litB, Expr.eval]; decide) hsk32,
        ite_len_le hpa.2.2 hpk32⟩
    · exact hsm.1.1 p hm

private theorem takeKB_eval_len_le (m k : ℕ+) {Γ : List PT}
    (e : Expr pqxdhOps Γ (B m)) (ρ : Env Γ) :
    ((takeKB m k e).eval ρ).length ≤ k.val := by
  change ((e.eval ρ).take k.val).length ≤ k.val
  exact List.length_take_le k.val (e.eval ρ)

private theorem kiEX_encEC_takeKB_32 (w : ℕ) {Γ : List PT}
    (e : Expr pqxdhOps Γ (B 32)) (ρ : Env Γ)
    (he0 : kiEX w e ρ = 0) (hlen : (e.eval ρ).length ≤ 32) :
    kiEX w (encEC (takeKB 32 32 e)) ρ ≤ 2564 := by
  rw [kiEX_encEC, kiEX_takeKB, he0]
  have ht := takeKB_eval_len_le 32 32 e ρ
  have hk : (32 : ℕ+).val = 32 := rfl
  omega

private theorem kiEX_encKEM_takeKB_1568 (w : ℕ) {Γ : List PT}
    (e : Expr pqxdhOps Γ (B 1568)) (ρ : Env Γ)
    (he0 : kiEX w e ρ = 0) (hlen : (e.eval ρ).length ≤ 1568) :
    kiEX w (encKEM (takeKB 1568 1568 e)) ρ ≤ 119300 := by
  rw [kiEX_encKEM, kiEX_takeKB, he0]
  have ht := takeKB_eval_len_le 1568 1568 e ρ
  have hk : (1568 : ℕ+).val = 1568 := rfl
  omega

private theorem encEC_takeKB_32_len_le {Γ : List PT}
    (e : Expr pqxdhOps Γ (B 32)) (ρ : Env Γ) :
    ((encEC (takeKB 32 32 e)).eval ρ).length ≤ 33 := by
  have ht := takeKB_eval_len_le 32 32 e ρ
  have hk : (32 : ℕ+).val = 32 := rfl
  change (TAG_EC_DJB :: (takeKB 32 32 e).eval ρ).length ≤ 33
  rw [List.length_cons]; omega

private theorem encKEM_takeKB_1568_len_le {Γ : List PT}
    (e : Expr pqxdhOps Γ (B 1568)) (ρ : Env Γ) :
    ((encKEM (takeKB 1568 1568 e)).eval ρ).length ≤ 1569 := by
  have ht := takeKB_eval_len_le 1568 1568 e ρ
  have hk : (1568 : ℕ+).val = 1568 := rfl
  change (TAG_KYBER_1024 :: (takeKB 1568 1568 e).eval ρ).length ≤ 1569
  rw [List.length_cons]; omega

private theorem kiPX_qSigSign_33_takeKB {w : ℕ} (hw0 : 0 < w) (hw192 : w ≤ 192) {Γ : List PT}
    (sk pk : Expr pqxdhOps Γ (B 32)) (r : Expr pqxdhOps Γ (B 64)) (ρ : Env Γ)
    (hsk : (sk.eval ρ).length ≤ 32) (hpk : (pk.eval ρ).length ≤ 32) (hr : (r.eval ρ).length ≤ 64)
    (hsk0 : legacyNoOpB sk = true) (hpk0 : legacyNoOpB pk = true) (hr0 : legacyNoOpB r = true) :
    kiPX w hw0 (qSigSign 33 (.pair sk (.pair (encEC (takeKB 32 32 pk)) r))) ρ ≤ 20600000 := by
  refine (kiPX_qSigSign_lin hw0 hw192 33 (by decide) _ ρ).trans ?_
  rw [kiEX_pair, kiEX_pair, kiEX_eq_zero_of_noOp w sk hsk0 ρ, kiEX_eq_zero_of_noOp w r hr0 ρ,
    Nat.zero_add, Nat.add_zero]
  have hx := kiEX_encEC_takeKB_32 w pk ρ (kiEX_eq_zero_of_noOp w pk hpk0 ρ) hpk
  have hl := encEC_takeKB_32_len_le pk ρ
  dsimp only [Expr.eval] at hl ⊢
  omega

private theorem kiPX_qSigSign_1569_takeKB {w : ℕ} (hw0 : 0 < w) (hw192 : w ≤ 192) {Γ : List PT}
    (sk : Expr pqxdhOps Γ (B 32)) (pk : Expr pqxdhOps Γ (B 1568)) (r : Expr pqxdhOps Γ (B 64))
    (ρ : Env Γ)
    (hsk : (sk.eval ρ).length ≤ 32) (hpk : (pk.eval ρ).length ≤ 1568) (hr : (r.eval ρ).length ≤ 64)
    (hsk0 : legacyNoOpB sk = true) (hpk0 : legacyNoOpB pk = true) (hr0 : legacyNoOpB r = true) :
    kiPX w hw0 (qSigSign 1569 (.pair sk (.pair (encKEM (takeKB 1568 1568 pk)) r))) ρ ≤ 24100000 := by
  refine (kiPX_qSigSign_lin hw0 hw192 1569 (by decide) _ ρ).trans ?_
  rw [kiEX_pair, kiEX_pair, kiEX_eq_zero_of_noOp w sk hsk0 ρ, kiEX_eq_zero_of_noOp w r hr0 ρ,
    Nat.zero_add, Nat.add_zero]
  have hx := kiEX_encKEM_takeKB_1568 w pk ρ (kiEX_eq_zero_of_noOp w pk hpk0 ρ) hpk
  have hl := encKEM_takeKB_1568_len_le pk ρ
  dsimp only [Expr.eval] at hl ⊢
  omega

private theorem kiLX_sigChalQ_33_takeKB {w : ℕ} (hw0 : 0 < w) (hw192 : w ≤ 192) {Γ : List PT}
    (pk : Expr pqxdhOps Γ (B 32)) (ρ : Env Γ) (hpk : (pk.eval ρ).length ≤ 32)
    (hpk0 : legacyNoOpB pk = true) :
    kiLX w hw0 (sigChalQ_dsl 33 (encEC (takeKB 32 32 pk))) ρ ≤ 20300000 := by
  refine (kiLX_sigChalQ_dsl_lin hw0 hw192 33 (by decide) _ ρ).trans ?_
  have hx := kiEX_encEC_takeKB_32 w pk ρ (kiEX_eq_zero_of_noOp w pk hpk0 ρ) hpk
  have hl := encEC_takeKB_32_len_le pk ρ
  omega

private theorem kiLX_sigChalQ_1569_takeKB {w : ℕ} (hw0 : 0 < w) (hw192 : w ≤ 192) {Γ : List PT}
    (pk : Expr pqxdhOps Γ (B 1568)) (ρ : Env Γ) (hpk : (pk.eval ρ).length ≤ 1568)
    (hpk0 : legacyNoOpB pk = true) :
    kiLX w hw0 (sigChalQ_dsl 1569 (encKEM (takeKB 1568 1568 pk))) ρ ≤ 24000000 := by
  refine (kiLX_sigChalQ_dsl_lin hw0 hw192 1569 (by decide) _ ρ).trans ?_
  have hx := kiEX_encKEM_takeKB_1568 w pk ρ (kiEX_eq_zero_of_noOp w pk hpk0 ρ) hpk
  have hl := encKEM_takeKB_1568_len_le pk ρ
  omega

private theorem kiPX_qSigVerify_33_takeKB {w : ℕ} (hw0 : 0 < w) (hw192 : w ≤ 192) {Γ : List PT}
    (pk m : Expr pqxdhOps Γ (B 32)) (sig : Expr pqxdhOps Γ (B 64)) (ρ : Env Γ)
    (hpk : (pk.eval ρ).length ≤ 32) (hm : (m.eval ρ).length ≤ 32) (hsig : (sig.eval ρ).length ≤ 64)
    (hpk0 : legacyNoOpB pk = true) (hm0 : legacyNoOpB m = true) (hsig0 : legacyNoOpB sig = true) :
    kiPX w hw0 (qSigVerify 33 (.pair pk (.pair (encEC (takeKB 32 32 m)) sig))) ρ ≤ 3900000 := by
  refine (kiPX_qSigVerify_lin hw0 hw192 33 (by decide) _ ρ).trans ?_
  rw [kiEX_pair, kiEX_pair, kiEX_eq_zero_of_noOp w pk hpk0 ρ, kiEX_eq_zero_of_noOp w sig hsig0 ρ,
    Nat.zero_add, Nat.add_zero]
  have hx := kiEX_encEC_takeKB_32 w m ρ (kiEX_eq_zero_of_noOp w m hm0 ρ) hm
  have hl := encEC_takeKB_32_len_le m ρ
  dsimp only [Expr.eval] at hl ⊢
  omega

private theorem kiPX_qSigVerify_1569_takeKB {w : ℕ} (hw0 : 0 < w) (hw192 : w ≤ 192) {Γ : List PT}
    (pk : Expr pqxdhOps Γ (B 32)) (m : Expr pqxdhOps Γ (B 1568)) (sig : Expr pqxdhOps Γ (B 64))
    (ρ : Env Γ)
    (hpk : (pk.eval ρ).length ≤ 32) (hm : (m.eval ρ).length ≤ 1568) (hsig : (sig.eval ρ).length ≤ 64)
    (hpk0 : legacyNoOpB pk = true) (hm0 : legacyNoOpB m = true) (hsig0 : legacyNoOpB sig = true) :
    kiPX w hw0 (qSigVerify 1569 (.pair pk (.pair (encKEM (takeKB 1568 1568 m)) sig))) ρ ≤ 5700000 := by
  refine (kiPX_qSigVerify_lin hw0 hw192 1569 (by decide) _ ρ).trans ?_
  rw [kiEX_pair, kiEX_pair, kiEX_eq_zero_of_noOp w pk hpk0 ρ, kiEX_eq_zero_of_noOp w sig hsig0 ρ,
    Nat.zero_add, Nat.add_zero]
  have hx := kiEX_encKEM_takeKB_1568 w m ρ (kiEX_eq_zero_of_noOp w m hm0 ρ) hm
  have hl := encKEM_takeKB_1568_len_le m ρ
  dsimp only [Expr.eval] at hl ⊢
  omega

theorem kiGX_genSpkGdhActiveBH_le {w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192) (K : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat .nat)) (ρ : Env Δ)
    (hpa : ParamsShort ((v pa).eval ρ)) (hbSt : KiBaseShort ((v bSt).eval ρ)) :
    kiGX w (by omega) (genSpkGdhActiveBH K pa sm bSt x) ρ ≤ 107000000 := by
  have hw0 : 0 < w := by omega
  unfold genSpkGdhActiveBH
  rw [kiGX_ite hw0, kiEX_eq_zero_of_noOp w _ rfl _, Nat.zero_add]
  split_ifs
  · rw [kiGX_ret]; exact kiEX_le_of_noOp
  · rw [kiGX_caseOptV hw0, kiEX_eq_zero_of_noOp w _ rfl _, Nat.zero_add]
    rcases hue_eq : (eFind K (stPrin (v bSt)) fun p => natEq (.fst (v p)) (.fst (v x))).eval ρ with
      _ | ue
    · dsimp only [Option.elim]; rw [kiGX_ret]; exact kiEX_le_of_noOp
    · dsimp only [Option.elim]
      have hueS : PrinEntryShort ue.2 := hbSt.1 ue (mem_of_eFind_eval_some K _ _ _ hue_eq)
      rw [kiGX_letV hw0, kiEX_eq_zero_of_noOp w _ rfl _, Nat.zero_add]
      refine kiGX_bindV_step hw0 _ _ _ 1442 106990000 107000000 (by decide) ?_
        fun spkSkRaw hsk => ?_
      · rw [kiGX_gPrim hw0]; exact kiPX_sBytes32_le hw0 _
      · rw [kiGSupp_gPrim hw0] at hsk
        have hsk32 : spkSkRaw.length ≤ 32 := (mem_kiPSupp_sBytes32_len hw0 _ hsk).le
        refine kiGX_bindV_step hw0 _ _ _ 20300000 86600000 106990000 (by decide) ?_
          fun spkPkRaw hpk => ?_
        · rw [kiGX_gPrim hw0]; exact kiPX_qX25519Base_32_noOp hw0 hw192 _ _ hsk32
        · rw [kiGSupp_gPrim hw0] at hpk
          have hpk32 : spkPkRaw.length ≤ 32 := mem_kiPSupp_qX25519Base_len hw0 _ _ hpk
          rw [kiGX_letV hw0, kiGX_letV hw0]
          have hpa21 : ((v pa).eval ρ).2.1.length ≤ 32 := hpa.2.1
          refine (Nat.add_le_add
            (by rw [kiEX_ite, kiEX_eq_zero_of_noOp w _ (by rfl) _, Nat.zero_add]
                exact Nat.max_le.mpr ⟨kiEX_litB_32_nil hw _, kiEX_le_of_noOp⟩)
            (Nat.add_le_add (show kiEX w _ _ ≤ 0 from kiEX_le_of_noOp) ?_)).trans
            (show 46818 + (0 + 86510000) ≤ 86600000 by decide)
          refine kiGX_bindV_step hw0 _ _ _ 5500 86500000 86510000 (by decide) ?_
            fun rSpk hrSpk => ?_
          · rw [kiGX_gPrim hw0]; exact kiPX_sRandom64_le hw0 _
          · rw [kiGSupp_gPrim hw0] at hrSpk
            have hrSpk64 : rSpk.length = 64 := mem_kiPSupp_sRandom64_len hw0 _ hrSpk
            refine kiGX_bindV_step hw0 _ _ _ 20600000 65900000 86500000 (by decide) ?_
              fun spkSig _ => ?_
            · rw [kiGX_gPrim hw0]
              apply kiPX_qSigSign_33_takeKB hw0 hw192
              · dsimp only [peSecIKAsign, Expr.eval, eval_v_zero, eval_v_step]
                exact hueS.2.2.1
              · dsimp only [paV, Expr.eval, eval_v_zero, eval_v_step]
                exact ite_len_le hpa21 hpk32
              · dsimp only [Expr.eval, eval_v_zero, eval_v_step]
                exact hrSpk64.le
              · rfl
              · rfl
              · rfl
            · refine kiGX_bindV_step hw0 _ _ _ 5500 65890000 65900000 (by decide) ?_
                fun seed hseed => ?_
              · rw [kiGX_gPrim hw0]; exact kiPX_sRandom64_le hw0 _
              · rw [kiGSupp_gPrim hw0] at hseed
                have hseed64 : seed.length ≤ 64 := (mem_kiPSupp_sRandom64_len hw0 _ hseed).le
                refine kiGX_bindV_step hw0 _ _ _ 41300000 24500000 65890000 (by decide) ?_
                  fun kp hkp => ?_
                · rw [kiGX_gPrim hw0]; exact kiPX_qKemKeyGen_64_noOp hw0 hw192 _ _ hseed64
                · rw [kiGSupp_gPrim hw0] at hkp
                  obtain ⟨hkp1, _⟩ := mem_kiPSupp_qKemKeyGen_len hw0 _ _ hkp
                  refine kiGX_bindV_step hw0 _ _ _ 5500 24200000 24500000 (by decide) ?_
                    fun rPq hrPq => ?_
                  · rw [kiGX_gPrim hw0]; exact kiPX_sRandom64_le hw0 _
                  · rw [kiGSupp_gPrim hw0] at hrPq
                    have hrPq64 : rPq.length = 64 := mem_kiPSupp_sRandom64_len hw0 _ hrPq
                    refine kiGX_bindV_step hw0 _ _ _ 24100000 100 24200000 (by decide) ?_
                      fun pqSigV _ => ?_
                    · rw [kiGX_gPrim hw0]
                      apply kiPX_qSigSign_1569_takeKB hw0 hw192
                      · dsimp only [peSecIKAsign, Expr.eval, eval_v_zero, eval_v_step]
                        exact hueS.2.2.1
                      · dsimp only [Expr.eval, eval_v_zero, eval_v_step]
                        exact hkp1
                      · dsimp only [Expr.eval, eval_v_zero, eval_v_step]
                        exact hrPq64.le
                      · rfl
                      · rfl
                      · rfl
                    · rw [kiGX_ret]
                      dsimp only [rBundle, buMk, peIkAPk, smUpd, smMk, smFgL,
                        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.smRaw, smLog, smPows,
                        stUpd, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stMk,
                        stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb,
                        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stRo,
                        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stAdv,
                        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stSecb, sbMk]
                      simp only [kiEX_inr, kiEX_inl, kiEX_pair, kiEX_u32OfNat, kiEX_snd, kiEX_fst,
                        kiEX_v, kiEX_none, kiEX_cons, kiEX_bool]
                      decide

theorem mem_kiGSupp_genSpkGdhActiveBH {w : ℕ} (hw : 0 < w) (K : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat .nat)) (ρ : Env Δ)
    (heq_base : (v bSt).eval ρ = ((v sm).eval ρ).1)
    (hpa : ParamsShort ((v pa).eval ρ)) (hsm : KiSimShort ((v sm).eval ρ))
    (hlog : KiLogShort ((v sm).eval ρ))
    {out : keyIndRespTy.denote × simTy.denote}
    (hy : out ∈ kiGSupp w hw (genSpkGdhActiveBH K pa sm bSt x) ρ) :
    LegacyRespShort out.1 ∧ KiSimShort out.2 ∧ KiLogShort out.2 := by
  unfold genSpkGdhActiveBH at hy
  have hb0 : KiBaseShort ((v bSt).eval ρ) := heq_base ▸ hsm.1
  rcases mem_kiGSupp_ite hw _ _ _ _ hy with ⟨_, ht⟩ | ⟨_, hf⟩
  · have ht' := mem_kiGSupp_ret hw _ _ ht; subst ht'; exact ⟨trivial, hsm, hlog⟩
  · rcases mem_kiGSupp_caseOptV hw _ _ _ _ hf with ⟨_, hn⟩ | ⟨ue, hue_eq, hs⟩
    · have hn' := mem_kiGSupp_ret hw _ _ hn; subst hn'; exact ⟨trivial, hsm, hlog⟩
    · have hueS : PrinEntryShort ue.2 := hb0.1 ue (mem_of_eFind_eval_some K _ _ _ hue_eq)
      obtain ⟨spkSkRaw, hsk, hs1⟩ := mem_kiGSupp_bindV hw _ _ _ (mem_kiGSupp_letV hw _ _ _ hs)
      rw [kiGSupp_gPrim hw] at hsk
      have hsk32 : spkSkRaw.length ≤ 32 := (mem_kiPSupp_sBytes32_len hw _ hsk).le
      obtain ⟨spkPkRaw, hpk, hs2⟩ := mem_kiGSupp_bindV hw _ _ _ hs1
      rw [kiGSupp_gPrim hw] at hpk
      have hpk32 : spkPkRaw.length ≤ 32 := mem_kiPSupp_qX25519Base_len hw _ _ hpk
      have hs3 := mem_kiGSupp_letV hw _ _ _ (mem_kiGSupp_letV hw _ _ _ hs2)
      obtain ⟨rSpk, _, hs4⟩ := mem_kiGSupp_bindV hw _ _ _ hs3
      obtain ⟨spkSig, hsig1, hs5⟩ := mem_kiGSupp_bindV hw _ _ _ hs4
      rw [kiGSupp_gPrim hw] at hsig1
      have hsig1_64 := mem_kiPSupp_qSigSign_len hw 33 _ _ hsig1
      obtain ⟨seed, _, hs6⟩ := mem_kiGSupp_bindV hw _ _ _ hs5
      obtain ⟨kp, hkp, hs7⟩ := mem_kiGSupp_bindV hw _ _ _ hs6
      rw [kiGSupp_gPrim hw] at hkp
      obtain ⟨hkp1, hkp2⟩ := mem_kiPSupp_qKemKeyGen_len hw _ _ hkp
      obtain ⟨rPq, _, hs8⟩ := mem_kiGSupp_bindV hw _ _ _ hs7
      obtain ⟨pqSigV, hsig2, hret⟩ := mem_kiGSupp_bindV hw _ _ _ hs8
      rw [kiGSupp_gPrim hw] at hsig2
      have hsig2_64 := mem_kiPSupp_qSigSign_len hw 1569 _ _ hsig2
      have hr := mem_kiGSupp_ret hw _ _ hret; subst hr
      dsimp only [LegacyRespShort, BundleValShort, KiSimShort, KiBaseShort, SpkEntryShort,
        rBundle, buMk, smUpd, smMk, stUpd, stMk, sbMk, paV,
        Expr.eval, eval_v_step, eval_v_zero]
      refine ⟨⟨hueS.2.1, ite_len_le hpa.2.1 hpk32, hsig1_64, (fun _ h => nomatch h), hkp1, hsig2_64⟩,
        ⟨⟨hb0.1, ?_, hb0.2.2.1, hb0.2.2.2.1, hb0.2.2.2.2⟩, hsm.2.1, hsm.2.2⟩, hlog⟩
      intro b0 hb_mem
      rcases List.mem_cons.mp hb_mem with rfl | hm
      · dsimp only [SpkEntryShort]
        exact ⟨ite_len_le (by dsimp only [litB, Expr.eval]; decide) hsk32,
          ite_len_le hpa.2.1 hpk32, hsig1_64, hkp2, hkp1, hsig2_64⟩
      · exact hb0.2.1 b0 hm

theorem kiLX_gdhKindGenSpkLegH_le {w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192) (K : ℕ)
    (stA : gdh1KeyActiveStateTy.denote) (x : ℕ × ℕ)
    (hpa : ParamsShort stA.1.1.1) (hsm : KiSimShort stA.1.1.2) :
    kiLX w (by omega) (gdhKindGenSpkLegH K) (.cons stA (.cons x .nil)) ≤ 110000000 := by
  have hw0 : 0 < w := by omega
  unfold gdhKindGenSpkLegH genSpk1KeyActiveGdhBH
  rw [kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl,
    kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl]
  rw [kiLX_ite hw0, kiEX_eq_zero_of_noOp w _ rfl _, Nat.zero_add]
  split_ifs with htp
  · rw [kiLX_ite hw0, kiEX_eq_zero_of_noOp w _ rfl _, Nat.zero_add]
    split_ifs
    · rw [kiLX_ret]; exact kiEX_le_of_noOp
    · rw [kiLX_caseOptV hw0, kiEX_eq_zero_of_noOp w _ rfl _, Nat.zero_add]
      generalize hue_eq : (eFind K _ _).eval _ = ueOpt
      rcases ueOpt with _ | ue
      · dsimp only [Option.elim]; rw [kiLX_ret]; exact kiEX_le_of_noOp
      · dsimp only [Option.elim]
        rw [kiLX_ite hw0, kiEX_eq_zero_of_noOp w _ rfl _, Nat.zero_add]
        split_ifs
        · rw [kiLX_ret]; exact kiEX_le_of_noOp
        · rw [kiLX_letV hw0, kiEX_eq_zero_of_noOp w _ rfl _, Nat.zero_add]
          refine kiLX_bindV_step hw0 _ _ _ 1442 109000000 110000000 (by decide) ?_
            fun spkSkRaw hsk => ?_
          · rw [kiLX_liftGdhComp, kiGX_gPrim hw0]; exact kiPX_sBytes32_le hw0 _
          · rw [kiLSupp_liftGdhComp, kiGSupp_gPrim hw0] at hsk
            have hsk32 : spkSkRaw.length ≤ 32 := (mem_kiPSupp_sBytes32_len hw0 _ hsk).le
            refine kiLX_bindV_step hw0 _ _ _ 20300000 88600000 109000000 (by decide) ?_
              fun spkPkRaw hpk => ?_
            · rw [kiLX_liftGdhComp, kiGX_gPrim hw0]
              exact kiPX_qX25519Base_32_noOp hw0 hw192 _ _ hsk32
            · rw [kiLSupp_liftGdhComp, kiGSupp_gPrim hw0] at hpk
              have hpk32 : spkPkRaw.length ≤ 32 := mem_kiPSupp_qX25519Base_len hw0 _ _ hpk
              rw [kiLX_letV hw0, kiLX_letV hw0]
              have hpa21 : stA.1.1.1.2.1.length ≤ 32 := hpa.2.1
              refine (Nat.add_le_add
                (by rw [kiEX_ite, kiEX_eq_zero_of_noOp w _ (by rfl) _, Nat.zero_add]
                    exact Nat.max_le.mpr ⟨kiEX_litB_32_nil hw _, kiEX_le_of_noOp⟩)
                (Nat.add_le_add (show kiEX w _ _ ≤ 0 from kiEX_le_of_noOp) ?_)).trans
                (show 46818 + (0 + 88510000) ≤ 88600000 by decide)
              refine kiLX_bindV_step hw0 _ _ _ 20300000 68200000 88510000 (by decide) ?_
                fun spkSig _ => ?_
              · apply kiLX_sigChalQ_33_takeKB hw0 hw192
                · dsimp only [paV, Expr.eval, eval_v_zero, eval_v_step]
                  exact ite_len_le hpa21 hpk32
                · rfl
              · refine kiLX_bindV_step hw0 _ _ _ 5500 68190000 68200000 (by decide) ?_
                  fun seed hseed => ?_
                · rw [kiLX_liftGdhComp, kiGX_gPrim hw0]; exact kiPX_sRandom64_le hw0 _
                · rw [kiLSupp_liftGdhComp, kiGSupp_gPrim hw0] at hseed
                  have hseed64 : seed.length ≤ 64 := (mem_kiPSupp_sRandom64_len hw0 _ hseed).le
                  refine kiLX_bindV_step hw0 _ _ _ 41300000 26800000 68190000 (by decide) ?_
                    fun kp hkp => ?_
                  · rw [kiLX_liftGdhComp, kiGX_gPrim hw0]
                    exact kiPX_qKemKeyGen_64_noOp hw0 hw192 _ _ hseed64
                  · rw [kiLSupp_liftGdhComp, kiGSupp_gPrim hw0] at hkp
                    obtain ⟨hkp1, _⟩ := mem_kiPSupp_qKemKeyGen_len hw0 _ _ hkp
                    refine kiLX_bindV_step hw0 _ _ _ 24000000 100 26800000 (by decide) ?_
                      fun pqSigV _ => ?_
                    · apply kiLX_sigChalQ_1569_takeKB hw0 hw192
                      · dsimp only [Expr.eval, eval_v_zero, eval_v_step]
                        exact hkp1
                      · rfl
                    · rw [kiLX_ret]
                      dsimp only [rBundle, buMk, peIkAPk, smUpd, smMk, smFgL,
                        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.smRaw, smLog, smPows,
                        stUpd, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stMk,
                        stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb,
                        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stRo,
                        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stAdv,
                        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stSecb, sbMk]
                      simp only [kiEX_inr, kiEX_inl, kiEX_pair, kiEX_u32OfNat, kiEX_snd, kiEX_fst,
                        kiEX_v, kiEX_none, kiEX_cons, kiEX_bool, kiEX_subE, kiEX_nat]
                      decide
  · refine kiLX_bindV_step hw0 _ _ _ 107000000 0 110000000 (by decide) ?_
      fun _ _ => by rw [kiLX_ret]; exact kiEX_le_of_noOp
    rw [kiLX_liftGdhComp]
    exact kiGX_genSpkGdhActiveBH_le hw hw192 K _ _ _ _ _ hpa hsm.1

theorem mem_kiLSupp_gdhKindGenSpkLegH {w : ℕ} (hw : 0 < w) (K : ℕ)
    (stA : gdh1KeyActiveStateTy.denote) (x : ℕ × ℕ)
    (hpa : ParamsShort stA.1.1.1) (hsm : KiSimShort stA.1.1.2) (hlog : KiLogShort stA.1.1.2)
    {out : keyIndRespTy.denote × gdh1KeyActiveStateTy.denote}
    (hy : out ∈ kiLSupp w hw (gdhKindGenSpkLegH K) (.cons stA (.cons x .nil))) :
    LegacyRespShort out.1 ∧ ParamsShort out.2.1.1.1 ∧ KiSimShort out.2.1.1.2 ∧
      KiLogShort out.2.1.1.2 := by
  unfold gdhKindGenSpkLegH genSpk1KeyActiveGdhBH at hy
  have hy5 := mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _
    (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ hy))))
  rcases mem_kiLSupp_ite hw _ _ _ _ hy5 with ⟨_, htp⟩ | ⟨_, hntp⟩
  · rcases mem_kiLSupp_ite hw _ _ _ _ htp with ⟨_, hdup⟩ | ⟨_, hnodup⟩
    · have hr := mem_kiLSupp_ret hw _ _ hdup; subst hr; exact ⟨trivial, hpa, hsm, hlog⟩
    · rcases mem_kiLSupp_caseOptV hw _ _ _ _ hnodup with ⟨_, hn⟩ | ⟨ue, hue_eq, hs⟩
      · have hr := mem_kiLSupp_ret hw _ _ hn; subst hr; exact ⟨trivial, hpa, hsm, hlog⟩
      · rcases mem_kiLSupp_ite hw _ _ _ _ hs with ⟨_, hzero⟩ | ⟨_, hpos⟩
        · have hr := mem_kiLSupp_ret hw _ _ hzero; subst hr; exact ⟨trivial, hpa, hsm, hlog⟩
        · have hueS : PrinEntryShort ue.2 := hsm.1.1 ue (mem_of_eFind_eval_some K _ _ _ hue_eq)
          obtain ⟨spkSkRaw, hsk, hs1⟩ := mem_kiLSupp_bindV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ hpos)
          rw [kiLSupp_liftGdhComp, kiGSupp_gPrim hw] at hsk
          have hsk32 : spkSkRaw.length ≤ 32 := (mem_kiPSupp_sBytes32_len hw _ hsk).le
          obtain ⟨spkPkRaw, hpk, hs2⟩ := mem_kiLSupp_bindV hw _ _ _ hs1
          rw [kiLSupp_liftGdhComp, kiGSupp_gPrim hw] at hpk
          have hpk32 : spkPkRaw.length ≤ 32 := mem_kiPSupp_qX25519Base_len hw _ _ hpk
          have hs3 := mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ hs2)
          obtain ⟨spkSig, hsig1, hs4⟩ := mem_kiLSupp_bindV hw _ _ _ hs3
          have hsig1_64 := mem_kiLSupp_sigChalQ_dsl_len hw 33 _ _ hsig1
          obtain ⟨seed, _, hs5⟩ := mem_kiLSupp_bindV hw _ _ _ hs4
          obtain ⟨kp, hkp, hs6⟩ := mem_kiLSupp_bindV hw _ _ _ hs5
          rw [kiLSupp_liftGdhComp, kiGSupp_gPrim hw] at hkp
          obtain ⟨hkp1, hkp2⟩ := mem_kiPSupp_qKemKeyGen_len hw _ _ hkp
          obtain ⟨pqSigV, hsig2, hret⟩ := mem_kiLSupp_bindV hw _ _ _ hs6
          have hsig2_64 := mem_kiLSupp_sigChalQ_dsl_len hw 1569 _ _ hsig2
          have hr := mem_kiLSupp_ret hw _ _ hret; subst hr
          dsimp only [LegacyRespShort, BundleValShort, KiSimShort, KiBaseShort, SpkEntryShort,
            rBundle, buMk, smUpd, smMk, stUpd, stMk, sbMk, paV,
            Expr.eval, eval_v_step, eval_v_zero]
          refine ⟨⟨hueS.2.1, ite_len_le hpa.2.1 hpk32, hsig1_64, (fun _ h => nomatch h), hkp1, hsig2_64⟩, hpa,
            ⟨⟨hsm.1.1, ?_, hsm.1.2.2.1, hsm.1.2.2.2.1, hsm.1.2.2.2.2⟩, hsm.2.1, hsm.2.2⟩, hlog⟩
          intro b0 hb_mem
          rcases List.mem_cons.mp hb_mem with rfl | hm
          · dsimp only [SpkEntryShort]
            exact ⟨ite_len_le (by dsimp only [litB, Expr.eval]; decide) hsk32,
              ite_len_le hpa.2.1 hpk32, hsig1_64, hkp2, hkp1, hsig2_64⟩
          · exact hsm.1.2.1 b0 hm
  · obtain ⟨res, hres, hret⟩ := mem_kiLSupp_bindV hw _ _ _ hntp
    have hr := mem_kiLSupp_ret hw _ _ hret; subst hr
    rw [kiLSupp_liftGdhComp] at hres
    have hgen : LegacyRespShort res.1 ∧ KiSimShort res.2 ∧ KiLogShort res.2 := by
      refine mem_kiGSupp_genSpkGdhActiveBH hw K _ _ _ _ _ rfl ?_ ?_ ?_ hres
      · exact hpa
      · exact hsm
      · exact hlog
    exact ⟨hgen.1, hpa, hgen.2.1, hgen.2.2⟩

theorem kiLX_gdhKindGenOpkLeg_le {w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192) (K : ℕ)
    (stA : gdh1KeyActiveStateTy.denote) (x : ℕ × ℕ × ℕ) :
    kiLX w (by omega) (gdhKindGenOpkLeg K) (.cons stA (.cons x .nil)) ≤ 21000000 := by
  have hw0 : 0 < w := by omega
  unfold gdhKindGenOpkLeg genOpkActiveGdhB
  rw [kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl,
    kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl]
  rw [kiLX_ite hw0, kiEX_eq_zero_of_noOp w _ rfl _, Nat.zero_add]
  split_ifs
  · rw [kiLX_ret]; exact kiEX_le_of_noOp
  · rw [kiLX_letV_noOp hw0 _ _ rfl]
    refine kiLX_bindV_step hw0 _ _ _ 1442 20400000 21000000 (by decide)
      (by rw [kiLX_liftGdhComp, kiGX_gPrim hw0]; exact kiPX_sBytes32_le hw0 _)
      fun opkSkRaw hsk => ?_
    rw [kiLSupp_liftGdhComp, kiGSupp_gPrim hw0] at hsk
    have hsk32 : opkSkRaw.length ≤ 32 := (mem_kiPSupp_sBytes32_len hw0 _ hsk).le
    refine kiLX_bindV_step hw0 _ _ _ 20300000 50000 20400000 (by decide)
      (by rw [kiLX_liftGdhComp, kiGX_gPrim hw0]; exact kiPX_qX25519Base_32_noOp hw0 hw192 _ _ hsk32)
      fun _ _ => ?_
    rw [kiLX_letV hw0, kiLX_letV_noOp hw0 _ _ rfl, kiLX_ret,
      kiEX_eq_zero_of_noOp w (.pair _ _) rfl _, Nat.add_zero]
    refine le_trans ?_ (show 46818 ≤ 50000 by decide)
    rw [kiEX_ite, kiEX_eq_zero_of_noOp w _ (by rfl) _, Nat.zero_add]
    exact Nat.max_le.mpr ⟨kiEX_litB_32_nil hw _, kiEX_le_of_noOp⟩

theorem mem_kiLSupp_gdhKindGenOpkLeg {w : ℕ} (hw : 0 < w) (K : ℕ)
    (stA : gdh1KeyActiveStateTy.denote) (x : ℕ × ℕ × ℕ)
    (hpa : ParamsShort stA.1.1.1) (hsm : KiSimShort stA.1.1.2) (hlog : KiLogShort stA.1.1.2)
    {out : keyIndRespTy.denote × gdh1KeyActiveStateTy.denote}
    (hy : out ∈ kiLSupp w hw (gdhKindGenOpkLeg K) (.cons stA (.cons x .nil))) :
    LegacyRespShort out.1 ∧ ParamsShort out.2.1.1.1 ∧ KiSimShort out.2.1.1.2 ∧
      KiLogShort out.2.1.1.2 := by
  unfold gdhKindGenOpkLeg genOpkActiveGdhB at hy
  have hy4 := mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _
    (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ hy)))
  rcases mem_kiLSupp_ite hw _ _ _ _ hy4 with ⟨_, ht⟩ | ⟨_, hf⟩
  · have ht' := mem_kiLSupp_ret hw _ _ ht; subst ht'; exact ⟨trivial, hpa, hsm, hlog⟩
  · obtain ⟨opkSkRaw, hsk, hf1⟩ := mem_kiLSupp_bindV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ hf)
    rw [kiLSupp_liftGdhComp, kiGSupp_gPrim hw] at hsk
    have hsk32 : opkSkRaw.length ≤ 32 := (mem_kiPSupp_sBytes32_len hw _ hsk).le
    obtain ⟨opkPkRaw, hpk, hf2⟩ := mem_kiLSupp_bindV hw _ _ _ hf1
    rw [kiLSupp_liftGdhComp, kiGSupp_gPrim hw] at hpk
    have hpk32 : opkPkRaw.length ≤ 32 := mem_kiPSupp_qX25519Base_len hw _ _ hpk
    have hr := mem_kiLSupp_ret hw _ _ (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ hf2))
    subst hr
    dsimp only [LegacyRespShort, KiSimShort, KiBaseShort, OpkEntryShort,
      rPk, smUpd, smMk, stUpd, stMk, oeMk, paV,
      Expr.eval, eval_v_step, eval_v_zero]
    refine ⟨ite_len_le hpa.2.1 hpk32,
      hpa, ⟨⟨hsm.1.1, hsm.1.2.1, ?_, hsm.1.2.2.2.1, hsm.1.2.2.2.2⟩,
      hsm.2.1, hsm.2.2⟩, hlog⟩
    intro o ho_mem
    rcases List.mem_cons.mp ho_mem with rfl | hm
    · dsimp only [OpkEntryShort]
      exact ⟨ite_len_le (by dsimp only [litB, Expr.eval]; decide) hsk32,
        ite_len_le hpa.2.1 hpk32⟩
    · exact hsm.1.2.2.1 o hm

/-! ### `gdhKindInitiateSessLegH` (`initiateGdhActiveShadowInnerBH`) -/

private abbrev GInitBuCtx (Δ : List PT) : List PT := preKeyBundleTy :: Δ
private abbrev GInitSidCtx (Δ : List PT) : List PT := _root_.SignalPqxdh.LegacyCosted.sidT :: GInitBuCtx Δ
private abbrev GInitUeCtx (Δ : List PT) : List PT := .prod .nat principalEntryTy :: GInitSidCtx Δ
private abbrev GInitBp8Ctx (Δ : List PT) : List PT :=
  .prod (B 32) (.prod (B 32) (.opt (B 32))) :: GInitUeCtx Δ
private abbrev GInitIkP8Ctx (Δ : List PT) : List PT := B 32 :: GInitBp8Ctx Δ
private abbrev GInitSpkP8Ctx (Δ : List PT) : List PT := B 32 :: GInitIkP8Ctx Δ
private abbrev GInitBpCtx (Δ : List PT) : List PT := .opt (B 32) :: GInitSpkP8Ctx Δ
private abbrev GInitIsTECtx (Δ : List PT) : List PT := .bool :: .bool :: GInitBpCtx Δ
private abbrev GInitEkSkRawCtx (Δ : List PT) : List PT := B 32 :: GInitIsTECtx Δ
private abbrev GInitCoinsCtx (Δ : List PT) : List PT := B 32 :: GInitEkSkRawCtx Δ
private abbrev GInitV2Ctx (Δ : List PT) : List PT := .bool :: .bool :: B 32 :: GInitCoinsCtx Δ
private abbrev GInitKrCtx (Δ : List PT) : List PT :=
  .prod (B 32) (B 1568) :: .opt (.prod (B 32) (B 1568)) :: GInitV2Ctx Δ
private abbrev GInitEkSkCtx (Δ : List PT) : List PT := B 32 :: B 32 :: GInitKrCtx Δ
private abbrev GInitTailCtx (Δ : List PT) : List PT := B 32 :: GInitEkSkCtx Δ
private abbrev GInitP1Ctx (Δ : List PT) : List PT := fgPosTy :: B 32 :: GInitTailCtx Δ
private abbrev GInitP2Ctx (Δ : List PT) : List PT := fgPosTy :: GInitP1Ctx Δ
private abbrev GInitP3Ctx (Δ : List PT) : List PT := fgPosTy :: GInitP2Ctx Δ
private abbrev GInitP4Ctx (Δ : List PT) : List PT := .opt fgPosTy :: GInitP3Ctx Δ
private abbrev GInitPostPosCtx (Δ : List PT) : List PT := B 32 :: GInitP4Ctx Δ
private abbrev GInitPatchRCtx (Δ : List PT) : List PT :=
  .prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy) :: GInitPostPosCtx Δ
private abbrev GInitDkRealCtx (Δ : List PT) : List PT := drKeyTy :: GInitPatchRCtx Δ
private abbrev GInitFgLCtx (Δ : List PT) : List PT := .list fgPatchEntryTy :: GInitDkRealCtx Δ
private abbrev GInitFgShCtx (Δ : List PT) : List PT := fgSessCtrTy :: GInitFgLCtx Δ
private abbrev GInitHdrCtx (Δ : List PT) : List PT := handshakeHdrTy :: GInitFgShCtx Δ

private abbrev GInitSInitCtx (Δ : List PT) : List PT :=
  keyIndSessionEntryTy ::
    (.prod .bool (.prod .bool .bool)) ::
    (.opt .nat) ::
    GInitHdrCtx Δ

private theorem kiGX_initActRandFin_le {S : Setup} {w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (f : KeyIndKFuels) (hasOpk : Bool)
    {Γ₂ Γ₃ Γ₅ Δ : List PT} [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₅ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (sendOpkCnt : Var Γ₅ .nat)
    (ρ_sInit : Env (GInitSInitCtx Δ))
    (hb0 : KiBaseShort (ρ_sInit.get (Ext.wk bSt)))
    (hikP8 : (ρ_sInit.get (Ext.wk (Γ := GInitIkP8Ctx Δ) .zero)).length ≤ 32)
    (hSInit : SessEntryShort (ρ_sInit.get .zero)) :
    kiGX w (by omega)
      (bindV (chooseInitRandHC S f.kOn bSt (.zero : Var (GInitSInitCtx Δ) keyIndSessionEntryTy)) fun dkRand =>
       letV (smUpd (v sm)
         (base := stUpd (v bSt) (sess := .cons
           (seUpd (v (.zero : Var (GInitSInitCtx Δ) keyIndSessionEntryTy)) (drRand := v dkRand))
           (stSess (v bSt))))
         (fgL := v (.zero : Var (GInitFgLCtx Δ) (.list fgPatchEntryTy)))) fun smV =>
       letV (if hasOpk then .add (v sendOpkCnt) (.nat 1) else v sendOpkCnt) fun cntV =>
       bindV (gPrim (findHonestHC S f.kOn bSt (v (.zero : Var (GInitIkP8Ctx Δ) (B 32))))) fun fh =>
       .ret (eCaseOpt (v fh)
         (.pair (rInitUnfresh (v (.zero : Var (GInitDkRealCtx Δ) drKeyTy))
             (v (.zero : Var (GInitHdrCtx Δ) handshakeHdrTy)))
           (.pair (.pair (v smV) (v (.zero : Var (GInitFgShCtx Δ) fgSessCtrTy))) (v cntV)))
         fun _ => .pair (rHdr (v (.zero : Var (GInitHdrCtx Δ) handshakeHdrTy)))
           (.pair (.pair (v smV) (v (.zero : Var (GInitFgShCtx Δ) fgSessCtrTy))) (v cntV)))) ρ_sInit ≤
      122600000 * f.kOn + 10000 := by
  have hw0 : 0 < w := by omega
  refine kiGX_bindV_step hw0 _ _ _ (102000000 * f.kOn + 5000)
    (20400000 * f.kOn) _ (by omega)
    (le_trans (CanonKiStepXCommon.kiGX_chooseInitRandHC_le S f.kOn hw hw192 bSt .zero _ hb0 hSInit) (by omega))
    fun dkRand _ => ?_
  rw [kiGX_letV_noOp hw0 _ _ rfl, kiGX_letV hw0]
  refine (Nat.add_le_add ?_ ?_).trans (by omega : 0 + (20400000 * f.kOn) ≤ _)
  · cases hasOpk
    · change kiEX w (v sendOpkCnt) _ ≤ 0
      rw [kiEX_v]
    · change kiEX w (.add (v sendOpkCnt) (.nat 1)) _ ≤ 0
      rw [kiEX_add, kiEX_v, kiEX_nat]
  · refine kiGX_bindV_step hw0 _ _ _ (20400000 * f.kOn) 0 _ (by omega)
      (by rw [kiGX_gPrim hw0]
          refine le_trans (CanonKiStepXCommon.kiPX_findHonestHC_le S f.kOn hw hw192 bSt _ _ hb0 hikP8) ?_
          rw [kiEX_eq_zero_of_noOp w _ rfl _]; omega)
      fun _ _ => by rw [kiGX_ret]; exact kiEX_le_of_noOp

private theorem kiGX_initActProv_le {S : Setup} {w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (f : KeyIndKFuels)
    {Γ₃ Δ : List PT} [Ext Γ₃ Δ]
    (bSt : Var Γ₃ keyIndStateTy)
    (kSInit : Var (GInitSInitCtx Δ) keyIndSessionEntryTy →
      Comp pqxdhOps pqGapDhIface (GInitSInitCtx Δ)
        (.prod keyIndRespTy (.prod (.prod simTy fgSessCtrTy) .nat)))
    (ρ_hdr : Env (GInitHdrCtx Δ)) {B_sInit : ℕ}
    (hb0 : KiBaseShort (ρ_hdr.get (Ext.wk bSt)))
    (hpq : (ρ_hdr.get (Ext.wk (Γ := GInitBuCtx Δ) .zero)).2.2.2.2.2.2.1.length ≤ 1568)
    (hikP8 : (ρ_hdr.get (Ext.wk (Γ := GInitIkP8Ctx Δ) .zero)).length ≤ 32)
    (hspkP8 : (ρ_hdr.get (Ext.wk (Γ := GInitSpkP8Ctx Δ) .zero)).length ≤ 32)
    (hopkP8 : ∀ o ∈ ρ_hdr.get (Ext.wk (Γ := GInitBpCtx Δ) .zero), o.length ≤ 32)
    (hekSk32 : (ρ_hdr.get (Ext.wk (Γ := GInitEkSkCtx Δ) .zero)).length ≤ 32)
    (hdkS : DrKeyShort (ρ_hdr.get (Ext.wk (Γ := GInitDkRealCtx Δ) .zero)))
    (hhdr : HdrValShort 1568 (ρ_hdr.get .zero))
    (hkSInit : ∀ (ρ_sInit : Env (GInitSInitCtx Δ)),
      (∀ {Γ : List PT} [Ext Γ (GInitHdrCtx Δ)] {τ} (u : Var Γ τ),
        ρ_sInit.get (Ext.wk u) = ρ_hdr.get (Ext.wk u)) →
      SessEntryShort (ρ_sInit.get .zero) →
      kiGX w (by omega) (kSInit .zero) ρ_sInit ≤ B_sInit) :
    kiGX w (by omega)
      (bindV (gPrim (honestPeerHC S f.kOn bSt (v (.zero : Var (GInitIkP8Ctx Δ) (B 32))))) fun hp =>
       bindV (gPrim (checkProvHC S f.kOn bSt
         (.zero : Var (GInitBuCtx Δ) preKeyBundleTy)
         (.zero : Var (GInitIkP8Ctx Δ) (B 32))
         (.zero : Var (GInitSpkP8Ctx Δ) (B 32))
         (v (.zero : Var (GInitBpCtx Δ) (.opt (B 32)))))) fun prov =>
       letV (seMk (v (.zero : Var (GInitSidCtx Δ) _root_.SignalPqxdh.LegacyCosted.sidT))
         (v hp)
         (v (.zero : Var (GInitIkP8Ctx Δ) (B 32)))
         (v (.zero : Var (GInitSpkP8Ctx Δ) (B 32)))
         (v (.zero : Var (GInitBpCtx Δ) (.opt (B 32))))
         (buPqspkB (v (.zero : Var (GInitBuCtx Δ) preKeyBundleTy)))
         (.fst (v prov)) (.fst (.snd (v prov))) (.snd (.snd (v prov)))
         (v (.zero : Var (GInitEkSkCtx Δ) (B 32)))
         (isSomeE (v hp))
         (v (.zero : Var (GInitDkRealCtx Δ) drKeyTy))
         (v (.zero : Var (GInitDkRealCtx Δ) drKeyTy))
         (v (.zero : Var (GInitHdrCtx Δ) handshakeHdrTy))
         (.bool false) (.bool false)) fun sInit =>
       kSInit sInit) ρ_hdr ≤
      82400000 * f.kOn + B_sInit := by
  have hw0 : 0 < w := by omega
  refine kiGX_bindV_step hw0 _ _ _ (20400000 * f.kOn) (62000000 * f.kOn + B_sInit) _ (by omega)
    (by rw [kiGX_gPrim hw0]
        refine le_trans (CanonKiStepXCommon.kiPX_honestPeerHC_le S f.kOn hw hw192 bSt _ _ hb0 hikP8) ?_
        rw [kiEX_eq_zero_of_noOp w _ rfl _]; omega)
    fun hp _ => ?_
  refine kiGX_bindV_step hw0 _ _ _ (62000000 * f.kOn) B_sInit _ (by omega)
    (by rw [kiGX_gPrim hw0]
        refine le_trans (CanonKiStepXCommon.kiPX_checkProvHC_le S f.kOn hw hw192 bSt _ _ _ _ _ hb0 hikP8) ?_
        rw [kiEX_eq_zero_of_noOp w _ rfl _]; omega)
    fun prov _ => ?_
  rw [kiGX_letV_noOp hw0 _ _ rfl]
  exact hkSInit _ (fun _ => rfl) ⟨hikP8, hspkP8, hopkP8, hpq, hekSk32, hdkS, hdkS, hhdr⟩

private theorem kiGX_initActPatch_le {w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (f : KeyIndKFuels)
    {Γ₂ Γ₆ Δ : List PT} [Ext Γ₂ Δ] [Ext Γ₆ Δ]
    (sm : Var Γ₂ simTy) (fgSh : Var Γ₆ fgSessCtrTy)
    (kHdr : Var (GInitDkRealCtx Δ) drKeyTy →
      Var (GInitFgLCtx Δ) (.list fgPatchEntryTy) →
      Var (GInitFgShCtx Δ) fgSessCtrTy →
      Var (GInitHdrCtx Δ) handshakeHdrTy →
      Comp pqxdhOps pqGapDhIface (GInitHdrCtx Δ)
        (.prod keyIndRespTy (.prod (.prod simTy fgSessCtrTy) .nat)))
    (ρ_pos : Env (GInitPostPosCtx Δ)) {B_hdr : ℕ}
    (hsm : KiSimShort (ρ_pos.get (Ext.wk sm)))
    (hueS : PrinEntryShort (ρ_pos.get (Ext.wk (Γ := GInitUeCtx Δ) .zero)).2)
    (hss32 : (ρ_pos.get .zero).length ≤ 32)
    (hct1568 : (ρ_pos.get (Ext.wk (Γ := GInitKrCtx Δ) .zero)).2.length ≤ 1568)
    (hekPk32 : (ρ_pos.get (Ext.wk (Γ := GInitTailCtx Δ) .zero)).length ≤ 32)
    (hp1S : FgPosShort (ρ_pos.get (Ext.wk (Γ := GInitP1Ctx Δ) .zero)))
    (hp2S : FgPosShort (ρ_pos.get (Ext.wk (Γ := GInitP2Ctx Δ) .zero)))
    (hp3S : FgPosShort (ρ_pos.get (Ext.wk (Γ := GInitP3Ctx Δ) .zero)))
    (hp4S : ∀ pos ∈ ρ_pos.get (Ext.wk (Γ := GInitP4Ctx Δ) .zero), FgPosShort pos)
    (hkHdr : ∀ (ρ_hdr : Env (GInitHdrCtx Δ)),
      (∀ {Γ : List PT} [Ext Γ (GInitPostPosCtx Δ)] {τ} (u : Var Γ τ),
        ρ_hdr.get (Ext.wk u) = ρ_pos.get (Ext.wk u)) →
      DrKeyShort (ρ_hdr.get (Ext.wk (Γ := GInitDkRealCtx Δ) .zero)) →
      HdrValShort 1568 (ρ_hdr.get .zero) →
      kiGX w (by omega) (kHdr .zero .zero .zero .zero) ρ_hdr ≤ B_hdr) :
    kiGX w (by omega)
      (bindV (fgPatchShadowC f.kFg
        (.zero : Var (GInitP1Ctx Δ) fgPosTy)
        (.zero : Var (GInitP2Ctx Δ) fgPosTy)
        (.zero : Var (GInitP3Ctx Δ) fgPosTy)
        (.zero : Var (GInitP4Ctx Δ) (.opt fgPosTy))
        (.zero : Var (GInitPostPosCtx Δ) (B 32))
        (smFgL (v sm)) (.fst (v fgSh)) (.snd (v fgSh))) fun patchR =>
       letV (.fst (v patchR)) fun dkReal =>
       letV (.fst (.snd (v patchR))) fun fgL' =>
       letV (.snd (.snd (v patchR))) fun fgSh' =>
       letV (hdMk (peIkAPk (.snd (v (.zero : Var (GInitUeCtx Δ) (.prod .nat principalEntryTy)))))
         (v (.zero : Var (GInitTailCtx Δ) (B 32)))
         (buSpkId (v (.zero : Var (GInitBuCtx Δ) preKeyBundleTy)))
         (optFst (buOpkB (v (.zero : Var (GInitBuCtx Δ) preKeyBundleTy))))
         (buPqspkId (v (.zero : Var (GInitBuCtx Δ) preKeyBundleTy)))
         (.snd (v (.zero : Var (GInitKrCtx Δ) (.prod (B 32) (B 1568)))))) fun hdr =>
       kHdr dkReal fgL' fgSh' hdr) ρ_pos ≤
      1000000 * f.kFg + 5000 + B_hdr := by
  have hw0 : 0 < w := by omega
  refine kiGX_bindV_step hw0 _ _ _ (1000000 * f.kFg + 5000) B_hdr _ (by omega)
    (by refine le_trans (CanonKiStepXCommon.kiGX_fgPatchShadowC_le f.kFg hw hw192 _ _ _ _ _ _ _ _ _
          hp1S hp2S hp3S hp4S hss32 hsm.2.1) ?_
        rw [kiEX_eq_zero_of_noOp w _ rfl _, kiEX_eq_zero_of_noOp w _ rfl _, kiEX_eq_zero_of_noOp w _ rfl _]; omega)
    fun patchR hpatch => ?_
  have hdkS : DrKeyShort patchR.1 := by
    refine CanonKiStepXCommon.mem_kiGSupp_fgPatchShadowC_dk f.kFg hw0 _ _ _ _ _ _ _ _ _ ?_ hpatch
    exact hsm.2.1
  rw [kiGX_letV_noOp hw0 _ _ rfl, kiGX_letV_noOp hw0 _ _ rfl,
    kiGX_letV_noOp hw0 _ _ rfl, kiGX_letV_noOp hw0 _ _ rfl]
  exact hkHdr _ (fun _ => rfl) hdkS ⟨hueS.2.1, hekPk32, hct1568⟩

private theorem kiGX_initActPos_le {S : Setup} {w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (f : KeyIndKFuels)
    {Γ₂ Γ₃ Δ : List PT} [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (kPos : Var (GInitP1Ctx Δ) fgPosTy →
      Var (GInitP2Ctx Δ) fgPosTy →
      Var (GInitP3Ctx Δ) fgPosTy →
      Var (GInitP4Ctx Δ) (.opt fgPosTy) →
      Var (GInitPostPosCtx Δ) (B 32) →
      Comp pqxdhOps pqGapDhIface (GInitPostPosCtx Δ)
        (.prod keyIndRespTy (.prod (.prod simTy fgSessCtrTy) .nat)))
    (ρ_ek : Env (GInitTailCtx Δ)) {B_pos : ℕ}
    (hsm : KiSimShort (ρ_ek.get (Ext.wk sm)))
    (hb0 : KiBaseShort (ρ_ek.get (Ext.wk bSt)))
    (hbu : BundleValShort (ρ_ek.get (Ext.wk (Γ := GInitBuCtx Δ) .zero)))
    (hueS : PrinEntryShort (ρ_ek.get (Ext.wk (Γ := GInitUeCtx Δ) .zero)).2)
    (hspkP8 : (ρ_ek.get (Ext.wk (Γ := GInitSpkP8Ctx Δ) .zero)).length ≤ 32)
    (hss32 : (ρ_ek.get (Ext.wk (Γ := GInitKrCtx Δ) .zero)).1.length ≤ 32)
    (hekSk32 : (ρ_ek.get (.succ .zero)).length ≤ 32)
    (hekPk32 : (ρ_ek.get .zero).length ≤ 32)
    (hkPos : ∀ (ρ_pos : Env (GInitPostPosCtx Δ)),
      (∀ {Γ : List PT} [Ext Γ (GInitTailCtx Δ)] {τ} (u : Var Γ τ),
        ρ_pos.get (Ext.wk u) = ρ_ek.get (Ext.wk u)) →
      FgPosShort (ρ_pos.get (Ext.wk (Γ := GInitP1Ctx Δ) .zero)) →
      FgPosShort (ρ_pos.get (Ext.wk (Γ := GInitP2Ctx Δ) .zero)) →
      FgPosShort (ρ_pos.get (Ext.wk (Γ := GInitP3Ctx Δ) .zero)) →
      (∀ pos ∈ ρ_pos.get (Ext.wk (Γ := GInitP4Ctx Δ) .zero), FgPosShort pos) →
      (ρ_pos.get .zero).length ≤ 32 →
      kiGX w (by omega) (kPos .zero .zero .zero .zero .zero) ρ_pos ≤ B_pos) :
    kiGX w (by omega)
      (bindV (gPrim (lookupSpkSkHC S f.kOn bSt (smPows (v sm))
        (v (.zero : Var (GInitSpkP8Ctx Δ) (B 32))))) fun spkSk =>
       bindV (computePosC (peSecIKA0 (.snd (v (.zero : Var (GInitUeCtx Δ) (.prod .nat principalEntryTy)))))
         (v spkSk)
         (peIkAPk (.snd (v (.zero : Var (GInitUeCtx Δ) (.prod .nat principalEntryTy)))))
         (buSpkB (v (.zero : Var (GInitBuCtx Δ) preKeyBundleTy)))) fun p1 =>
       bindV (computePosC (v (.zero : Var (GInitEkSkCtx Δ) (B 32))) (litB 32 [])
         (v (.zero : Var (GInitTailCtx Δ) (B 32)))
         (buIkB (v (.zero : Var (GInitBuCtx Δ) preKeyBundleTy)))) fun p2 =>
       bindV (computePosC (v (.zero : Var (GInitEkSkCtx Δ) (B 32))) (litB 32 [])
         (v (.zero : Var (GInitTailCtx Δ) (B 32)))
         (buSpkB (v (.zero : Var (GInitBuCtx Δ) preKeyBundleTy)))) fun p3 =>
       bindV (computeOptPosInitC (v (.zero : Var (GInitEkSkCtx Δ) (B 32)))
         (v (.zero : Var (GInitTailCtx Δ) (B 32)))
         (buOpkB (v (.zero : Var (GInitBuCtx Δ) preKeyBundleTy)))) fun p4 =>
       letV (.fst (v (.zero : Var (GInitKrCtx Δ) (.prod (B 32) (B 1568))))) fun ss =>
       kPos p1 p2 p3 p4 ss) ρ_ek ≤
      20500000 * f.kOn + 164060000 + B_pos := by
  have hw0 : 0 < w := by omega
  have ⟨hik, hspk, _, hopk, _, _⟩ := hbu
  refine kiGX_bindV_step hw0 _ _ _ (20500000 * f.kOn + 50000)
    (164000000 + B_pos) _ (by omega)
    (by rw [kiGX_gPrim hw0]
        refine le_trans (CanonKiStepXCommon.kiPX_lookupSpkSkHC_le S f.kOn hw hw192 bSt _ _ _ hb0 hspkP8) ?_
        rw [kiEX_eq_zero_of_noOp w _ rfl _, kiEX_eq_zero_of_noOp w _ rfl _]; omega)
    fun spkSk hspkSk => ?_
  rw [kiGSupp_gPrim hw0] at hspkSk
  have hspkSk32 : spkSk.length ≤ 32 := by
    refine CanonKiStepXCommon.mem_kiPSupp_lookupSpkSkHC_len S f.kOn hw0 bSt _ _ _ ?_ ?_ hspkSk
    · exact hb0
    · exact fun p hp => (hsm.2.2 p hp).1
  have hnilL : ∀ {Γ} (r : Env Γ), ((litB 32 []).eval r).length ≤ 32 := fun _ => by dsimp only [litB, Expr.eval]; decide
  have hpos : ∀ {Γ : List PT} (sk1 sk2 pk1 pk2 : Expr pqxdhOps Γ (B 32)) (ρ' : Env Γ),
      kiEX w sk1 ρ' ≤ 50000 → kiEX w sk2 ρ' ≤ 50000 → kiEX w pk1 ρ' = 0 → kiEX w pk2 ρ' = 0 →
      (sk1.eval ρ').length ≤ 32 → (sk2.eval ρ').length ≤ 32 → (pk1.eval ρ').length ≤ 32 → (pk2.eval ρ').length ≤ 32 →
      kiGX w hw0 (computePosC sk1 sk2 pk1 pk2) ρ' ≤ 41000000 :=
    fun _ _ _ _ _ e1 e2 e3 e4 h1 h2 h3 h4 =>
      (CanonKiStepXCommon.kiGX_computePosC_le hw0 hw192 _ _ _ _ _ h1 h2 h3 h4).trans (by omega)
  refine kiGX_bindV_step hw0 _ _ _ 41000000 (123000000 + B_pos) _ (by omega)
    (hpos _ _ _ _ _ kiEX_le_of_noOp kiEX_le_of_noOp
      (kiEX_eq_zero_of_noOp w _ rfl _) (kiEX_eq_zero_of_noOp w _ rfl _) hueS.1 hspkSk32 hueS.2.1 hspk)
    fun p1 hp1 => ?_
  have hp1S : FgPosShort p1 := by refine mem_kiGSupp_computePosC hw0 _ _ _ _ _ ?_ ?_ hp1; exact hueS.2.1; exact hspk
  refine kiGX_bindV_step hw0 _ _ _ 41000000 (82000000 + B_pos) _ (by omega)
    (hpos _ _ _ _ _ kiEX_le_of_noOp ((kiEX_litB_32_nil hw _).trans (by decide))
      (kiEX_eq_zero_of_noOp w _ rfl _) (kiEX_eq_zero_of_noOp w _ rfl _) hekSk32 (hnilL _) hekPk32 hik)
    fun p2 hp2 => ?_
  have hp2S : FgPosShort p2 := by refine mem_kiGSupp_computePosC hw0 _ _ _ _ _ ?_ ?_ hp2; exact hekPk32; exact hik
  refine kiGX_bindV_step hw0 _ _ _ 41000000 (41000000 + B_pos) _ (by omega)
    (hpos _ _ _ _ _ kiEX_le_of_noOp ((kiEX_litB_32_nil hw _).trans (by decide))
      (kiEX_eq_zero_of_noOp w _ rfl _) (kiEX_eq_zero_of_noOp w _ rfl _) hekSk32 (hnilL _) hekPk32 hspk)
    fun p3 hp3 => ?_
  have hp3S : FgPosShort p3 := by refine mem_kiGSupp_computePosC hw0 _ _ _ _ _ ?_ ?_ hp3; exact hekPk32; exact hspk
  refine kiGX_bindV_step hw0 _ _ _ 41000000 B_pos _ (by omega)
    (by refine le_trans (CanonKiStepXCommon.kiGX_computeOptPosInitC_le hw hw192 _ _ _ _ hekSk32 hekPk32 hopk) ?_
        rw [kiEX_eq_zero_of_noOp w _ rfl _, kiEX_eq_zero_of_noOp w _ rfl _, kiEX_eq_zero_of_noOp w _ rfl _]; omega)
    fun p4 hp4 => ?_
  have hp4S : ∀ pos ∈ p4, FgPosShort pos := by
    refine mem_kiGSupp_computeOptPosInitC hw0 _ _ _ _ ?_ ?_ hp4
    · exact hekPk32
    · exact hopk
  rw [kiGX_letV_noOp hw0 _ _ rfl]
  exact hkPos _ (fun _ => rfl) hp1S hp2S hp3S hp4S hss32

private theorem kiGX_initActPostV2_le {w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Γ₅ Γ₆ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (fgSh : Var Γ₆ fgSessCtrTy)
    (sendOpkCnt : Var Γ₅ .nat)
    (kTail : Var (GInitKrCtx Δ) (.prod (B 32) (B 1568)) →
      Var (GInitEkSkCtx Δ) (B 32) →
      Var (GInitTailCtx Δ) (B 32) →
      Comp pqxdhOps pqGapDhIface (GInitTailCtx Δ)
        (.prod keyIndRespTy (.prod (.prod simTy fgSessCtrTy) .nat)))
    (ρ_v2 : Env (GInitV2Ctx Δ)) {B_tail : ℕ}
    (hpa : ParamsShort (ρ_v2.get (Ext.wk pa)))
    (hpq : (ρ_v2.get (Ext.wk (Γ := GInitBuCtx Δ) .zero)).2.2.2.2.2.2.1.length ≤ 1568)
    (hekSk32 : (ρ_v2.get (Ext.wk (Γ := GInitEkSkRawCtx Δ) .zero)).length ≤ 32)
    (hcoins32 : (ρ_v2.get (Ext.wk (Γ := GInitCoinsCtx Δ) .zero)).length ≤ 32)
    (hkTail : ∀ (ρ_ek : Env (GInitTailCtx Δ)),
      (∀ {Γ : List PT} [Ext Γ (GInitV2Ctx Δ)] {τ} (u : Var Γ τ),
        ρ_ek.get (Ext.wk u) = ρ_v2.get (Ext.wk u)) →
      (ρ_ek.get (Ext.wk (Γ := GInitKrCtx Δ) .zero)).1.length ≤ 32 →
      (ρ_ek.get (Ext.wk (Γ := GInitKrCtx Δ) .zero)).2.length ≤ 1568 →
      (ρ_ek.get (.succ .zero)).length ≤ 32 →
      (ρ_ek.get .zero).length ≤ 32 →
      kiGX w (by omega) (kTail .zero .zero .zero) ρ_ek ≤ B_tail) :
    kiGX w (by omega)
      (.ite (.not (.and (v (.zero : Var (.bool :: B 32 :: GInitCoinsCtx Δ) .bool))
          (v (.zero : Var (GInitV2Ctx Δ) .bool))))
        (.ret (.pair rNone (.pair (.pair (v sm) (v fgSh)) (v sendOpkCnt))))
        (bindV (gPrim (qKemEncaps (.pair
            (buPqspkB (v (.zero : Var (GInitBuCtx Δ) preKeyBundleTy)))
            (v (.zero : Var (GInitCoinsCtx Δ) (B 32)))))) fun krOpt =>
         caseOptV (v krOpt)
           (.ret (.pair rNone (.pair (.pair (v sm) (v fgSh)) (v sendOpkCnt)))) fun kr =>
           bindV (gPrim (qX25519Base (v (.zero : Var (GInitEkSkRawCtx Δ) (B 32))))) fun ekPkRaw =>
           letV (.ite (v (.zero : Var (GInitIsTECtx Δ) .bool)) (litB 32 [])
             (v (.zero : Var (GInitEkSkRawCtx Δ) (B 32)))) fun ekSk =>
           letV (.ite (v (.zero : Var (GInitIsTECtx Δ) .bool)) (paU (v pa)) (v ekPkRaw)) fun ekPk =>
           kTail kr ekSk ekPk)) ρ_v2 ≤
      72360000 + B_tail := by
  have hw0 : 0 < w := by omega
  rw [kiGX_ite hw0, kiEX_eq_zero_of_noOp w _ rfl _, Nat.zero_add]
  refine ite_le_of_cases (fun _ => ?_) (fun _ => ?_)
  · rw [kiGX_ret]; exact kiEX_le_of_noOp
  · refine kiGX_bindV_step hw0 _ _ _ 52000000 (20360000 + B_tail) _ (by omega)
      (by rw [kiGX_gPrim hw0]
          exact kiPX_qKemEncaps_1568_noOp hw0 hw192 _ _ hpq hcoins32)
      fun krOpt hkrOpt => ?_
    rw [kiGSupp_gPrim hw0] at hkrOpt
    have hkrP := mem_kiPSupp_qKemEncaps_len hw0 _ _ hkrOpt
    rw [kiGX_caseOptV hw0, kiEX_v, Nat.zero_add]
    rcases hkr_eq : krOpt with _ | kr
    · rw [show (v .zero).eval _ = none from rfl]
      dsimp only [Option.elim]; rw [kiGX_ret]; exact kiEX_le_of_noOp
    · rw [show (v .zero).eval _ = some kr from rfl]
      dsimp only [Option.elim]
      obtain ⟨hss32, hct1568⟩ := hkrP kr (by simp [hkr_eq])
      refine kiGX_bindV_step hw0 _ _ _ 20300000 (46818 + B_tail) _ (by omega)
        (by rw [kiGX_gPrim hw0]; exact kiPX_qX25519Base_32_noOp hw0 hw192 _ _ hekSk32)
        fun ekPkRaw hekPk => ?_
      rw [kiGSupp_gPrim hw0] at hekPk
      have hekPk32 : ekPkRaw.length ≤ 32 := mem_kiPSupp_qX25519Base_len hw0 _ _ hekPk
      rw [kiGX_letV hw0, kiGX_letV_noOp hw0 _ _ rfl]
      refine Nat.add_le_add
        (by rw [kiEX_ite, kiEX_v, kiEX_v, Nat.zero_add]
            exact Nat.max_le.mpr ⟨kiEX_litB_32_nil hw _, Nat.zero_le _⟩) ?_
      exact hkTail _ (fun _ => rfl) hss32 hct1568
        (ite_len_le (by change ([] : Bytes).length ≤ 32; decide) hekSk32)
        (ite_len_le hpa.1 hekPk32)

private theorem kiGX_initActMid_le {S : Setup} {w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (f : KeyIndKFuels)
    {Γ₃ Δ : List PT} [Ext Γ₃ Δ]
    (bSt : Var Γ₃ keyIndStateTy)
    (kMid : Var (GInitEkSkRawCtx Δ) (B 32) →
      Var (GInitCoinsCtx Δ) (B 32) →
      Var (.bool :: B 32 :: GInitCoinsCtx Δ) .bool →
      Var (GInitV2Ctx Δ) .bool →
      Comp pqxdhOps pqGapDhIface (GInitV2Ctx Δ)
        (.prod keyIndRespTy (.prod (.prod simTy fgSessCtrTy) .nat)))
    (ρ_isTE : Env (GInitIsTECtx Δ)) {B_v2 : ℕ}
    (hb0 : KiBaseShort (ρ_isTE.get (Ext.wk bSt)))
    (hbu : BundleValShort (ρ_isTE.get (Ext.wk (Γ := GInitBuCtx Δ) .zero)))
    (hikP8 : (ρ_isTE.get (Ext.wk (Γ := GInitIkP8Ctx Δ) .zero)).length ≤ 32)
    (hkMid : ∀ (ρ_v2 : Env (GInitV2Ctx Δ)),
      (∀ {Γ : List PT} [Ext Γ (GInitIsTECtx Δ)] {τ} (u : Var Γ τ),
        ρ_v2.get (Ext.wk u) = ρ_isTE.get (Ext.wk u)) →
      (ρ_v2.get (Ext.wk (Γ := GInitEkSkRawCtx Δ) .zero)).length ≤ 32 →
      (ρ_v2.get (Ext.wk (Γ := GInitCoinsCtx Δ) .zero)).length ≤ 32 →
      kiGX w (by omega) (kMid .zero .zero .zero .zero) ρ_v2 ≤ B_v2) :
    kiGX w (by omega)
      (bindV (gPrim sBytes32) fun ekSkRaw =>
       bindV (gPrim sBytes32) fun coins =>
       bindV (gPrim (resolveSigPkHC S f.kOn bSt
         (.zero : Var (GInitIkP8Ctx Δ) (B 32))
         (buIkB (v (.zero : Var (GInitBuCtx Δ) preKeyBundleTy))))) fun sigPk =>
       bindV (gPrim (qSigVerify 33 (.pair (v sigPk)
         (.pair (encEC (takeKB 32 32 (buSpkB (v (.zero : Var (GInitBuCtx Δ) preKeyBundleTy)))))
           (buSpkSig (v (.zero : Var (GInitBuCtx Δ) preKeyBundleTy))))))) fun v1 =>
       bindV (gPrim (qSigVerify 1569 (.pair (v sigPk)
         (.pair (encKEM (takeKB 1568 1568 (buPqspkB (v (.zero : Var (GInitBuCtx Δ) preKeyBundleTy)))))
           (buPqspkSig (v (.zero : Var (GInitBuCtx Δ) preKeyBundleTy))))))) fun v2 =>
       kMid ekSkRaw coins v1 v2) ρ_isTE ≤
      20400000 * f.kOn + 9620000 + B_v2 := by
  have hw0 : 0 < w := by omega
  have ⟨hik, hspk, hspkSig, _, hpq, hpqSig⟩ := hbu
  refine kiGX_bindV_step hw0 _ _ _ 1442 (20400000 * f.kOn + 9610000 + B_v2) _ (by omega)
    (by rw [kiGX_gPrim hw0]; exact kiPX_sBytes32_le hw0 _)
    fun ekSkRaw hekSk => ?_
  rw [kiGSupp_gPrim hw0] at hekSk
  have hekSk32 : ekSkRaw.length ≤ 32 := (mem_kiPSupp_sBytes32_len hw0 _ hekSk).le
  refine kiGX_bindV_step hw0 _ _ _ 1442 (20400000 * f.kOn + 9600000 + B_v2) _ (by omega)
    (by rw [kiGX_gPrim hw0]; exact kiPX_sBytes32_le hw0 _)
    fun coins hcoins => ?_
  rw [kiGSupp_gPrim hw0] at hcoins
  have hcoins32 : coins.length ≤ 32 := (mem_kiPSupp_sBytes32_len hw0 _ hcoins).le
  refine kiGX_bindV_step hw0 _ _ _ (20400000 * f.kOn) (9600000 + B_v2) _ (by omega)
    (by rw [kiGX_gPrim hw0]
        refine le_trans (CanonKiStepXCommon.kiPX_resolveSigPkHC_le S f.kOn hw hw192 bSt _ _ _ hb0 hikP8) ?_
        rw [kiEX_eq_zero_of_noOp w _ rfl _]; omega)
    fun sigPk hsigPk => ?_
  rw [kiGSupp_gPrim hw0] at hsigPk
  have hsigPk32 : sigPk.length ≤ 32 := by
    refine CanonKiStepXCommon.mem_kiPSupp_resolveSigPkHC_len S f.kOn hw0 bSt _ _ _ ?_ ?_ hsigPk
    · exact hb0
    · exact hik
  refine kiGX_bindV_step hw0 _ _ _ 3900000 (5700000 + B_v2) _ (by omega) ?_ fun v1 _ => ?_
  · rw [kiGX_gPrim hw0]
    exact kiPX_qSigVerify_33_takeKB hw0 hw192 _ _ _ _ hsigPk32 hspk hspkSig rfl rfl rfl
  · refine kiGX_bindV_step hw0 _ _ _ 5700000 B_v2 _ (by omega) ?_ fun v2 _ => ?_
    · rw [kiGX_gPrim hw0]
      exact kiPX_qSigVerify_1569_takeKB hw0 hw192 _ _ _ _ hsigPk32 hpq hpqSig rfl rfl rfl
    · exact hkMid _ (fun _ => rfl) hekSk32 hcoins32

private theorem kiGX_initActPostBp_le {S : Setup} {w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (f : KeyIndKFuels) (hasOpk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₅ Γ₆ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₆ fgSessCtrTy) (sendOpkCnt : Var Γ₅ .nat)
    (kIsTE : Var (GInitIsTECtx Δ) .bool →
      Comp pqxdhOps pqGapDhIface (GInitIsTECtx Δ)
        (.prod keyIndRespTy (.prod (.prod simTy fgSessCtrTy) .nat)))
    (ρ_bp : Env (GInitBpCtx Δ)) {B_isTE : ℕ}
    (hb0 : KiBaseShort (ρ_bp.get (Ext.wk bSt)))
    (hikP8 : (ρ_bp.get (Ext.wk (Γ := GInitIkP8Ctx Δ) .zero)).length ≤ 32)
    (hspkP8 : (ρ_bp.get (Ext.wk (Γ := GInitSpkP8Ctx Δ) .zero)).length ≤ 32)
    (hopkP8 : ∀ o ∈ ρ_bp.get .zero, o.length ≤ 32)
    (hkIsTE : ∀ (ρ_isTE : Env (GInitIsTECtx Δ)),
      (∀ {Γ : List PT} [Ext Γ (GInitBpCtx Δ)] {τ} (u : Var Γ τ),
        ρ_isTE.get (Ext.wk u) = ρ_bp.get (Ext.wk u)) →
      kiGX w (by omega) (kIsTE .zero) ρ_isTE ≤ B_isTE) :
    kiGX w (by omega)
      (bindV (gPrim (koskBundleOkPowsHC S f.kOn bSt (smPows (v sm))
        (.zero : Var (GInitIkP8Ctx Δ) (B 32))
        (.zero : Var (GInitSpkP8Ctx Δ) (B 32))
        (.zero : Var (GInitBpCtx Δ) (.opt (B 32))))) fun ok =>
       .ite (.not (v ok)) (.ret (.pair rNone (.pair (.pair (v sm) (v fgSh)) (v sendOpkCnt))))
         (letV (if hasOpk then
             .and (.not (paDhFlag (v pa)))
               (natEq (.ite (paOpkMode (v pa)) (v sendOpkCnt) (.len (stSess (v bSt))))
                 (paEphIdx (v pa)))
           else
             .and (.not (paDhFlag (v pa)))
               (.and (.not (paOpkMode (v pa)))
                 (natEq (.len (stSess (v bSt))) (paEphIdx (v pa))))) fun isTE =>
          kIsTE isTE)) ρ_bp ≤
      62000000 * f.kOn + B_isTE := by
  have hw0 : 0 < w := by omega
  refine kiGX_bindV_step hw0 _ _ _ (62000000 * f.kOn) B_isTE _ (by omega)
    (by rw [kiGX_gPrim hw0]
        refine le_trans (CanonKiStepXCommon.kiPX_koskBundleOkPowsHC_le S f.kOn hw hw192 bSt _ _ _ _ _ hb0
          hikP8 hspkP8 hopkP8) ?_
        rw [kiEX_eq_zero_of_noOp w _ rfl _]; omega)
    fun ok _ => ?_
  rw [kiGX_ite hw0, kiEX_eq_zero_of_noOp w _ rfl _, Nat.zero_add]
  refine ite_le_of_cases (fun _ => ?_) (fun _ => ?_)
  · rw [kiGX_ret]; exact kiEX_le_of_noOp
  · rw [kiGX_letV hw0,
      show kiEX w _ _ = 0 by cases hasOpk <;> exact kiEX_eq_zero_of_noOp w _ rfl _,
      Nat.zero_add]
    exact hkIsTE _ (fun _ => rfl)

private theorem kiGX_letV_noOp_le {w : ℕ} (hw : 0 < w) {Δ : List PT} {α β : PT}
    (e : Expr pqxdhOps Δ α) (k : Var (α :: Δ) α → Comp pqxdhOps pqGapDhIface (α :: Δ) β)
    (ρ : Env Δ) {B : ℕ} (he : kiEX w e ρ = 0)
    (hk : kiGX w hw (k .zero) (.cons (e.eval ρ) ρ) ≤ B) :
    kiGX w hw (letV e k) ρ ≤ B := by
  rw [kiGX_letV hw, he, Nat.zero_add]; exact hk

private theorem kiGX_ite_noOp_le {w : ℕ} (hw : 0 < w) {Δ : List PT} {α : PT}
    (c : Expr pqxdhOps Δ .bool) (t e : Comp pqxdhOps pqGapDhIface Δ α)
    (ρ : Env Δ) {B : ℕ} (hc : kiEX w c ρ = 0)
    (ht : c.eval ρ = true → kiGX w hw t ρ ≤ B)
    (hf : c.eval ρ ≠ true → kiGX w hw e ρ ≤ B) :
    kiGX w hw (.ite c t e) ρ ≤ B := by
  rw [kiGX_ite hw, hc, Nat.zero_add]; exact ite_le_of_cases ht hf

private theorem kiGX_caseOptV_noOp_le {w : ℕ} (hw : 0 < w) {Δ : List PT} {α β : PT}
    (e : Expr pqxdhOps Δ (.opt α)) (n : Comp pqxdhOps pqGapDhIface Δ β)
    (s : Var (α :: Δ) α → Comp pqxdhOps pqGapDhIface (α :: Δ) β)
    (ρ : Env Δ) {B : ℕ} (he : kiEX w e ρ = 0)
    (hn : e.eval ρ = none → kiGX w hw n ρ ≤ B)
    (hs : ∀ a, e.eval ρ = some a → kiGX w hw (s .zero) (.cons a ρ) ≤ B) :
    kiGX w hw (caseOptV e n s) ρ ≤ B := by
  rw [kiGX_caseOptV hw, he, Nat.zero_add]
  cases h : e.eval ρ with
  | none => exact hn h
  | some a => exact hs a h

private def initiateGdhActiveTailC (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool)
    {Γ₂ Γ₃ Γ₅ Γ₆ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₆ fgSessCtrTy) (sendOpkCnt : Var Γ₅ .nat) :
    Comp pqxdhOps pqGapDhIface (GInitTailCtx Δ)
      (.prod keyIndRespTy (.prod (.prod simTy fgSessCtrTy) .nat)) :=
  let K := f.kOn
  let bu : Var (GInitBuCtx Δ) preKeyBundleTy := .zero
  let sid : Var (GInitSidCtx Δ) _root_.SignalPqxdh.LegacyCosted.sidT := .zero
  let ue : Var (GInitUeCtx Δ) (.prod .nat principalEntryTy) := .zero
  let ikP8 : Var (GInitIkP8Ctx Δ) (B 32) := .zero
  let spkP8 : Var (GInitSpkP8Ctx Δ) (B 32) := .zero
  let opkP8 : Var (GInitBpCtx Δ) (.opt (B 32)) := .zero
  let kr : Var (GInitKrCtx Δ) (.prod (B 32) (B 1568)) := .zero
  let ekSk : Var (GInitEkSkCtx Δ) (B 32) := .zero
  let ekPk : Var (GInitTailCtx Δ) (B 32) := .zero
  bindV (gPrim (lookupSpkSkHC S K bSt (smPows (v sm)) (v spkP8))) fun spkSk =>
  bindV (computePosC (peSecIKA0 (.snd (v ue))) (v spkSk)
    (peIkAPk (.snd (v ue))) (buSpkB (v bu))) fun p1 =>
  bindV (computePosC (v ekSk) (litB 32 []) (v ekPk) (buIkB (v bu))) fun p2 =>
  bindV (computePosC (v ekSk) (litB 32 []) (v ekPk) (buSpkB (v bu))) fun p3 =>
  bindV (computeOptPosInitC (v ekSk) (v ekPk) (buOpkB (v bu))) fun p4 =>
  letV (.fst (v kr)) fun ss =>
  bindV (fgPatchShadowC f.kFg p1 p2 p3 p4 ss
    (smFgL (v sm)) (.fst (v fgSh)) (.snd (v fgSh))) fun patchR =>
  letV (.fst (v patchR)) fun dkReal =>
  letV (.fst (.snd (v patchR))) fun fgL' =>
  letV (.snd (.snd (v patchR))) fun fgSh' =>
  letV (hdMk (peIkAPk (.snd (v ue))) (v ekPk) (buSpkId (v bu))
    (optFst (buOpkB (v bu))) (buPqspkId (v bu)) (.snd (v kr))) fun hdr =>
  bindV (gPrim (honestPeerHC S K bSt (v ikP8))) fun hp =>
  bindV (gPrim (checkProvHC S K bSt bu ikP8 spkP8 (v opkP8))) fun prov =>
  letV (seMk (v sid) (v hp) (v ikP8) (v spkP8) (v opkP8) (buPqspkB (v bu)) (.fst (v prov))
    (.fst (.snd (v prov))) (.snd (.snd (v prov))) (v ekSk)
    (isSomeE (v hp)) (v dkReal) (v dkReal) (v hdr)
    (.bool false) (.bool false)) fun sInit =>
  bindV (chooseInitRandHC S K bSt sInit) fun dkRand =>
  let sFinal := seUpd (v sInit) (drRand := v dkRand)
  let bSt' := stUpd (v bSt) (sess := .cons sFinal (stSess (v bSt)))
  letV (smUpd (v sm) (base := bSt') (fgL := v fgL')) fun smV =>
  letV (if hasOpk then .add (v sendOpkCnt) (.nat 1) else v sendOpkCnt) fun cntV =>
  bindV (gPrim (findHonestHC S K bSt (v ikP8))) fun fh =>
  .ret (eCaseOpt (v fh)
    (.pair (rInitUnfresh (v dkReal) (v hdr))
      (.pair (.pair (v smV) (v fgSh')) (v cntV)))
    fun _ => .pair (rHdr (v hdr))
      (.pair (.pair (v smV) (v fgSh')) (v cntV)))

private theorem kiGX_initiateGdhActiveTailC_le {S : Setup} {w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (f : KeyIndKFuels) (hasOpk : Bool)
    {Γ₂ Γ₃ Γ₅ Γ₆ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₆ fgSessCtrTy) (sendOpkCnt : Var Γ₅ .nat)
    (ρ_ek : Env (GInitTailCtx Δ))
    (hsm : KiSimShort (ρ_ek.get (Ext.wk sm)))
    (hb0 : KiBaseShort (ρ_ek.get (Ext.wk bSt)))
    (hbu : BundleValShort (ρ_ek.get (Ext.wk (Γ := GInitBuCtx Δ) .zero)))
    (hueS : PrinEntryShort (ρ_ek.get (Ext.wk (Γ := GInitUeCtx Δ) .zero)).2)
    (hikP8 : (ρ_ek.get (Ext.wk (Γ := GInitIkP8Ctx Δ) .zero)).length ≤ 32)
    (hspkP8 : (ρ_ek.get (Ext.wk (Γ := GInitSpkP8Ctx Δ) .zero)).length ≤ 32)
    (hopkP8 : ∀ o ∈ ρ_ek.get (Ext.wk (Γ := GInitBpCtx Δ) .zero), o.length ≤ 32)
    (hss32 : (ρ_ek.get (Ext.wk (Γ := GInitKrCtx Δ) .zero)).1.length ≤ 32)
    (hct1568 : (ρ_ek.get (Ext.wk (Γ := GInitKrCtx Δ) .zero)).2.length ≤ 1568)
    (hekSk32 : (ρ_ek.get (.succ .zero)).length ≤ 32)
    (hekPk32 : (ρ_ek.get .zero).length ≤ 32) :
    kiGX w (by omega) (initiateGdhActiveTailC S f hasOpk sm bSt fgSh sendOpkCnt) ρ_ek ≤
      227600000 * f.kOn + 1000000 * f.kFg + 167000000 := by
  unfold initiateGdhActiveTailC
  refine (kiGX_initActPos_le hw hw192 f sm bSt _ ρ_ek
    (B_pos := 207000000 * f.kOn + 1000000 * f.kFg + 15000)
    hsm hb0 hbu hueS hspkP8 hss32 hekSk32 hekPk32 ?_).trans (by omega)
  intro ρ_pos hρ4 hp1S hp2S hp3S hp4S hss32'
  refine (kiGX_initActPatch_le hw hw192 f sm fgSh _ ρ_pos
    (B_hdr := 205000000 * f.kOn + 10000)
    (by rw [hρ4]; exact hsm) (by rw [hρ4]; exact hueS)
    hss32' (by rw [hρ4]; exact hct1568) (by rw [hρ4]; exact hekPk32)
    hp1S hp2S hp3S hp4S ?_).trans (by omega)
  intro ρ_hdr hρ5 hdkS hhdr
  refine (kiGX_initActProv_le hw hw192 f bSt _ ρ_hdr
    (B_sInit := 122600000 * f.kOn + 10000)
    (by rw [hρ5, hρ4]; exact hb0)
    (by rw [hρ5, hρ4]; exact hbu.2.2.2.2.1)
    (by rw [hρ5, hρ4]; exact hikP8)
    (by rw [hρ5, hρ4]; exact hspkP8)
    (by intro o ho; rw [hρ5, hρ4] at ho; exact hopkP8 o ho)
    (by rw [hρ5, hρ4]; exact hekSk32) hdkS hhdr ?_).trans (by omega)
  intro ρ_sInit hρ6 hSInit
  exact kiGX_initActRandFin_le hw hw192 f hasOpk sm bSt sendOpkCnt ρ_sInit
    (by rw [hρ6, hρ5, hρ4]; exact hb0)
    (by rw [hρ6, hρ5, hρ4]; exact hikP8)
    hSInit

private theorem mem_kiGSupp_initiateGdhActiveTailC {S : Setup} {w : ℕ} (hw : 0 < w)
    (f : KeyIndKFuels) (hasOpk : Bool)
    {Γ₂ Γ₃ Γ₅ Γ₆ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₆ fgSessCtrTy) (sendOpkCnt : Var Γ₅ .nat)
    (ρ_ek : Env (GInitTailCtx Δ))
    (hsm : KiSimShort (ρ_ek.get (Ext.wk sm)))
    (hlog : KiLogShort (ρ_ek.get (Ext.wk sm)))
    (hb0 : KiBaseShort (ρ_ek.get (Ext.wk bSt)))
    (hfS : ∀ se ∈ (ρ_ek.get (Ext.wk fgSh)).1, FgEntryShort se.2)
    (hbu : BundleValShort (ρ_ek.get (Ext.wk (Γ := GInitBuCtx Δ) .zero)))
    (hueS : PrinEntryShort (ρ_ek.get (Ext.wk (Γ := GInitUeCtx Δ) .zero)).2)
    (hikP8 : (ρ_ek.get (Ext.wk (Γ := GInitIkP8Ctx Δ) .zero)).length ≤ 32)
    (hspkP8 : (ρ_ek.get (Ext.wk (Γ := GInitSpkP8Ctx Δ) .zero)).length ≤ 32)
    (hopkP8 : ∀ o ∈ ρ_ek.get (Ext.wk (Γ := GInitBpCtx Δ) .zero), o.length ≤ 32)
    (hss32 : (ρ_ek.get (Ext.wk (Γ := GInitKrCtx Δ) .zero)).1.length ≤ 32)
    (hct1568 : (ρ_ek.get (Ext.wk (Γ := GInitKrCtx Δ) .zero)).2.length ≤ 1568)
    (hekSk32 : (ρ_ek.get (.succ .zero)).length ≤ 32)
    (hekPk32 : (ρ_ek.get .zero).length ≤ 32)
    {out : keyIndRespTy.denote × (simTy.denote × fgSessCtrTy.denote) × ℕ}
    (hy : out ∈ kiGSupp w hw (initiateGdhActiveTailC S f hasOpk sm bSt fgSh sendOpkCnt) ρ_ek) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.1.1 ∧ KiLogShort out.2.1.1 ∧
      (∀ se ∈ out.2.1.2.1, FgEntryShort se.2) := by
  unfold initiateGdhActiveTailC at hy
  obtain ⟨hik, hspk, _, hopk, hpq, _⟩ := hbu
  obtain ⟨spkSk, _, h21⟩ := mem_kiGSupp_bindV hw _ _ _ hy
  obtain ⟨p1, hp1, h22⟩ := mem_kiGSupp_bindV hw _ _ _ h21
  obtain ⟨p2, hp2, h23⟩ := mem_kiGSupp_bindV hw _ _ _ h22
  obtain ⟨p3, hp3, h24⟩ := mem_kiGSupp_bindV hw _ _ _ h23
  obtain ⟨p4, hp4, h25⟩ := mem_kiGSupp_bindV hw _ _ _ h24
  have h26 := mem_kiGSupp_letV hw _ _ _ h25
  obtain ⟨patchR, hpatch, h27⟩ := mem_kiGSupp_bindV hw _ _ _ h26
  have h28 := mem_kiGSupp_letV hw _ _ _ (mem_kiGSupp_letV hw _ _ _
    (mem_kiGSupp_letV hw _ _ _ (mem_kiGSupp_letV hw _ _ _ h27)))
  obtain ⟨hp, _, h29⟩ := mem_kiGSupp_bindV hw _ _ _ h28
  obtain ⟨prov, _, h30⟩ := mem_kiGSupp_bindV hw _ _ _ h29
  have h31 := mem_kiGSupp_letV hw _ _ _ h30
  obtain ⟨dkRand, hdkR, h32⟩ := mem_kiGSupp_bindV hw _ _ _ h31
  have h33 := mem_kiGSupp_letV hw _ _ _ (mem_kiGSupp_letV hw _ _ _ h32)
  obtain ⟨fh, _, hret⟩ := mem_kiGSupp_bindV hw _ _ _ h33
  have h1 := mem_kiGSupp_ret hw _ _ hret; subst h1
  have spf : DrKeyShort patchR.1 ∧ (∀ e ∈ patchR.2.1, FgEntryShort e) ∧
      (∀ se ∈ patchR.2.2.1, FgEntryShort se.2) := by
    refine CanonKiStepXCommon.mem_kiGSupp_fgPatchShadowC f.kFg hw _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hpatch
    · refine mem_kiGSupp_computePosC hw _ _ _ _ _ ?_ ?_ hp1; exact hueS.2.1; exact hspk
    · refine mem_kiGSupp_computePosC hw _ _ _ _ _ ?_ ?_ hp2; exact hekPk32; exact hik
    · refine mem_kiGSupp_computePosC hw _ _ _ _ _ ?_ ?_ hp3; exact hekPk32; exact hspk
    · refine mem_kiGSupp_computeOptPosInitC hw _ _ _ _ ?_ ?_ hp4; exact hekPk32; exact hopk
    · exact hss32
    · exact hsm.2.1
    · exact hfS
  have hdkRand : DrKeyShort dkRand := by
    refine CanonKiStepXCommon.mem_kiGSupp_chooseInitRandHC S f.kOn hw bSt .zero _ ?_ hdkR; exact hb0
  dsimp only [LegacyRespShort, KiSimShort, KiBaseShort, SessEntryShort, HdrValShort,
    eCaseOpt, rInitUnfresh, rHdr, hdMk, smUpd, smMk, stUpd,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stMk, seUpd, seMk,
    Expr.eval, eval_v_step, eval_v_zero]
  rcases fh with _ | _ <;>
    exact ⟨by first | exact ⟨spf.1, ⟨hueS.2.1, hekPk32, hct1568⟩⟩ | exact ⟨hueS.2.1, hekPk32, hct1568⟩,
      ⟨⟨hb0.1, hb0.2.1, hb0.2.2.1, fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hm
        · exact ⟨hikP8, hspkP8, hopkP8, hpq, hekSk32, spf.1, hdkRand, ⟨hueS.2.1, hekPk32, hct1568⟩⟩
        · exact hb0.2.2.2.1 s hm, hb0.2.2.2.2⟩, spf.2.1, hsm.2.2⟩, hlog, spf.2.2⟩

theorem kiGX_initiateGdhActiveShadowInnerBH_le {S : Setup} {w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (f : KeyIndKFuels) (hasOpk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₆ fgSessCtrTy) (sendOpkCnt : Var Γ₅ .nat) (x : Var Γ₄ initQTy)
    (ρ : Env Δ) (heq_base : (v bSt).eval ρ = ((v sm).eval ρ).1)
    (hpa : ParamsShort ((v pa).eval ρ)) (hsm : KiSimShort ((v sm).eval ρ)) :
    kiGX w (by omega) (initiateGdhActiveShadowInnerBH S f pa sm bSt fgSh sendOpkCnt hasOpk x) ρ ≤
      310000000 * f.kOn + 1000000 * f.kFg + 310000000 := by
  have hw0 : 0 < w := by omega
  have hb0 : KiBaseShort ((v bSt).eval ρ) := heq_base ▸ hsm.1
  unfold initiateGdhActiveShadowInnerBH
  refine kiGX_letV_noOp_le hw0 _ _ ρ (kiEX_eq_zero_of_noOp w _ rfl ρ) ?_
  rw [kiGX_ite hw0]
  have hg_le : kiEX w (.not (initGuardOkE hasOpk))
      (.cons (t := preKeyBundleTy) ((v x).snd.snd.eval ρ) ρ) ≤ 100 :=
    (kiEX_not_initGuardOkE_le w hasOpk _ ρ).trans (by omega)
  refine (Nat.add_le_add hg_le ?_).trans (by omega :
    100 + (310000000 * f.kOn + 1000000 * f.kFg + 309990000) ≤ _)
  refine ite_le_of_cases (fun _ => by rw [kiGX_ret]; exact kiEX_le_of_noOp) (fun hg_false => ?_)
  have hbu : BundleValShort (((v x).eval ρ).2.2) :=
    bundleValShort_of_not_initGuardOkE_false hasOpk _ ρ (Bool.eq_false_iff.mpr hg_false)
  refine kiGX_letV_noOp_le hw0 _ _ _ (by cases hasOpk <;> exact kiEX_eq_zero_of_noOp w _ rfl _) ?_
  refine kiGX_ite_noOp_le hw0 _ _ _ _ (kiEX_eq_zero_of_noOp w _ rfl _)
    (fun _ => by rw [kiGX_ret]; exact kiEX_le_of_noOp) (fun _ => ?_)
  refine kiGX_caseOptV_noOp_le hw0 _ _ _ _ (kiEX_eq_zero_of_noOp w _ rfl _)
    (fun _ => by rw [kiGX_ret]; exact kiEX_le_of_noOp) (fun ue hue_eq => ?_)
  have hueS : PrinEntryShort ue.2 := hb0.1 ue (mem_of_eFind_eval_some f.kOn _ _ _ hue_eq)
  refine kiGX_bindV_step hw0 _ _ _ 61000000
    (310000000 * f.kOn + 1000000 * f.kFg + 248990000) _ (by omega)
    (by rw [kiGX_gPrim hw0]
        refine le_trans (CanonKiStepXCommon.kiPX_bundleP8C_le hw0 hw192 _ _ hbu) ?_
        rw [kiEX_eq_zero_of_noOp w _ rfl _, Nat.zero_add])
    fun bp8 hbp8 => ?_
  rw [kiGSupp_gPrim hw0] at hbp8
  obtain ⟨hikP8, hspkP8, hopkP8⟩ := mem_kiPSupp_bundleP8C hw0 _ _ hbp8
  refine kiGX_letV_noOp_le hw0 _ _ _ (kiEX_eq_zero_of_noOp w _ rfl _) ?_
  refine kiGX_letV_noOp_le hw0 _ _ _ (kiEX_eq_zero_of_noOp w _ rfl _) ?_
  refine kiGX_letV_noOp_le hw0 _ _ _ (kiEX_eq_zero_of_noOp w _ rfl _) ?_
  refine (kiGX_initActPostBp_le hw hw192 f hasOpk pa sm bSt fgSh sendOpkCnt _ _
    (B_isTE := 248000000 * f.kOn + 1000000 * f.kFg + 248990000) ?_ ?_ ?_ ?_ ?_).trans (by omega)
  · exact hb0
  · exact hikP8
  · exact hspkP8
  · exact hopkP8
  · intro ρ_isTE hρ1
    refine (kiGX_initActMid_le hw hw192 f bSt _ ρ_isTE
      (B_v2 := 227600000 * f.kOn + 1000000 * f.kFg + 239370000)
      (by rw [hρ1]; exact hb0) (by rw [hρ1]; exact hbu)
      (by rw [hρ1]; exact hikP8) ?_).trans (by omega)
    intro ρ_v2 hρ2 hekSk32 hcoins32
    refine (kiGX_initActPostV2_le hw hw192 pa sm fgSh sendOpkCnt _ ρ_v2
      (B_tail := 227600000 * f.kOn + 1000000 * f.kFg + 167000000)
      (by rw [hρ2, hρ1]; exact hpa) (by rw [hρ2, hρ1]; exact hbu.2.2.2.2.1)
      hekSk32 hcoins32 ?_).trans (by omega)
    intro ρ_ek hρ3 hss32 hct1568 hekSk32' hekPk32'
    change kiGX w hw0 (initiateGdhActiveTailC S f hasOpk sm bSt fgSh sendOpkCnt) ρ_ek ≤ _
    exact kiGX_initiateGdhActiveTailC_le hw hw192 f hasOpk sm bSt fgSh sendOpkCnt ρ_ek
      (by rw [hρ3, hρ2, hρ1]; exact hsm) (by rw [hρ3, hρ2, hρ1]; exact hb0)
      (by rw [hρ3, hρ2, hρ1]; exact hbu) (by rw [hρ3, hρ2, hρ1]; exact hueS)
      (by rw [hρ3, hρ2, hρ1]; exact hikP8) (by rw [hρ3, hρ2, hρ1]; exact hspkP8)
      (by intro o ho; rw [hρ3, hρ2, hρ1] at ho; exact hopkP8 o ho)
      hss32 hct1568 hekSk32' hekPk32'

theorem mem_kiGSupp_initiateGdhActiveShadowInnerBH {S : Setup} {w : ℕ} (hw : 0 < w)
    (f : KeyIndKFuels) (hasOpk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₆ fgSessCtrTy) (sendOpkCnt : Var Γ₅ .nat) (x : Var Γ₄ initQTy)
    (ρ : Env Δ) (heq_base : (v bSt).eval ρ = ((v sm).eval ρ).1)
    (hpa : ParamsShort ((v pa).eval ρ)) (hsm : KiSimShort ((v sm).eval ρ))
    (hlog : KiLogShort ((v sm).eval ρ))
    (hfS : ∀ se ∈ ((v fgSh).eval ρ).1, FgEntryShort se.2)
    {out : keyIndRespTy.denote × (simTy.denote × fgSessCtrTy.denote) × ℕ}
    (hy : out ∈ kiGSupp w hw (initiateGdhActiveShadowInnerBH S f pa sm bSt fgSh sendOpkCnt hasOpk x) ρ) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.1.1 ∧ KiLogShort out.2.1.1 ∧
      (∀ se ∈ out.2.1.2.1, FgEntryShort se.2) := by
  have hb0 : KiBaseShort ((v bSt).eval ρ) := heq_base ▸ hsm.1
  unfold initiateGdhActiveShadowInnerBH at hy
  have h1 := mem_kiGSupp_letV hw _ _ _ hy
  rcases mem_kiGSupp_ite hw _ _ _ _ h1 with ⟨_, hr⟩ | ⟨hnot, h2⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hlog, hfS⟩
  · have hbu : BundleValShort (((v x).eval ρ).2.2) :=
      bundleValShort_of_not_initGuardOkE_false hasOpk _ ρ hnot
    have h3 := mem_kiGSupp_letV hw _ _ _ h2
    rcases mem_kiGSupp_ite hw _ _ _ _ h3 with ⟨_, hr⟩ | ⟨_, h4⟩
    · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hlog, hfS⟩
    · rcases mem_kiGSupp_caseOptV hw _ _ _ _ h4 with ⟨_, hr⟩ | ⟨ue, hue_eq, h5⟩
      · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hlog, hfS⟩
      · have hueS : PrinEntryShort ue.2 := hb0.1 ue (mem_of_eFind_eval_some f.kOn _ _ _ hue_eq)
        obtain ⟨bp8, hbp8, h6⟩ := mem_kiGSupp_bindV hw _ _ _ h5
        rw [kiGSupp_gPrim hw] at hbp8
        obtain ⟨hikP8, hspkP8, hopkP8⟩ := mem_kiPSupp_bundleP8C hw _ _ hbp8
        have h7 := mem_kiGSupp_letV hw _ _ _
          (mem_kiGSupp_letV hw _ _ _ (mem_kiGSupp_letV hw _ _ _ h6))
        obtain ⟨ok, _, h8⟩ := mem_kiGSupp_bindV hw _ _ _ h7
        rcases mem_kiGSupp_ite hw _ _ _ _ h8 with ⟨_, hr⟩ | ⟨_, h9⟩
        · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hlog, hfS⟩
        · have h10 := mem_kiGSupp_letV hw _ _ _ h9
          obtain ⟨ekSkRaw, hekSk, h11⟩ := mem_kiGSupp_bindV hw _ _ _ h10
          rw [kiGSupp_gPrim hw] at hekSk
          have hekSk32 : ekSkRaw.length ≤ 32 := (mem_kiPSupp_sBytes32_len hw _ hekSk).le
          obtain ⟨coins, _, h12⟩ := mem_kiGSupp_bindV hw _ _ _ h11
          obtain ⟨sigPk, _, h13⟩ := mem_kiGSupp_bindV hw _ _ _ h12
          obtain ⟨v1, _, h14⟩ := mem_kiGSupp_bindV hw _ _ _ h13
          obtain ⟨v2, _, h15⟩ := mem_kiGSupp_bindV hw _ _ _ h14
          rcases mem_kiGSupp_ite hw _ _ _ _ h15 with ⟨_, hr⟩ | ⟨_, h16⟩
          · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hlog, hfS⟩
          · obtain ⟨krOpt, hkrOpt, h17⟩ := mem_kiGSupp_bindV hw _ _ _ h16
            rw [kiGSupp_gPrim hw] at hkrOpt
            have hkrP := mem_kiPSupp_qKemEncaps_len hw _ _ hkrOpt
            rcases mem_kiGSupp_caseOptV hw _ _ _ _ h17 with ⟨_, hr⟩ | ⟨kr, hkr_eq, h18⟩
            · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hlog, hfS⟩
            · obtain ⟨hss32, hct1568⟩ := hkrP kr hkr_eq
              obtain ⟨ekPkRaw, hekPk, h19⟩ := mem_kiGSupp_bindV hw _ _ _ h18
              rw [kiGSupp_gPrim hw] at hekPk
              have hekPk32 : ekPkRaw.length ≤ 32 := mem_kiPSupp_qX25519Base_len hw _ _ hekPk
              have h20 := mem_kiGSupp_letV hw _ _ _ (mem_kiGSupp_letV hw _ _ _ h19)
              change out ∈ kiGSupp w hw (initiateGdhActiveTailC S f hasOpk sm bSt fgSh sendOpkCnt) _ at h20
              refine mem_kiGSupp_initiateGdhActiveTailC hw f hasOpk sm bSt fgSh sendOpkCnt _
                ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h20
              · exact hsm
              · exact hlog
              · exact hb0
              · exact hfS
              · exact hbu
              · exact hueS
              · exact hikP8
              · exact hspkP8
              · exact hopkP8
              · exact hss32
              · exact hct1568
              · exact ite_len_le (Nat.zero_le 32) hekSk32
              · exact ite_len_le hpa.1 hekPk32

theorem kiLX_gdhKindInitiateSessLegH_le (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (stSc : gdh1KeyActiveStateTy.denote × fgSessCtrTy.denote) (x : initQTy.denote)
    (hpa : ParamsShort stSc.1.1.1.1) (hsm : KiSimShort stSc.1.1.1.2) :
    kiLX w (by omega) (gdhKindInitiateSessLegH S f hasOpk) (.cons stSc (.cons x .nil)) ≤
      310000000 * f.kOn + 1000000 * f.kFg + 310000000 := by
  have hw0 : 0 < w := by omega
  unfold gdhKindInitiateSessLegH
  rw [kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl,
    kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl,
    kiLX_letV_noOp hw0 _ _ rfl]
  refine kiLX_bindV_step hw0 _ _ _
    (310000000 * f.kOn + 1000000 * f.kFg + 310000000) 0 _ (by omega) ?_
    fun _ _ => by rw [kiLX_ret]; exact kiEX_le_of_noOp
  rw [kiLX_liftGdhComp]
  exact kiGX_initiateGdhActiveShadowInnerBH_le hw64 hw192 f hasOpk _ _ _ _ _ _ _ rfl hpa hsm

theorem mem_kiLSupp_gdhKindInitiateSessLegH (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool) {w : ℕ}
    (hw : 0 < w)
    (stSc : gdh1KeyActiveStateTy.denote × fgSessCtrTy.denote) (x : initQTy.denote)
    (hpa : ParamsShort stSc.1.1.1.1) (hsm : KiSimShort stSc.1.1.1.2)
    (hlog : KiLogShort stSc.1.1.1.2) (hfS : ∀ se ∈ stSc.2.1, FgEntryShort se.2)
    {out : keyIndRespTy.denote × gdh1KeyActiveStateTy.denote × fgSessCtrTy.denote}
    (hy : out ∈ kiLSupp w hw (gdhKindInitiateSessLegH S f hasOpk) (.cons stSc (.cons x .nil))) :
    LegacyRespShort out.1 ∧ ParamsShort out.2.1.1.1.1 ∧ KiSimShort out.2.1.1.1.2 ∧
      KiLogShort out.2.1.1.1.2 ∧ (∀ se ∈ out.2.2.1, FgEntryShort se.2) := by
  unfold gdhKindInitiateSessLegH at hy
  have hy7 := mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _
    (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _
      (mem_kiLSupp_letV hw _ _ _ hy))))))
  obtain ⟨res, hres, hret⟩ := mem_kiLSupp_bindV hw _ _ _ hy7
  have e0 := mem_kiLSupp_ret hw _ _ hret; subst e0
  rw [kiLSupp_liftGdhComp] at hres
  have hinner : LegacyRespShort res.1 ∧ KiSimShort res.2.1.1 ∧ KiLogShort res.2.1.1 ∧
      (∀ se ∈ res.2.1.2.1, FgEntryShort se.2) := by
    refine mem_kiGSupp_initiateGdhActiveShadowInnerBH hw f hasOpk _ _ _ _ _ _ _ rfl
      ?_ ?_ ?_ ?_ hres
    · exact hpa
    · exact hsm
    · exact hlog
    · exact hfS
  exact ⟨hinner.1, hpa, hinner.2.1, hinner.2.2.1, hinner.2.2.2⟩

/-! ### `finishAcceptGdhHC`, `gdhKindAcceptOpkSessLegH`, `gdhKindAcceptNoOpkSessLegH`, & `gdhKindRoArm` -/

theorem kiLX_gdhKindAcceptOpkSessLegH_le (S : Setup) (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (stSc : gdh1KeyActiveStateTy.denote × fgSessCtrTy.denote) (x : accQTy.denote)
    (hsm : KiSimShort stSc.1.1.1.2) (hct : x.2.2.2.2.2.2.2.2.length ≤ 116508) :
    kiLX w (by omega) (gdhKindAcceptOpkSessLegH S f) (.cons stSc (.cons x .nil)) ≤
      144000000 * f.kOn + 1000000 * f.kFg + 570000000 := by
  have hw0 : 0 < w := by omega
  unfold gdhKindAcceptOpkSessLegH
  rw [kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl,
    kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl,
    kiLX_letV_noOp hw0 _ _ rfl]
  refine kiLX_bindV_step hw0 _ _ _
    (144000000 * f.kOn + 1000000 * f.kFg + 570000000) 0 _ (by omega) ?_
    fun _ _ => by rw [kiLX_ret]; exact kiEX_le_of_noOp
  rw [kiLX_liftGdhComp]
  refine (kiGX_acceptOpkGdh2ShadowBH_le S f hw64 hw192 _ _ _ _ _ _ ?_ ?_ ?_).trans (by omega)
  · exact hsm
  · exact hsm.1
  · exact hct

theorem mem_kiLSupp_gdhKindAcceptOpkSessLegH (S : Setup) (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    (stSc : gdh1KeyActiveStateTy.denote × fgSessCtrTy.denote) (x : accQTy.denote)
    (hpa : ParamsShort stSc.1.1.1.1) (hsm : KiSimShort stSc.1.1.1.2)
    (hlog : KiLogShort stSc.1.1.1.2) (hfS : ∀ se ∈ stSc.2.1, FgEntryShort se.2)
    (hct : x.2.2.2.2.2.2.2.2.length ≤ 116508)
    {out : keyIndRespTy.denote × gdh1KeyActiveStateTy.denote × fgSessCtrTy.denote}
    (hy : out ∈ kiLSupp w hw (gdhKindAcceptOpkSessLegH S f) (.cons stSc (.cons x .nil))) :
    LegacyRespShort out.1 ∧ ParamsShort out.2.1.1.1.1 ∧ KiSimShort out.2.1.1.1.2 ∧
      KiLogShort out.2.1.1.1.2 ∧ (∀ se ∈ out.2.2.1, FgEntryShort se.2) := by
  unfold gdhKindAcceptOpkSessLegH at hy
  have hy7 := mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _
    (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _
      (mem_kiLSupp_letV hw _ _ _ hy))))))
  obtain ⟨res, hres, hret⟩ := mem_kiLSupp_bindV hw _ _ _ hy7
  have e0 := mem_kiLSupp_ret hw _ _ hret; subst e0
  rw [kiLSupp_liftGdhComp] at hres
  have sr : LegacyRespShort res.1 ∧ KiSimShort res.2.1 ∧ (∀ se ∈ res.2.2.1, FgEntryShort se.2) ∧
      KiLogShort res.2.1 := by
    refine mem_kiGSupp_acceptOpkGdh2ShadowBH_log (P := fun l => ∀ sec ∈ l, sec.length ≤ 116508)
      S f hw _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ hres
    · exact hsm
    · exact hlog
    · exact hsm.1
    · exact hfS
    · exact hct
  exact ⟨sr.1, hpa, sr.2.1, sr.2.2.2, sr.2.2.1⟩

theorem kiLX_gdhKindAcceptNoOpkSessLegH_le (S : Setup) (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (stSc : gdh1KeyActiveStateTy.denote × fgSessCtrTy.denote) (x : accQTy.denote)
    (hsm : KiSimShort stSc.1.1.1.2) (hct : x.2.2.2.2.2.2.2.2.length ≤ 116508) :
    kiLX w (by omega) (gdhKindAcceptNoOpkSessLegH S f) (.cons stSc (.cons x .nil)) ≤
      144000000 * f.kOn + 1000000 * f.kFg + 530000000 := by
  have hw0 : 0 < w := by omega
  unfold gdhKindAcceptNoOpkSessLegH
  rw [kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl,
    kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl, kiLX_letV_noOp hw0 _ _ rfl]
  refine kiLX_bindV_step hw0 _ _ _
    (144000000 * f.kOn + 1000000 * f.kFg + 530000000) 0 _ (by omega) ?_
    fun _ _ => by rw [kiLX_ret]; exact kiEX_le_of_noOp
  rw [kiLX_liftGdhComp]
  refine (kiGX_acceptNoOpkGdhShadowBH_le S f hw64 hw192 _ _ _ _ _ ?_ ?_ ?_).trans (by omega)
  · exact hsm
  · exact hsm.1
  · exact hct

theorem mem_kiLSupp_gdhKindAcceptNoOpkSessLegH (S : Setup) (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    (stSc : gdh1KeyActiveStateTy.denote × fgSessCtrTy.denote) (x : accQTy.denote)
    (hpa : ParamsShort stSc.1.1.1.1) (hsm : KiSimShort stSc.1.1.1.2)
    (hlog : KiLogShort stSc.1.1.1.2) (hfS : ∀ se ∈ stSc.2.1, FgEntryShort se.2)
    (hct : x.2.2.2.2.2.2.2.2.length ≤ 116508)
    {out : keyIndRespTy.denote × gdh1KeyActiveStateTy.denote × fgSessCtrTy.denote}
    (hy : out ∈ kiLSupp w hw (gdhKindAcceptNoOpkSessLegH S f) (.cons stSc (.cons x .nil))) :
    LegacyRespShort out.1 ∧ ParamsShort out.2.1.1.1.1 ∧ KiSimShort out.2.1.1.1.2 ∧
      KiLogShort out.2.1.1.1.2 ∧ (∀ se ∈ out.2.2.1, FgEntryShort se.2) := by
  unfold gdhKindAcceptNoOpkSessLegH at hy
  have hy6 := mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _
    (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ (mem_kiLSupp_letV hw _ _ _ hy)))))
  obtain ⟨res, hres, hret⟩ := mem_kiLSupp_bindV hw _ _ _ hy6
  have e0 := mem_kiLSupp_ret hw _ _ hret; subst e0
  rw [kiLSupp_liftGdhComp] at hres
  have sr : LegacyRespShort res.1 ∧ KiSimShort res.2.1 ∧ (∀ se ∈ res.2.2.1, FgEntryShort se.2) ∧
      KiLogShort res.2.1 := by
    refine mem_kiGSupp_acceptNoOpkGdhShadowBH_log (P := fun l => ∀ sec ∈ l, sec.length ≤ 116508)
      S f hw _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ hres
    · exact hsm
    · exact hlog
    · exact hsm.1
    · exact hfS
    · exact hct
  exact ⟨sr.1, hpa, sr.2.1, sr.2.2.2, sr.2.2.1⟩

theorem kiTX_gdhKindRoArm_le (S : Setup) (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (sec : Bytes) (st : gdh1KeyActiveKindStateTy.denote) (q : ((pqKeyIndCodec S).Q).denote)
    (hst : GdhStepStateShort st) (hsec : sec.length ≤ 116508) :
    kiTX w (by omega) (gdhKindRoArm S f) (.cons sec (.cons st (.cons q .nil))) ≤
      15000000 * bits f.kAvl + 1000000 * f.kOn + 30000000 := by
  have hw0 : 0 < w := by omega
  unfold gdhKindRoArm
  refine kiTX_bind_step hw0 _ _ _
    (15000000 * bits f.kAvl + 1000000 * f.kOn + 25000000) 0
    (15000000 * bits f.kAvl + 1000000 * f.kOn + 30000000) (by omega) ?_
    fun _ _ => by rw [kiTX_ret, exprExtra_eq_zero_of_noOp (pqEMF w) _ (by rfl) _]
  rw [kiTX_runAt2]
  change 0 + 0 + 0 +
    kiTX w hw0 (roParsedShadowAtomicC gdhLift1Key f) (.cons (st.1.1.1.2, st.2) (.cons sec .nil)) ≤ _
  simp only [Nat.zero_add]
  exact (CanonKiStepXCommon.kiTX_roParsedShadowAtomicC_le_tight f hw64 hw192 (st.1.1.1.2, st.2)
    sec hst.2.2.2 hsec).trans (by omega)

theorem mem_kiTSupp_gdhKindRoArm (S : Setup) (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    (sec : Bytes) (st : gdh1KeyActiveKindStateTy.denote) (q : ((pqKeyIndCodec S).Q).denote)
    (hst : GdhStepStateShort st) (hsec : sec.length ≤ 116508)
    {out : ((pqKeyIndCodec S).R).denote × gdh1KeyActiveKindStateTy.denote}
    (hy : out ∈ kiTSupp w hw (gdhKindRoArm S f) (.cons sec (.cons st (.cons q .nil)))) :
    KeyIndRespShort out.1 ∧ GdhStepStateShort out.2 := by
  unfold gdhKindRoArm at hy
  obtain ⟨r, hr0, hret⟩ := mem_kiTSupp_bind hw _ _ _ hy
  have e0 := mem_kiTSupp_ret hw _ _ hret
  have hr2 := mem_kiTSupp_runAt2 hw (.pair (.snd (.fst (.fst (.fst .v1)))) (.snd .v1)) .v0
    (roParsedShadowAtomicC gdhLift1Key f) (.cons sec (.cons st (.cons q .nil))) hr0
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get] at hr2
  have hsm_eq : projVal simTy st.1.1.1.2 = (projVal gdh1KeyActiveStateTy st.1).1.1.2 := rfl
  have hsmS : KiSimShort (projVal simTy st.1.1.1.2) := hsm_eq.symm ▸ hst.2.1
  have hlogS : KiLogShort (projVal simTy st.1.1.1.2) := hsm_eq.symm ▸ hst.2.2.1
  have hro := CanonKiStepXCommon.mem_kiTSupp_roParsedShadowAtomicC_log f hw (st.1.1.1.2, st.2)
    sec hsmS hst.2.2.2 hr2
  subst e0
  refine ⟨hro.1, ?_⟩
  unfold GdhStepStateShort
  dsimp only [Expr.eval, Expr.v0, Expr.v2, Env.get]
  exact ⟨hst.1, hro.2.1, hro.2.2.2 hlogS hsec, hro.2.2.1⟩

end GdhLegsIrred

end GdhLegs

/-! ## 5. Top-Level `#12` (`PQ-KI-SIM-gdh` / `canonKiTGdhR`) Theorems -/

public section TopLevel

/-- Guarded-support equality between `keyIndNativeSigDdhAns keyIndAnsCap` and `kiTSupp`
on every normalized `pqSigAndDdhIface` computation `kiTComp w hw c`. -/
theorem kiTComp_gsupp_eq_kiTSupp {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) (ρ : Env Γ) :
    gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (keyIndNativeSigDdhAns keyIndAnsCap) (wireEval (kiTComp w hw c) ρ) =
      kiTSupp w hw c ρ :=
  Computational.Proofs.WordRAM.Compile.CompXBCongrA.wireEval_gsupp_congr
    (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
    (keyIndNativeSigDdhAns keyIndAnsCap) (kiNRAns keyIndAnsCap)
    (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiFinite.keyIndNativeSigDdhAns_iff_kiNRAns
      tightWidths keyIndAnsCap)
    (kiTComp w hw c)
    (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin.canonKiTrunc_queriesIn
      (pqBaseSampFn w hw) tightWidths c) ρ

set_option allowUnsafeReducibility true in
attribute [local irreducible] kiTSupp

private theorem mem_kiTSupp_of_gsupp_handle (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S)
    {v : ((pqKeyIndCodec S).R).denote × gdh1KeyActiveKindStateTy.denote}
    (hv : v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTGdhR S b w hw).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :
    v ∈ kiTSupp w hw (gdh1KeyKindHandleCH S b)
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
  rwa [← kiTComp_gsupp_eq_kiTSupp hw (gdh1KeyKindHandleCH S b) _]

private theorem exactX_canonKiTGdh_handle_eq_kiTX (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw0 : 0 < w) (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S) :
    exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw0)
      (canonKiTGdhR S b w hw0).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) =
    kiTX w hw0 (gdh1KeyKindHandleCH S b)
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := rfl

set_option allowUnsafeReducibility true in
attribute [local irreducible] kiTX

private theorem gdhNoFg_done {st : gdh1KeyActiveKindStateTy.denote}
    {r : keyIndRespTy.denote × gdh1KeyActiveStateTy.denote} (hst : GdhStepStateShort st)
    (h1 : LegacyRespShort r.1) (h2 : ParamsShort r.2.1.1.1) (h3 : KiSimShort r.2.1.1.2)
    (h4 : KiLogShort r.2.1.1.2) :
    KeyIndRespShort (embedVal keyIndRespTy r.1) ∧
      GdhStepStateShort (embedVal gdh1KeyActiveStateTy r.2, st.2) :=
  ⟨keyIndRespShort_embedVal h1, by unfold GdhStepStateShort; rw [projVal_embedVal]; exact ⟨h2, h3, h4, hst.2.2.2⟩⟩

private theorem gdhSess_done {st : gdh1KeyActiveKindStateTy.denote}
    {r : keyIndRespTy.denote × gdh1KeyActiveStateTy.denote × fgSessCtrTy.denote}
    (hst : GdhStepStateShort st) (h1 : LegacyRespShort r.1) (h2 : ParamsShort r.2.1.1.1.1)
    (h3 : KiSimShort r.2.1.1.1.2) (h4 : KiLogShort r.2.1.1.1.2)
    (h5 : ∀ se ∈ r.2.2.1, FgEntryShort se.2) :
    KeyIndRespShort (embedVal keyIndRespTy r.1) ∧
      GdhStepStateShort (embedVal gdh1KeyActiveStateTy r.2.1,
        (embedVal fgSessCtrTy r.2.2).1, (embedVal fgSessCtrTy r.2.2).2, st.2.2.2) := by
  refine ⟨keyIndRespShort_embedVal h1, ?_⟩
  unfold GdhStepStateShort; rw [projVal_embedVal]
  refine ⟨h2, h3, h4, ?_, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
  change ∀ se ∈ projVal (.list seqFgEntryTy) (embedVal (.list seqFgEntryTy) r.2.2.1), FgEntryShort se.2
  rw [projVal_embedVal]; exact h5

private theorem gdhWrapBase_mem {S : Setup} {w : ℕ} (hw : 0 < w)
    {qAtomTy : Ty pqAtomicSig} {qPayTy : PT}
    (payE : Expr pqAtomicOps [qAtomTy, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] (embedTy qPayTy))
    (body : Var [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] keyIndStateTy →
      Var [gdh1KeyActiveStateTy, qPayTy] qPayTy →
      Comp pqxdhOps pqPrimIface
        [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy]
        (.prod keyIndRespTy keyIndStateTy))
    (x : qAtomTy.denote) (st : gdh1KeyActiveKindStateTy.denote) (q : (pqKeyIndCodec S).Q.denote)
    (hst : GdhStepStateShort st)
    (hbody : ∀ (ρ' : Env [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy]) r,
      KiBaseShort (ρ'.get .zero) → r ∈ kiPSupp w hw (body .zero (.succ .zero)) ρ' →
      LegacyRespShort r.1 ∧ KiBaseShort r.2)
    {v : ((pqKeyIndCodec S).R).denote × gdh1KeyActiveKindStateTy.denote}
    (hv : v ∈ kiTSupp w hw (liftSigDdhNoFgArm S payE
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt u =>
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapBase2 pa2 sm (body bSt u)))
      (.cons x (.cons st (.cons q .nil)))) :
    KeyIndRespShort v.1 ∧ GdhStepStateShort v.2 := by
  obtain ⟨r, hr, rfl⟩ := mem_kiTSupp_liftSigDdhNoFgArm hw payE _ x st q hv
  obtain ⟨h1, h2, h3, h4⟩ := mem_kiLSupp_gdhWrapDelegNoFgLeg hw _ _ _ hst.1
    (fun ρ' _ hb_eq hsm_eq h =>
      let h' := CanonKiStepXCommon.mem_kiGSupp_wrapBase2_log hw
        (Γ₁ := [params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy])
        (Γ₂ := [simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy])
        .zero .zero _ ρ'
        (by change KiSimShort (ρ'.get (.succ .zero)); rw [hsm_eq]; exact hst.2.1)
        (fun r0 hc => hbody ρ' r0 (by change KiBaseShort (ρ'.get .zero); rw [hb_eq]; exact hst.2.1.1) hc) h
      ⟨h'.1, h'.2.2.1, h'.2.2.2 (by change KiLogShort (ρ'.get (.succ .zero)); rw [hsm_eq]; exact hst.2.2.1)⟩) hr
  exact gdhNoFg_done hst h1 h2 h3 h4

private theorem gdhWrapBase_zero_le {S : Setup} {w : ℕ} (hw : 0 < w)
    {qAtomTy : Ty pqAtomicSig} {qPayTy : PT}
    (payE : Expr pqAtomicOps [qAtomTy, gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] (embedTy qPayTy))
    (body : Var [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy] keyIndStateTy →
      Var [gdh1KeyActiveStateTy, qPayTy] qPayTy →
      Comp pqxdhOps pqPrimIface
        [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy]
        (.prod keyIndRespTy keyIndStateTy))
    (x : qAtomTy.denote) (st : gdh1KeyActiveKindStateTy.denote) (q : (pqKeyIndCodec S).Q.denote)
    {Bp : ℕ} (hpay : exprExtra (pqEMF w) payE (.cons x (.cons st (.cons q .nil))) ≤ Bp)
    (hzero : ∀ ρ', kiPX w hw (body .zero (.succ .zero)) ρ' = 0) :
    kiTX w hw (liftSigDdhNoFgArm S payE
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt u =>
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapBase2 pa2 sm (body bSt u)))
      (.cons x (.cons st (.cons q .nil))) ≤ Bp :=
  (kiTX_liftSigDdhNoFgArm_le hw payE _ x st q (Bp := Bp) (Ba := 0) hpay
    (kiLX_gdhWrapDelegNoFgLeg_le hw _ _ _ (B := 0) fun ρ' _ _ =>
      kiGX_wrapBase2_le hw
        (Γ₁ := [params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy])
        (Γ₂ := [simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, qPayTy])
        .zero .zero _ ρ' (le_of_eq (hzero ρ')))).trans (by omega)

/-- **`canonKiTGdhR.handle` preserves `GdhStepStateShort` and produces `KeyIndRespShort` responses**
(`NoDhSecretsKeyInd v.1` and `5 + (keyIndRSer w []).time v.1 + 5 ≤ 1200010`, directly discharging
`PqPhaseCodecAt.keyInd_dsStep_at`'s `hResp` premise!) **unconditionally** for every query `t` with
`((keyIndGame S).encQ t).length ≤ n`. -/
theorem canonKiTGdh_handle_short (S : Setup) (b : QueryBudget) {w n : ℕ} (hw : 0 < w)
    (hn : n ≤ ramWireMax) (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S)
    (hst : GdhStepStateShort st)
    (hq : ((keyIndGame S).encQ t).length ≤ n)
    {v : ((pqKeyIndCodec S).R).denote × gdh1KeyActiveKindStateTy.denote}
    (hv : v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTGdhR S b w hw).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :
    KeyIndRespShort v.1 ∧ NoDhSecretsKeyInd v.1 ∧
      5 + (keyIndRSer w []).time v.1 + 5 ≤ 1200010 ∧ GdhStepStateShort v.2 := by
  have hv' := mem_kiTSupp_of_gsupp_handle S b hw st t hv
  suffices hs : KeyIndRespShort v.1 ∧ GdhStepStateShort v.2 by
    have hnd := noDhSecretsKeyInd_of_respShort hs.1
    have htm := keyIndRSer_time_le_1200k w (π := []) (by simp) t hs.1
    exact ⟨hs.1, hnd, by omega, hs.2⟩
  let f := keyIndKFuelsOfBudget S b
  unfold gdh1KeyKindHandleCH at hv'; dsimp only at hv'; rw [kiTSupp_dispatchKeyIndQ] at hv'
  cases t with
  | initPrin u =>
    obtain ⟨r, hr, rfl⟩ := mem_kiTSupp_liftSigDdhNoFgArm hw (aop (.finVal S.N_id) .v0) (gdhKindInitPrinLeg f.kOn) u st _ hv'
    obtain ⟨h1, h2, h3, h4⟩ := mem_kiLSupp_gdhKindInitPrinLeg hw f.kOn _ _ hst.1 hst.2.1 hst.2.2.1 hr
    exact gdhNoFg_done hst h1 h2 h3 h4
  | corruptIK u =>
    exact gdhWrapBase_mem hw (aop (.finVal S.N_id) .v0)
      (fun bSt u => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.corruptB f.kOn bSt u)
      u st _ hst (fun ρ' _ hb hc => CanonKiStepXCommon.mem_kiPSupp_corruptB f.kOn hw .zero (.succ .zero) ρ' hb hc) hv'
  | genSPK u j =>
    obtain ⟨r, hr, rfl⟩ := mem_kiTSupp_liftSigDdhNoFgArm hw (finPairToNatE S.N_id S.N_recv .v0) (gdhKindGenSpkLegH f.kOn) (u, j) st _ hv'
    obtain ⟨h1, h2, h3, h4⟩ := mem_kiLSupp_gdhKindGenSpkLegH hw f.kOn _ _ hst.1 hst.2.1 hst.2.2.1 hr
    exact gdhNoFg_done hst h1 h2 h3 h4
  | genOPK u j o =>
    obtain ⟨r, hr, rfl⟩ := mem_kiTSupp_liftSigDdhNoFgArm hw (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (gdhKindGenOpkLeg f.kOn) (u, (j, o)) st _ hv'
    obtain ⟨h1, h2, h3, h4⟩ := mem_kiLSupp_gdhKindGenOpkLeg hw f.kOn _ _ hst.1 hst.2.1 hst.2.2.1 hr
    exact gdhNoFg_done hst h1 h2 h3 h4
  | initiateOPK u i bu =>
    obtain ⟨r, hr, rfl⟩ := mem_kiTSupp_liftSigDdhSessArm hw (initPayToNatE S.N_send_opk S .v0) (gdhKindInitiateSessLegH S f true) (u, (i, _root_.ReductionDsl.bundleV bu)) st _ hv'
    have hpay : projVal initQTy ((initPayToNatE S.N_send_opk S .v0).eval (.cons (u, (i, _root_.ReductionDsl.bundleV bu)) (.cons st (.cons ((pqKeyIndCodec S).qenc (.initiateOPK u i bu)) .nil)))) = (u.val, (i.val, projVal preKeyBundleTy (_root_.ReductionDsl.bundleV bu))) := rfl
    rw [hpay] at hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_kiLSupp_gdhKindInitiateSessLegH S f true hw (projVal gdh1KeyActiveStateTy st.1, projVal fgSessCtrTy (st.2.1, st.2.2.1)) (u.val, (i.val, projVal preKeyBundleTy (_root_.ReductionDsl.bundleV bu))) hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hr
    exact gdhSess_done hst h1 h2 h3 h4 h5
  | initiateNoOPK u i bu =>
    obtain ⟨r, hr, rfl⟩ := mem_kiTSupp_liftSigDdhSessArm hw (initPayToNatE S.N_send_no_opk S .v0) (gdhKindInitiateSessLegH S f false) (u, (i, _root_.ReductionDsl.bundleV bu)) st _ hv'
    have hpay : projVal initQTy ((initPayToNatE S.N_send_no_opk S .v0).eval (.cons (u, (i, _root_.ReductionDsl.bundleV bu)) (.cons st (.cons ((pqKeyIndCodec S).qenc (.initiateNoOPK u i bu)) .nil)))) = (u.val, (i.val, projVal preKeyBundleTy (_root_.ReductionDsl.bundleV bu))) := rfl
    rw [hpay] at hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_kiLSupp_gdhKindInitiateSessLegH S f false hw (projVal gdh1KeyActiveStateTy st.1, projVal fgSessCtrTy (st.2.1, st.2.2.1)) (u.val, (i.val, projVal preKeyBundleTy (_root_.ReductionDsl.bundleV bu))) hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hr
    exact gdhSess_done hst h1 h2 h3 h4 h5
  | acceptOPK k j o h =>
    obtain ⟨r, hr, rfl⟩ := mem_kiTSupp_liftSigDdhSessArm hw (accPayToNatE S.N_opk S .v0) (gdhKindAcceptOpkSessLegH S f) (k, (j, (o, _root_.ReductionDsl.hdrV h))) st _ hv'
    have hpay : projVal accQTy ((accPayToNatE S.N_opk S .v0).eval (.cons (k, (j, (o, _root_.ReductionDsl.hdrV h))) (.cons st (.cons ((pqKeyIndCodec S).qenc (.acceptOPK k j o h)) .nil)))) = (k.val, (j.val, (o.val, projVal handshakeHdrTy (_root_.ReductionDsl.hdrV h)))) := rfl
    rw [hpay] at hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_kiLSupp_gdhKindAcceptOpkSessLegH S f hw (projVal gdh1KeyActiveStateTy st.1, projVal fgSessCtrTy (st.2.1, st.2.2.1)) (k.val, (j.val, (o.val, projVal handshakeHdrTy (_root_.ReductionDsl.hdrV h)))) hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 (keyIndGame_acceptOPK_kemCt_len_le hn hq) hr
    exact gdhSess_done hst h1 h2 h3 h4 h5
  | acceptNoOPK k j l h =>
    obtain ⟨r, hr, rfl⟩ := mem_kiTSupp_liftSigDdhSessArm hw (accPayToNatE S.N_no_opk S .v0) (gdhKindAcceptNoOpkSessLegH S f) (k, (j, (l, _root_.ReductionDsl.hdrV h))) st _ hv'
    have hpay : projVal accQTy ((accPayToNatE S.N_no_opk S .v0).eval (.cons (k, (j, (l, _root_.ReductionDsl.hdrV h))) (.cons st (.cons ((pqKeyIndCodec S).qenc (.acceptNoOPK k j l h)) .nil)))) = (k.val, (j.val, (l.val, projVal handshakeHdrTy (_root_.ReductionDsl.hdrV h)))) := rfl
    rw [hpay] at hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_kiLSupp_gdhKindAcceptNoOpkSessLegH S f hw (projVal gdh1KeyActiveStateTy st.1, projVal fgSessCtrTy (st.2.1, st.2.2.1)) (k.val, (j.val, (l.val, projVal handshakeHdrTy (_root_.ReductionDsl.hdrV h)))) hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 (keyIndGame_acceptNoOPK_kemCt_len_le hn hq) hr
    exact gdhSess_done hst h1 h2 h3 h4 h5
  | testSession sid =>
    exact gdhWrapBase_mem hw (finSidToNatExpr S .v0)
      (fun bSt sid => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.testB f.kOn bSt sid)
      (_root_.ReductionDsl.sidV sid) st _ hst (fun ρ' _ hb hc => CanonKiStepXCommon.mem_kiPSupp_testB f.kOn hw .zero (.succ .zero) ρ' hb hc) hv'
  | roQuery sec =>
    exact mem_kiTSupp_gdhKindRoArm S f hw sec st _ hst (keyIndGame_roQuery_len_le_wireMax hn hq) hv'
  | revealDhSecrets =>
    dsimp only at hv'; have e0 := mem_kiTSupp_ret hw _ _ hv'; subst e0; exact ⟨trivial, hst⟩
  | revealSessionKey sid =>
    exact gdhWrapBase_mem hw (finSidToNatExpr S .v0)
      (fun bSt sid => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.revealB f.kOn bSt sid)
      (_root_.ReductionDsl.sidV sid) st _ hst (fun ρ' _ hb hc => CanonKiStepXCommon.mem_kiPSupp_revealB f.kOn hw .zero (.succ .zero) ρ' hb hc) hv'
  | registerKey sk =>
    obtain ⟨r, hr, rfl⟩ := mem_kiTSupp_liftSigDdhNoFgArm hw .v0
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt sk =>
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapSim2 pa2
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.registerGdhB sm bSt sk))
      sk st _ hv'
    obtain ⟨h1, h2, h3, h4⟩ := mem_kiLSupp_gdhWrapDelegNoFgLeg hw _ _ _ hst.1
      (fun ρ' _ hb_eq hsm_eq h =>
        let h' := CanonKiStepXCommon.mem_kiGSupp_wrapSim2_gen hw
          (Γ₁ := [params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, B 32])
          .zero _ ρ' (fun s => KiSimShort s ∧ KiLogShort s)
          (fun _ hc =>
            let hr' := CanonKiStepXCommon.mem_kiGSupp_registerGdhB_log hw
              (Γ₂ := [simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, B 32])
              (Γ₃ := [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, B 32])
              (Γ₄ := [gdh1KeyActiveStateTy, B 32]) .zero .zero (.succ .zero) ρ'
              (by change KiSimShort (ρ'.get (.succ .zero)); rw [hsm_eq]; exact hst.2.1)
              (by change KiBaseShort (ρ'.get .zero); rw [hb_eq]; exact hst.2.1.1) hc
            ⟨hr'.1, hr'.2.1, hr'.2.2 (by change KiLogShort (ρ'.get (.succ .zero)); rw [hsm_eq]; exact hst.2.2.1)⟩) h
        ⟨h'.1, h'.2.2.1, h'.2.2.2⟩) hr
    exact gdhNoFg_done hst h1 h2 h3 h4
  | revealSpkSk u j =>
    exact gdhWrapBase_mem hw (finPairToNatE S.N_id S.N_recv .v0)
      (fun bSt x => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.revealSpkB f.kOn bSt x)
      (u, j) st _ hst (fun ρ' _ hb hc => CanonKiStepXCommon.mem_kiPSupp_revealSpkB f.kOn hw .zero (.succ .zero) ρ' hb hc) hv'

/-- **Per-kind `0` (`online`) dynamic `exactX` bound for `canonKiTGdhR.handle`:**
`≤ 330_000_000 * min b.q_on b.q_total + 1_000_000 * min b.q_ro b.q_total + 600_000_000`. -/
theorem canonKiTGdh_exactX_handle_kind0 (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax) (hFit : SetupFits32 S)
    (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S)
    (hk : keyIndQueryKind t = 0)
    (hst : GdhStepStateShort st)
    (hq : ((keyIndGame S).encQ t).length ≤ n) :
    exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
      (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w (by omega))
      (canonKiTGdhR S b w (by omega)).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      330000000 * min b.q_on b.q_total + 1000000 * min b.q_ro b.q_total + 600000000 := by
  have hw0 : 0 < w := by omega
  rw [exactX_canonKiTGdh_handle_eq_kiTX S b hw0 st t]
  have ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩ := hFit
  let f := keyIndKFuelsOfBudget S b
  have hkFg : f.kFg ≤ min b.q_on b.q_total + min b.q_ro b.q_total := Nat.min_le_right _ _
  have hkOn : f.kOn = min b.q_on b.q_total := rfl
  have hfinId : ∀ (u : Fin S.N_id) (st' : gdh1KeyActiveKindStateTy.denote) (q' : (pqKeyIndCodec S).Q.denote),
      exprExtra (pqEMF w) (aop (.finVal S.N_id) .v0) (.cons u (.cons st' (.cons q' .nil))) ≤ 10000 :=
    fun u _ _ => by change 0 + (pqEMF w).opX (.finVal S.N_id) u ≤ 10000; rw [Nat.zero_add]; exact pqEMF_opX_finVal_le_10k hw64 hId u
  unfold gdh1KeyKindHandleCH; dsimp only; rw [kiTX_dispatchKeyIndQ]
  cases t with
  | initPrin u =>
    refine le_trans (kiTX_liftSigDdhNoFgArm_le hw0 (aop (.finVal S.N_id) .v0) (gdhKindInitPrinLeg f.kOn) u st _ (Bp := 10000) (Ba := 21000000)
      (hfinId u _ _) (kiLX_gdhKindInitPrinLeg_le hw64 hw192 f.kOn _ _)) (by omega)
  | corruptIK u =>
    exact le_trans (gdhWrapBase_zero_le hw0 (aop (.finVal S.N_id) .v0)
      (fun bSt u => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.corruptB f.kOn bSt u) u st _
      (hfinId u _ _) (fun ρ' => Nat.eq_zero_of_le_zero (CanonKiStepXCommon.kiPX_corruptB_le f.kOn hw0 .zero (.succ .zero) ρ'))) (by omega)
  | genSPK u j =>
    refine le_trans (kiTX_liftSigDdhNoFgArm_le hw0 (finPairToNatE S.N_id S.N_recv .v0) (gdhKindGenSpkLegH f.kOn) (u, j) st _ (Bp := 20000) (Ba := 110000000)
      ((exprExtra_finPairToNatE_le hw64 hId hRecv .v0 _).trans (by rw [exprExtra_eq_zero_of_noOp (pqEMF w) .v0 rfl _]))
      (kiLX_gdhKindGenSpkLegH_le hw64 hw192 f.kOn _ _ hst.1 hst.2.1)) (by omega)
  | genOPK u j o =>
    refine le_trans (kiTX_liftSigDdhNoFgArm_le hw0 (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (gdhKindGenOpkLeg f.kOn) (u, (j, o)) st _ (Bp := 30000) (Ba := 21000000)
      ((exprExtra_finTripleToNatE_le hw64 hId hRecv hOpk .v0 _).trans (by rw [exprExtra_eq_zero_of_noOp (pqEMF w) .v0 rfl _]))
      (kiLX_gdhKindGenOpkLeg_le hw64 hw192 f.kOn _ _)) (by omega)
  | initiateOPK u i bu =>
    refine le_trans (kiTX_liftSigDdhSessArm_le hw0 (initPayToNatE S.N_send_opk S .v0) (gdhKindInitiateSessLegH S f true) (u, (i, _root_.ReductionDsl.bundleV bu)) st _
      (Bp := 20000) (Ba := 310000000 * f.kOn + 1000000 * f.kFg + 310000000)
      ((exprExtra_initPayToNatE_le hw64 hId hSendOpk .v0 _).trans (by rw [exprExtra_eq_zero_of_noOp (pqEMF w) .v0 rfl _]))
      (kiLX_gdhKindInitiateSessLegH_le S f true hw64 hw192 _ _ hst.1 hst.2.1)) (by rw [hkOn]; omega)
  | initiateNoOPK u i bu =>
    refine le_trans (kiTX_liftSigDdhSessArm_le hw0 (initPayToNatE S.N_send_no_opk S .v0) (gdhKindInitiateSessLegH S f false) (u, (i, _root_.ReductionDsl.bundleV bu)) st _
      (Bp := 20000) (Ba := 310000000 * f.kOn + 1000000 * f.kFg + 310000000)
      ((exprExtra_initPayToNatE_le hw64 hId hSendNoOpk .v0 _).trans (by rw [exprExtra_eq_zero_of_noOp (pqEMF w) .v0 rfl _]))
      (kiLX_gdhKindInitiateSessLegH_le S f false hw64 hw192 _ _ hst.1 hst.2.1)) (by rw [hkOn]; omega)
  | acceptOPK k j o h =>
    refine le_trans (kiTX_liftSigDdhSessArm_le hw0 (accPayToNatE S.N_opk S .v0) (gdhKindAcceptOpkSessLegH S f) (k, (j, (o, _root_.ReductionDsl.hdrV h))) st _
      (Bp := 30000) (Ba := 144000000 * f.kOn + 1000000 * f.kFg + 570000000)
      ((exprExtra_accPayToNatE_le hw64 hId hRecv hOpk .v0 _).trans (by rw [exprExtra_eq_zero_of_noOp (pqEMF w) .v0 rfl _]))
      (kiLX_gdhKindAcceptOpkSessLegH_le S f hw64 hw192 _ _ hst.2.1 (keyIndGame_acceptOPK_kemCt_len_le hn hq))) (by rw [hkOn]; omega)
  | acceptNoOPK k j l h =>
    refine le_trans (kiTX_liftSigDdhSessArm_le hw0 (accPayToNatE S.N_no_opk S .v0) (gdhKindAcceptNoOpkSessLegH S f) (k, (j, (l, _root_.ReductionDsl.hdrV h))) st _
      (Bp := 30000) (Ba := 144000000 * f.kOn + 1000000 * f.kFg + 530000000)
      ((exprExtra_accPayToNatE_le hw64 hId hRecv hNoOpk .v0 _).trans (by rw [exprExtra_eq_zero_of_noOp (pqEMF w) .v0 rfl _]))
      (kiLX_gdhKindAcceptNoOpkSessLegH_le S f hw64 hw192 _ _ hst.2.1 (keyIndGame_acceptNoOPK_kemCt_len_le hn hq))) (by rw [hkOn]; omega)
  | testSession sid =>
    exact le_trans (gdhWrapBase_zero_le hw0 (finSidToNatExpr S .v0)
      (fun bSt sid => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.testB f.kOn bSt sid) (_root_.ReductionDsl.sidV sid) st _
      ((exprExtra_finSidToNatExpr_le hw64 hFit .v0 _).trans (by rw [exprExtra_eq_zero_of_noOp (pqEMF w) .v0 rfl _]))
      (fun ρ' => Nat.eq_zero_of_le_zero (CanonKiStepXCommon.kiPX_testB_le f.kOn hw0 .zero (.succ .zero) ρ'))) (by omega)
  | roQuery sec => nomatch hk
  | revealDhSecrets =>
    dsimp only; rw [kiTX_ret, exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _]; exact Nat.zero_le _
  | revealSessionKey sid =>
    exact le_trans (gdhWrapBase_zero_le hw0 (finSidToNatExpr S .v0)
      (fun bSt sid => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.revealB f.kOn bSt sid) (_root_.ReductionDsl.sidV sid) st _
      ((exprExtra_finSidToNatExpr_le hw64 hFit .v0 _).trans (by rw [exprExtra_eq_zero_of_noOp (pqEMF w) .v0 rfl _]))
      (fun ρ' => Nat.eq_zero_of_le_zero (CanonKiStepXCommon.kiPX_revealB_le f.kOn hw0 .zero (.succ .zero) ρ'))) (by omega)
  | registerKey sk =>
    refine le_trans (kiTX_liftSigDdhNoFgArm_le hw0 .v0
      (gdhWrapDelegNoFgLeg fun pa2 sm bSt sk =>
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapSim2 pa2
          (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.registerGdhB sm bSt sk))
      sk st _ (Bp := 0) (Ba := 40700000) (by rw [exprExtra_eq_zero_of_noOp (pqEMF w) .v0 rfl _])
      (kiLX_gdhWrapDelegNoFgLeg_le hw0 _ _ _ (B := 40700000) fun ρ' _ _ => kiGX_wrapSim2_le hw0
        (Γ₁ := [params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, B 32]) .zero _ ρ'
        (CanonKiStepXCommon.kiGX_registerGdhB_le_tight hw0 hw192
          (Γ₂ := [simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, B 32])
          (Γ₃ := [keyIndStateTy, simTy, params2Ty, paramsTy, gdh1KeyStateTy, gdh1KeyActiveStateTy, B 32])
          (Γ₄ := [gdh1KeyActiveStateTy, B 32]) .zero .zero (.succ .zero) ρ'))) (by omega)
  | revealSpkSk u j =>
    exact le_trans (gdhWrapBase_zero_le hw0 (finPairToNatE S.N_id S.N_recv .v0)
      (fun bSt x => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.revealSpkB f.kOn bSt x) (u, j) st _
      ((exprExtra_finPairToNatE_le hw64 hId hRecv .v0 _).trans (by rw [exprExtra_eq_zero_of_noOp (pqEMF w) .v0 rfl _]))
      (fun ρ' => Nat.eq_zero_of_le_zero (CanonKiStepXCommon.kiPX_revealSpkB_le f.kOn hw0 .zero (.succ .zero) ρ'))) (by omega)

/-- **Per-kind `1` (`roQuery`) dynamic `exactX` bound for `canonKiTGdhR.handle`:**
`≤ 15_000_000 * bits (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) +
   1_000_000 * min b.q_on b.q_total + 30_000_000`. -/
theorem canonKiTGdh_exactX_handle_kind1 (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax)
    (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S)
    (hk : keyIndQueryKind t = 1)
    (hst : GdhStepStateShort st)
    (hq : ((keyIndGame S).encQ t).length ≤ n) :
    exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
      (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w (by omega))
      (canonKiTGdhR S b w (by omega)).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      15000000 * bits (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) +
        1000000 * min b.q_on b.q_total + 30000000 := by
  have hw0 : 0 < w := by omega
  rw [exactX_canonKiTGdh_handle_eq_kiTX S b hw0 st t]
  unfold gdh1KeyKindHandleCH
  dsimp only
  rw [kiTX_dispatchKeyIndQ]
  cases t with
  | roQuery sec =>
    dsimp only
    exact kiTX_gdhKindRoArm_le S _ hw64 hw192 sec st ((pqKeyIndCodec S).qenc (.roQuery sec)) hst
      (keyIndGame_roQuery_len_le_wireMax hn hq)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _ | initiateNoOPK _ _ _
  | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _ | revealDhSecrets | revealSessionKey _
  | registerKey _ | revealSpkSk _ _ => nomatch hk

/-- **Uniform dynamic `exactX` bound for `canonKiTGdhR.handle`:**
`exactX ≤ 4_000_000_000 * (b.q_total + 1)` across ALL queries (`kind = 0` and `kind = 1`). -/
theorem canonKiTGdh_exactX_handle_unif (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax) (hFit : SetupFits32 S)
    (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S)
    (hst : GdhStepStateShort st)
    (hq : ((keyIndGame S).encQ t).length ≤ n) :
    exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
      (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w (by omega))
      (canonKiTGdhR S b w (by omega)).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      4000000000 * (b.q_total + 1) := by
  have hmOn : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
  have hmOff : min b.q_ro b.q_total ≤ b.q_total := Nat.min_le_right _ _
  have hk01 : keyIndQueryKind t = 0 ∨ keyIndQueryKind t = 1 := by
    rcases h : keyIndQueryKind t with ⟨k, hk⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hk01 with hkind | hkind
  · refine (canonKiTGdh_exactX_handle_kind0 S b hw64 hw192 hn hFit st t hkind hst hq).trans ?_
    omega
  · refine (canonKiTGdh_exactX_handle_kind1 S b hw64 hw192 hn st t hkind hst hq).trans ?_
    have hb : bits (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) ≤
        3 * b.q_total + 2 := by
      have hlog : bits (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) ≤
          (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) + 1 :=
        Nat.add_le_add_right (Nat.log_le_self 2 _) 1
      omega
    omega

/-- Exposed nominal split-cost triple `(cFix, cOn, cOff)` for `fgKeyInd1KeyGapDhKindAtomicProgH`
(identical formula to `PqCanonSplitCosts.fgKeyInd1KeyGapDhKindAtomicProgH_splitCert`, marked
`@[expose]` so downstream leaf files can reduce `.cOn` / `.cOff` directly). -/
@[expose] def gdhCanonSplitNums (S : Setup) (b : QueryBudget) : ArmSplitNums :=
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
    cOff := 4420 * bAvl + 1345 * M_on + 8726 }

theorem gdhCanonSplitNums_costAtS_on_le (S : Setup) (b : QueryBudget)
    (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S) (hk : keyIndQueryKind t = 0) :
    costAtS (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ (gdhCanonSplitNums S b).cOn := by
  have h := Computational.Proofs.WordRAM.Form1.GdhHgKindTagCap.gdh1KeyKindHandleCH_costAtS_le S b st t
  rw [hk, Computational.Proofs.WordRAM.Form1.GdhHgKindTagCap.gdhHArmBound_zero] at h
  have hkFg : (keyIndKFuelsOfBudget S b).kFg ≤ min b.q_on b.q_total + min b.q_ro b.q_total :=
    Nat.min_le_right _ _
  dsimp only [fgKeyInd1KeyGapDhKindAtomicProgH]
  refine h.trans ?_
  unfold Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms.gdhOnlineArmBudget
  dsimp only [gdhCanonSplitNums, keyIndKFuelsOfBudget] at hkFg ⊢
  omega

theorem gdhCanonSplitNums_costAtS_off_le (S : Setup) (b : QueryBudget)
    (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S) (hk : keyIndQueryKind t = 1) :
    costAtS (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ (gdhCanonSplitNums S b).cOff := by
  have h := Computational.Proofs.WordRAM.Form1.GdhHgKindTagCap.gdh1KeyKindHandleCH_costAtS_le S b st t
  rw [hk] at h
  dsimp only [fgKeyInd1KeyGapDhKindAtomicProgH]
  refine h.trans
    ((Computational.Proofs.WordRAM.Form1.GdhHgKindTagCap.gdhHArmBound_one_le S b).trans ?_)
  dsimp only [gdhCanonSplitNums, keyIndKFuelsOfBudget]
  omega

/-- **Per-kind `0` (`online`) combined `35 * costAtS + exactX` body bound at `mult = 8120`**
(`K_ki = 58 ≤ 232 = L5 budget (mult 8120), 4×`) for any split-cost triple `s`:
`≤ 8120 * s.cOn + 330_000_000 * min b.q_on b.q_total`
(`12×` slack inside `4_000_000_000 * (mOn + 1)`!). -/
theorem canonKiTGdh_body_le_kind0 (S : Setup) (b : QueryBudget) (s : ArmSplitNums) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax) (hFit : SetupFits32 S)
    (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S)
    (hk : keyIndQueryKind t = 0)
    (hcOn : costAtS (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ s.cOn)
    (hSlOn : 1336 * min b.q_ro b.q_total + 102026 ≤ s.cOn)
    (hst : GdhStepStateShort st)
    (hq : ((keyIndGame S).encQ t).length ≤ n) :
    35 * costAtS (canonKiTGdhR S b w (by omega)).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
      exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
        (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w (by omega))
        (canonKiTGdhR S b w (by omega)).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      8120 * s.cOn + 330000000 * min b.q_on b.q_total := by
  have hT := (gdhKH_toAuth_inRange S b).handle
  have hmul : costAtS (canonKiTGdhR S b w (by omega)).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      58 * costAtS (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    dsimp only [canonKiTGdhR, reSampR]
    rw [costAtS_reSampC]
    exact canonKiTruncC_costAtS_le _ hT _
  have hx := canonKiTGdh_exactX_handle_kind0 S b hw64 hw192 hn hFit st t hk hst hq
  omega

/-- Instantiated `kind = 0` body bound at `gdhCanonSplitNums S b`. -/
theorem canonKiTGdh_body_le_kind0_canon (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax) (hFit : SetupFits32 S)
    (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S)
    (hk : keyIndQueryKind t = 0)
    (hst : GdhStepStateShort st)
    (hq : ((keyIndGame S).encQ t).length ≤ n) :
    35 * costAtS (canonKiTGdhR S b w (by omega)).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
      exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
        (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w (by omega))
        (canonKiTGdhR S b w (by omega)).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      8120 * (gdhCanonSplitNums S b).cOn + 330000000 * min b.q_on b.q_total :=
  canonKiTGdh_body_le_kind0 S b (gdhCanonSplitNums S b) hw64 hw192 hn hFit st t hk
    (gdhCanonSplitNums_costAtS_on_le S b st t hk)
    (by dsimp only [gdhCanonSplitNums]; omega) hst hq

/-- **Per-kind `1` (`roQuery`) combined `35 * costAtS + exactX` body bound at `mult = 8120`**
(`K_ki = 58 ≤ 232 = L5 budget (mult 8120), 4×`):
`≤ 8120 * s.cOff` (fits inside `8120 * cOff` with **zero** additive constant, leaving 100% of
both `800_000_000` and L5's `400_000_000` spare!). -/
theorem canonKiTGdh_body_le_kind1 (S : Setup) (b : QueryBudget) (s : ArmSplitNums) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax)
    (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S)
    (hk : keyIndQueryKind t = 1)
    (hcOff : costAtS (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ s.cOff)
    (hSlOff : 4420 * bits (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) +
      1345 * min b.q_on b.q_total + 8726 ≤ s.cOff)
    (hst : GdhStepStateShort st)
    (hq : ((keyIndGame S).encQ t).length ≤ n) :
    35 * costAtS (canonKiTGdhR S b w (by omega)).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
      exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
        (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w (by omega))
        (canonKiTGdhR S b w (by omega)).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      8120 * s.cOff := by
  have hT := (gdhKH_toAuth_inRange S b).handle
  have hmul : costAtS (canonKiTGdhR S b w (by omega)).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      58 * costAtS (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    dsimp only [canonKiTGdhR, reSampR]
    rw [costAtS_reSampC]
    exact canonKiTruncC_costAtS_le _ hT _
  have hx := canonKiTGdh_exactX_handle_kind1 S b hw64 hw192 hn st t hk hst hq
  omega

/-- Instantiated `kind = 1` body bound at `gdhCanonSplitNums S b`. -/
theorem canonKiTGdh_body_le_kind1_canon (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax)
    (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S)
    (hk : keyIndQueryKind t = 1)
    (hst : GdhStepStateShort st)
    (hq : ((keyIndGame S).encQ t).length ≤ n) :
    35 * costAtS (canonKiTGdhR S b w (by omega)).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
      exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
        (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w (by omega))
        (canonKiTGdhR S b w (by omega)).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      8120 * (gdhCanonSplitNums S b).cOff :=
  canonKiTGdh_body_le_kind1 S b (gdhCanonSplitNums S b) hw64 hw192 hn st t hk
    (gdhCanonSplitNums_costAtS_off_le S b st t hk)
    (by dsimp only [gdhCanonSplitNums]; omega) hst hq

/-! ### `GenOKCF`, `DesSerOKG` (`dsStep`), & `PhaseOKG` closers for `canonKiTGdhR.handle` -/

end TopLevel

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiGdhStepX
