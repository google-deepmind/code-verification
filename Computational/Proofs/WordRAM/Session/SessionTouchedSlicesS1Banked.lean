/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.BankedChainStages  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.PrependConstIds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessionTouchedClose  -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.Phase
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.LeafSpec
import Computational.Proofs.WordRAM.Session.ChainLink
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer  -- proof-setup: allow-public-import shared sibling definitions and theorems
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Codecs  -- proof-setup: allow-public-import shared sibling definitions and theorems

/-!
# SessionTouchedSlicesS1Banked — banked coroutine target specs and Slice s1 dynamic closers

**Not trusted.** Split sub-module of `SessionTouchedSlices` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Banked

open Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer (detBT_straightN detBT_loop_sum
  assocSum_blockExitsTouched desFOKT_assocSum desFOKT_of_constZero_desFOKNT desOKT_of_desFOKT
  putBitK_blockTouched putBitK_detBT wrConstK_detBT wrConstK_blockTouched wrConstSeqK_detBT
  wrNatK_blockTouched wrBlobK_blockTouched navStepsK_isSimpleAll navCodeK_isSimpleAll
  navStepsK_instrsTouchedBelow navCodeK_instrsTouchedBelow KSerIT blockTouched_after_navK
  kserPrefixed_t kserUnit_t kserBool_t kserNat_t kserBase_t kserProd_t kserOpt_t kserSum_t
  kserListGen_t kserListInner_t kserListOuter_t kFlatSer_t)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Codecs (spqrDirKSer_t spqrEpochLinkKSer_t spqrChainKSer_t spqrChainAddEpochDomSer_nserIT sessAllOpDomSer_nserIT sessBasePtPrfQueryCode_okOnHT_closed sessBasePtPrfExtCodeC_extOKCHaltOn_closed spkPureRestQueryCode_okOnHT_closed spkPureRestExtCodeC_extOKCHaltOn_closed flatPtCodecCode_desOKT_of_fits flatPtCodecCode_serNatOKPT smRSerCode_serNatOKPT sessGameCodecCode_desOKT_flat sessGameCodecCode_serNatOKPT_step sessGameCodecCode_serNatOKPT_flat smQDesCode_desOKT_sharp sessGameCodecCode_desOKT_step_sharp smRSerCode_serNatOKPT_zero sessGameCodecCode_serNatOKPT_step_zero spkPureRest_cod_le_cap spkPureRestExtCodeC_extOKCHaltOn_uncond desSerOK_nativeRC_init desSerOKG_nativeRC_handle desSerOKG_nativeRC_finish spkSess_lay_ok_s1 spkSess_tD_ge3_s1 spkSess_q_tD_le_s1 spkSess_bool_tD_le_s1 queriesIn_true_s1)

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (CkaGA PrngGA PtPrfGA SaltPrfGA SessGA SessPrimBundle WireGA
  ckaAnsBudget prngAnsBudget ptPrfAnsBudget saltPrfAnsBudget sessPrimAnsBudget sessionIOBound
  sessionTimeH sessionWireMin wireAnsBudget)
open CryptoVerification.E2E.RAM (PtPrfG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open SessionPrim (SessOp SessPrimQuery sessPrimSpec)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMBinOp RAMCfg RAMCond
  RAMData RAMInstr RAMMacros RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt ansBudgetSum bitsToNat natToBits packBits ramRunPhase unpackWords wordBits wordsFor
  writeWords)
open _root_.MainSecurity.RAMBound (nativeWire)
open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSpqrKemOp B BV256 BV512 Comp
  CostedReduction Env Expr GameCodec GhostStT Iface Ops PK PlainT PtT Sig SigCodec
  TwoStageCostedReduction Ty U32 U64 atomicFsOps atomicPureOps atomicSessionOps atomicSig
  coinOnlyIface e2eSessionCodec extractPtPrfBaseIface extractPtPrfCodec partyToBool recvResultT smRT
  spqrChainT spqrDirT spqrEpochLinkT spqrParamsT spqrPrevEntryT)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_sum_inr encode_unit_length lawfulBitCodec_bitVec lawfulBitCodec_bool lawfulBitCodec_unit)
open Computational.Proofs.ReductionDsl.OpQuery (PostLe TEmbed WireBij liftC_cost_le liftRed
  postC_get)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessIface sessTblL)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data queryCfg queryIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec blockAt_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all)
open Computational.Proofs.WordRAM.Compile.Codec (DesFOK DesFPost DesFPre SerFOK desPrologue
  desPrologue_exec)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv1N Inv2N InvPN)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG RedGenOK1 compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen blockAt_cast compileExpr
  exprExtra exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred BlobAt FrameDiscipline Repr Slots
  ValFitsW cellPtr gsupp numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree det_ite_false det_ite_true det_of
  det_seq det_straight det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (NavIn navFrom navFrom_append
  navIn_append nav_stable rC rD rI rN rONE rR rSB rT rWR rX rZ set_mem set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_iteC qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq det_param iteC iteC_parts sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK DesPre Hmax InOK InvN LayoutOK desStore_facts
  fits_mono pairLoadCode pairLoadCode_exec regC regLen regOut regSt regT regX serPreCode
  serPreCode_exec stStoreCode)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable Repr_update Safe SafeAll exec
  execs execs_append execs_cons execs_nil execs_pc loadSlot safeAll_append storeSlot straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (TailPre envHead envHead_cons framePre_head
  qEnc qSeg1 qSeg1_exec qSeg1_length qSeg1_safe queryCfg_regs_ne queryCfg_regs_outLen regD regQ
  unpackWords_writeWords_take wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN DesFPreN codeQueryN qSeg3N)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSamplersR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.Bits (and_two_pow_div bitsAt_zero_iff)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_mono)
open Computational.Proofs.WordRAM.Native.BitsWr (and_one_bit fits_of_le_w fits_one lenR_ne
  loopC_parts natToBits_eq_nil natToBits_ne packBits_length_mono take_snoc_getD wordsFor_lt)
open Computational.Proofs.WordRAM.Native.BitsWrAux (bit_fits new_word new_word0 tail_word_lt
  wordsFor_succ writeWords_packBits_snoc writeWords_self writeWords_writeWords_le)
open Computational.Proofs.WordRAM.Native.Code (BitsAt loopC loopC_length rdFix rdFix_length rdNat
  rdNat_length)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Native.Des (ndes)
open Computational.Proofs.WordRAM.Native.DesComb (ndesSum ndesSumAlloc ndesSumTime)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono ndes_cost)
open Computational.Proofs.WordRAM.Native.DesSlope (keep_regSt)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc layEncList)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI NSerPre SerKeepN nwSerCode nwSerCode_length
  serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm spqrCod_adm symCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc vector_bv8_length)
open Computational.Proofs.WordRAM.Native.SessLayPt (aFramePt layNoNatTag_sLayPt ptBitsOf
  ptBitsOf_spec sLayPt sLayPtDesCode sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc
  sLayPt_layEnc_eq_sLay sLayPt_layOK sLayPt_layW)
open Computational.Proofs.WordRAM.Native.SessQuerySer (extractPtPrfChalSer extractPtPrfChalSer_bits
  flatSer flatSer_bits flatSer_time_le flatTimeConst layNoNatTag lawful_wireBij_domCodec
  prefixedFlatSer_time_le regQ_ge13 sEnc_eq_aEnc sessDomIn sessDomSer sessDomTy sessOpFlat
  sessOpTagBits spqrOpFlat tyFlat tyFlat_noTbl valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched BlockTouched ExtOKOnT
  GenOKT InstrTouchedBelow InstrsTouchedBelow TouchedBelow blockExitsTouched_of_det
  blockExitsTouched_seq_of_left blockTouched_seq instrsTouchedBelow_append isSimple isSimpleAll
  simple_blockExitsTouched simple_blockTouched)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (SampCodeOKHT concreteCompMapCfmCode_okHT)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (asmExtOKCHaltOn)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesFOKT DesOKT DetBT SerFOKT
  detBT_ite_false detBT_ite_true detBT_loop detBT_loopK detBT_point detBT_seq detBT_straight
  detBT_vac)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT NDesIT NSerIT NTagIT
  ndes_desFOKNT ndes_t nserPrefixed_t nserSum_t ntag_t nwSer_serFOKT nw_desFOKNT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (SerNatOKPT SerNatOKPT.toSerNatOKP
  ramPhaseHaltsAt_to_ramPhaseHaltsStepAt serNatOKPT_of_flatSer serNatOKPT_of_nwSerCode)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (extractPtPrfChalSer_t
  sLayPt_desFOKNT_of_fits sessDomSer_t sessFlatSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (BlockExitsHaltTouchedWhere
  BlockHaltTouchedWhere CompOKGHT ExtOKCHaltOn GenOKCHT PrimOKCHT QueryCodeOKOnHT)
open Computational.Proofs.WordRAM.Compile.ReSamp (compOps_reSampC cost_reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (postC_sessTbl_le_one)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC_cost liftSessBaseRed
  liftSessCoinBaseRed reSampEC sessBaseIface sessBaseReSampFn sessBaseReSampWireBij sessBaseWireBij
  sessCoinBaseIface sessCoinBaseReSampFn sessCoinBaseReSampWireBij sessCoinBaseWireBij
  sessRestReSampFn sessRestReSampWireBij withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (KKeep KSerI KSerPre KWrInv KWrPost
  KWrPost kWrPre_after_post kWrPre_goto kWrPre_mono KWrPre blobBodyK blobLenK det_loop_sum kFlatSer
  kKeep0_rI kKeep0_rWR kKeep1_rONE kKeep1_rZ kKeep_anti kKeep_rC kKeep_rR kListBits
  kListBits_eq_flatMap kListLoopT kSerPre_after_post kWrInv_init kWrPost_lift kWrPost_nil
  kWrPost_of_inv kWrPost_trans kserBase kserBool kserListGen kserListInner kserListOuter kserNat
  kserOpt kserPrefixed kserProd kserSum kserUnit listBodyK listBodyK_length listCodeK
  listCodeK_length loopGSum loopTSum natBodyK natBodyK_length navCodeK navCodeK_facts navCodeK_safe
  navStepK preK putBitK putBitK_length rdBitK sessAllOpDomSer spqrChainAddEpochDomSer
  spqrChainAddEpochDomSer_bits spqrChainKSer spqrDirKSer spqrEpochLinkKSer tailK wrBlobK
  wrBlobK_length wrBlobK_ok wrConstK wrConstK_inv wrConstK_length wrConstK_ok wrConstSeqK
  wrConstSeqK_length wrConstSeqK_ok wrNatK wrNatK_length wrNatK_ok zeroArmK)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (pureOkOpB sessOkOpB sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (Inv1SessT Inv2SessT InvPSessT InvSessT codeQueryN_haltTouched_cap compileComp_fsEMF97_okHT compileComp_sessPureExtCode_ok35HT compileComp_sessSpqrExtCode_ok35HT compileExpr_fsEMF0_okT compileExpr_fsEMF97_okT fsAdvSampCode_ok35HT fsCoinSampCode_ok35HT nativeQueryPrimOKNPt_cap_HT nativeRC2_cd_touched_lt nativeRC2_fin_touched_lt nativeRC2_init_touched_lt nativeRC2_post_touched_lt nativeRC2_pre_touched_lt nativeRC2_res_touched_lt nativeRC_finish_touched_lt nativeRC_handle_touched_lt nativeRC_init_touched_lt sLayPt_phaseDesOKT_of_fits sessAtomicSampCodeR_ok35HT sessBasePtPrfQueryCode_okOnHT sessSpqrExtCode_genOKT_35 sessionBankSize sessionTouched_witness_regimeA_w64 shortAnsNonemptyAt_ptPrf shortAnsNonemptyAt_sessGA shortAnsNonemptyAt_sessPrim spqrStateSplitInline97)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams
  SessRestRedParams extractPtPrfBaseWireBij ptPrf_primAdd_domain)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP SerNatPost SerNatPre
  blockAt_finN_des blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des
  blockAt_stepN_ser desSerOKG_finishN desSerOKG_handleN desSerOK_initN finishPCN handlePCN initPCN
  nativeRC preReSampAtomicSampCode reSampEC_sessBase_eq reSampEC_sessCoinBase_eq
  reSampEC_sessRest_eq regLen_ge13 sLayPtPhaseDesCode sLayPtPhaseDesLen sLayPt_desFOKN_keepSt
  sessLiftOpPred sessPureExtCode sessionRAMTimeMax_fits_headroom)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode flatPtCodecCode_desOK_of_fits
  flatPtCodecCode_serNatOKP nativeWire_decodeOut sessRest_ptPrf_adm sessRest_ptPrf_pair_split
  spkLeakRedUParams spkLeakUCap spkLeakUReSampProg spkPhaseSlack spkPrimCap spkPureRestQueryCode)
open Computational.Proofs.WordRAM.Session.SpkExtCode (serHaltNat_spec)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (reSamp_liftSessCoinBaseRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (SpqrStateSplitInline
  mkSpkSessBaseParamsSpqr mkSpkSessCoinParamsSpqr reSamp_liftSessBaseRedPt_redOps_spqrSplit
  sessBasePtPrf_spqr_compReq_le sessBasePtPrf_spqr_redGenOK1 sessCoinBase_spqr_compReq_le
  sessCoinBase_spqr_redGenOK1)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (assoc5Code assoc5Code_length assoc5Val
  assoc5Val_smQLOfQ assocSumCode assocSumCode_length assocSumInlArm assocSumInlInrArm
  assocSumInrArm assocSumVal desFOK_assocSum inOK_of_len_le optBytes_noTbl optGhost_noTbl
  optRecv_noTbl serSumStepCode serSumStepCode_length sessGameCodecCode smQ0 smQ1 smQ23 smQDesCode
  smQDesCode_desOK smQDesCode_length smQDesLen smQL smQLOfQ smQL_layEnc smQL_noTbl smRArm0Code
  smRArm0Code_length smRArm0Len smRArm1Code smRArm1Code_length smRArm1Len smRArm2Code
  smRArm2Code_length smRArm2Len smRBits smRBodyCode smRBodyCode_length smRBodyLen smRMaxFlatConst
  smRSerCode smRSerCode_length smRSerCode_serNatOKP smRSerLen sumL5)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (SpkFlatInputTy compReq_reSampC
  nativeRC_reSampR_eq sessBasePtPrfAnsPred sessBasePtPrfCap sessBasePtPrfQueryCode
  sessBasePtPrf_himpl_all sessBasePtPrf_pair_split sessCoinBaseAnsPred sessCoinBaseCap
  sessCoinBaseQueryCode sessCoinBase_himpl_all sessCoinBase_pair_split spkSessDelta spkSessDst
  spkSessFB spkSessHB spkSessRespCap spkSessTD spkSessTS spkSessXF spkSessXI spkSessXS)

/-! ## §2. Banked Coroutine Target Specs (`Step1HaltStep`, `Coin1HaltStep`),
`prependConstIds` Lifters, & Dynamic Slice `s1` Closers (`#25`–`#29`) -/

section BankedSpecAndSliceS1Headline

open CryptoVerification.E2E.Abstract (sessionGameAnsBound)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.E2E.RAM (advWire coinWire gameOf)
open CryptoVerification.E2E (spkSwapHybridCount v1SessionRedsHaltedClamped)
open _root_.MainSecurity (OracleRAMTransducer RAMPhaseCanonQueriesWhere TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec ramRunHaltsAt ramRunWithin ramStepWithin stepFuel
  supportAnsAt)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_cons_right blockAt_whole
  frameDiscipline_mono)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (phaseOKG_of_genOKC)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW FrameRepr)
open Computational.Proofs.WordRAM.Compile.Phase (Repr_valFitsW det_post finLoadCode finLoadCode_exec
  finLoadCode_safe loadCfg pairLoadCode_safe ramLoad_eq writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut haltSnap)
open Computational.Proofs.WordRAM.Compile.Touched.Phase (supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (ramPhaseHaltsAt_of_phaseOKG_q_wireIso
  ramPhaseHaltsAt_of_phaseOKG_wireIso ramPhaseHaltsAt_of_phaseOK_wireIso)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound stageQBufOK)
open Computational.Proofs.WordRAM.Link.BankedChainStep (PassAInMode)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift defaultIdKey dynExtOps dynIdKeyE
  dynInTy elimDynComp elimDynExpr liftStaticC liftStaticE noLIdsC noLIdsE pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynEpoch0Red dynEpoch0Red_totalCost_le
  dynHop2PrfRedKTier1 dynHop2PrfRedKTier1_totalCost_le dynHop2PrgRedKTier1
  dynHop2PrgRedKTier1_totalCost_le dynPatchInitOnlyRed dynSpkLeakRedTier1
  dynSpkLeakRedTier1_totalCost_le dynUniformStartRed dynUniformStartRed_totalCost_le
  elimDynInitOnlyRed mkInitOnlyDynRed noLIdsC_patchIdsInComp patchIdPairBound patchIdPairExpr
  patchIdPairFst patchIdsInComp patchIdsInExpr)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynEpoch0Red_redOps_spqrSplit
  dynHop2PrfRedKTier1_redOps_spqrSplit dynHop2PrgRedKTier1_redOps_spqrSplit dynSessionRAMReds
  dynSpkLeakRedTier1_redOps_spqrSplit dynUniformStartRed_redOps_spqrSplit spqrStateSplitInlineInst
  wrapSessionRAMReds wrapSpkRAMReds)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (compileRedB_reSampR)
open Computational.Proofs.WordRAM.Session.PrependConstIds (dynIdsBitLen encode_idKey_length
  encode_idKeyPair_length encode_pair_length prependBitsPrelude prependBitsPrelude_exec_empty
  prependConstIds prependConstIds2 prependMaxTouched prependMaxXWords ramRunWithin_unionTouched
  sessionInLen_bv256 sessionInLen_bv256_pair sessionInLen_bv256_triple sessionInLen_unit shiftPC)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (ramPhaseHaltsStepAt_mono_post_sess)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (sessOpAnsCap sessPrimDefault_ans_bits_le_opCap)
open Computational.Proofs.WordRAM.Session.SpkCompile (compilePureRestAdv compileSessBaseAdv
  compileSessCoinBase)
open Computational.Proofs.WordRAM.Session.SpkExtCode (serHaltNat_spec)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (
  v1SessionRedsHaltedClamped_epoch0Red_size_and_costs
  v1SessionRedsHaltedClamped_uniformStartRed_size_and_costs
  v1SpkHaltedTier1_hop2PrfRedK_size_and_costs v1SpkHaltedTier1_hop2PrgRedK_size_and_costs
  v1SpkHaltedTier1_spkLeakRed_size_and_costs)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (SessBaseRuntimeBounds
  SessCoinRuntimeBounds)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (smR_decR)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkOpCap)
open Computational.Proofs.WordRAM.Session.WireBijIso.WireIso (ofBij)

/-! ### 2.1 Exact Banked Linker Target Bundles (`Step1HaltStep`, `Coin1HaltStep`) -/

/-- Exact `.1` (`RAMPhaseHaltsStepAt ... (bankSz w)`) bundle matching
`BankedChainStages.Step1Spec.{hInit, hStep, hFin}` character-for-character when instantiated at
`qInit := Q_init.qTotal`, `qStep := Q_step.qTotal`, `qFin := Q_fin.qTotal`. -/
structure Step1HaltStep {ιP ιG ιW ιT : Type}
    (Prim : OracleSpec ιP) (G_in : OracleSpec ιG) (G_out : OracleSpec ιW) (T : OracleSpec ιT)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {outIn In aIn : Type} [BitCodec aIn]
    (w : ℕ) (bPrim : Prim.Domain → ℕ)
    (ansG_in : G_in.Domain → ℕ) (n_in : ℕ)
    (ansG_out : G_out.Domain → ℕ)
    (R : OracleRAMTransducer)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool)
    (toIn : outIn → In)
    (paMode : PassAInMode)
    (qFuel qInit qStep qFin : ℕ)
    (Inv : ℕ → RAMSnapshot R.r → Prop) : Prop where
  hInit : ∀ x_out : outIn,
    RAMPhaseHaltsStepAt (Prim + G_out) w R.initP R.tInit qInit (bankSz w)
      (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
      (fun aBits snap₀ =>
        (match paMode with
          | .unitAIn => BitCodec.encode (ws.cAIn.decodeOut aBits) = []
          | .slotAIn aLen => aBits.length = aLen ∧ aBits = BitCodec.encode (ws.cAIn.decodeOut aBits)) ∧
        Inv qFuel snap₀)
      (RAMSnapshot.empty R.r) (ws.cIn.encode (toIn x_out))
  hStep : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r),
    Inv (fuel + 1) snap →
    ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in →
      let T_g := stepFuel w R.tStep R.tStepK ws.game gq
      RAMPhaseHaltsStepAt (Prim + G_out) w R.handleP T_g qStep (bankSz w)
        (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun outBits snap' =>
          outBits.length ≤ ansG_in gq ∧
          BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', G_in.Range q') =
            BitCodec.encode gq ++ outBits ∧
          Inv fuel snap')
        snap (ws.game.encQ gq)
  hFin : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r),
    Inv fuel snap →
    ∀ b : Bool,
      RAMPhaseHaltsStepAt (Prim + G_out) w R.finishP R.tFin qFin (bankSz w)
        (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ _ => True) snap (ws.cAOut.encode b)

/-! ### 2.2 Query-Budget Monotonicity & Black-Box `prependConstIds` Lifters -/

theorem smRBits_pair_encode {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (q : (SessG ℓ).Domain) (v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote) :
    BitCodec.encode (⟨q, (gameOf (SessG ℓ)).decR q (smRBits q v)⟩ : Σ q', (SessG ℓ).Range q') =
      BitCodec.encode q ++ smRBits q v := by
  rw [smR_decR (ℓ := ℓ) (Pt := Pt) q v]
  rcases q with ((((q0 | q1) | q2) | q3) | q4)
  · rfl
  · rfl
  · change BitCodec.encode (.inl (.inl (.inr q2)) : (SessG ℓ).Domain) ++
        BitCodec.encode (v.2.1.map ReductionDsl.recvResultDec) =
      BitCodec.encode (.inl (.inl (.inr q2)) : (SessG ℓ).Domain) ++
        ((Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).bitCodec (optRecv_noTbl ℓ Pt)).encode v.2.1
    congr 1
    rcases v.2.1 with _ | (⟨⟩ | ⟨_, _, m?⟩)
    · rfl
    · rfl
    · cases m? <;> rfl
  · change BitCodec.encode (.inl (.inr q3) : (SessG ℓ).Domain) ++
        BitCodec.encode (v.2.1.map ReductionDsl.recvResultDec) =
      BitCodec.encode (.inl (.inr q3) : (SessG ℓ).Domain) ++
        ((Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).bitCodec (optRecv_noTbl ℓ Pt)).encode v.2.1
    congr 1
    rcases v.2.1 with _ | (⟨⟩ | ⟨_, _, m?⟩)
    · rfl
    · rfl
    · cases m? <;> rfl
  · change BitCodec.encode (.inr q4 : (SessG ℓ).Domain) ++ BitCodec.encode (v.2.2.map id) =
      BitCodec.encode (.inr q4 : (SessG ℓ).Domain) ++ smRBits (.inr q4) v
    congr 1
    dsimp only [smRBits]
    cases v.2.2 <;> rfl

theorem spkSessRespCap_le_sessionGameAnsBound {ℓ qep n : ℕ} (hℓ : ℓ < 10 ^ 6) :
    spkSessRespCap ℓ ≤ sessionGameAnsBound ℓ qep n := by
  unfold spkSessRespCap sessionGameAnsBound CryptoVerification.E2E.Abstract.sessionAnsSlack
  omega

/-! ### 2.4 Syntactic `size` & `cost` Preservation for `dynPatchInitOnlyRed` -/

private theorem bits_pos_s1 (n : ℕ) : 1 ≤ ReductionDsl.bits n := by
  unfold ReductionDsl.bits; omega

private theorem expr_size_pos {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : 1 ≤ e.size := by
  induction e with
  | nat n => dsimp only [Expr.size]; exact bits_pos_s1 n
  | _ => simp only [Expr.size]; omega

private theorem liftStaticE_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      (liftStaticE e).size = e.size := by
  intro Γ t e; induction e <;> simp [liftStaticE, Expr.size, *]

private theorem liftStaticC_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      (liftStaticC c).size = c.size := by
  intro Γ t c; induction c <;> simp [liftStaticC, Comp.size, liftStaticE_size, *]

private theorem patchIdPairBound_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {v₁ v₂ r : Ty (atomicSig ℓ Pt)}
    (k₁ : Expr O Γ v₁) (k₂ : Expr O Γ v₂) (restE : Expr O Γ r) :
    ∀ a', patchIdPairBound k₁ k₂ restE = some a' →
      a'.size ≤ 18 * (.pair (.pair k₁ k₂) restE : Expr O Γ _).size := by
  cases v₁ with
  | base b₁ =>
    cases b₁ with
    | idKey =>
      cases v₂ with
      | base b₂ =>
        cases b₂ with
        | idKey =>
          intro a' ha'
          cases ha'
          have hs1 := expr_size_pos k₁
          have hs2 := expr_size_pos k₂
          simp only [dynIdKeyE, Expr.size, liftStaticE_size, dynExtOps]
          omega
        | _ => intro _ h; cases h
      | _ => intro _ h; cases h
    | _ => intro _ h; cases h
  | _ => intro _ h; cases h

private theorem patchIdPairExpr_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)} (a : Expr O Γ u) :
    ∀ a', patchIdPairExpr a = some a' → a'.size ≤ 18 * a.size := by
  cases a with
  | pair p restE =>
    cases p with
    | pair k₁ k₂ => exact patchIdPairBound_size k₁ k₂ restE
    | _ => intro _ h; cases h
  | _ => intro _ h; cases h

private theorem patchIdsInExpr_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      (patchIdsInExpr e).size ≤ 18 * e.size := by
  intro Γ t e
  induction e with
  | pair a b iha ihb =>
      simp only [patchIdsInExpr, Expr.size]; omega
  | fst a iha =>
      simp only [patchIdsInExpr, Expr.size]; omega
  | letE a b iha ihb =>
      dsimp only [patchIdsInExpr]
      cases hp : patchIdPairExpr a with
      | some a' =>
          have hs := patchIdPairExpr_size a a' hp
          simp only [Expr.size, liftStaticE_size]; omega
      | none =>
          simp only [Expr.size]; omega
  | _ =>
      simp only [patchIdsInExpr, liftStaticE_size]; omega

private theorem patchIdsInComp_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      (patchIdsInComp c).size ≤ 18 * c.size := by
  intro Γ t c
  induction c with
  | ret e =>
      have hs := patchIdsInExpr_size e
      simp only [patchIdsInComp, Comp.size]; omega
  | bind c k ihc ihk =>
      simp only [patchIdsInComp, Comp.size]; omega
  | _ =>
      simp only [patchIdsInComp, liftStaticC_size]; omega

private theorem elimDynExpr_size_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) (h : noLIdsE e = true) :
    (elimDynExpr L e).size ≤ e.size := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp [elimDynExpr, Expr.size]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
      simp only [noLIdsE] at h; have := ih h; simp only [elimDynExpr, Expr.size]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb | tget a b iha ihb
  | letE a b iha ihb =>
      simp only [noLIdsE, Bool.and_eq_true] at h
      have := iha h.1; have := ihb h.2
      simp only [elimDynExpr, Expr.size]; omega
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
      simp only [noLIdsE, Bool.and_eq_true] at h
      have := iha h.1.1; have := ihb h.1.2; have := ihc h.2
      simp only [elimDynExpr, Expr.size]; omega
  | op o a ih =>
      rcases o with o | (_ | _)
      · simp only [noLIdsE] at h; have := ih h; simp only [elimDynExpr, Expr.size]; omega
      · simp only [noLIdsE] at h
        have := ih h
        cases ‹Bool› <;>
          simp only [elimDynExpr, ↓reduceIte, Bool.false_eq_true, Expr.size, dynExtOps] <;>
          omega
      · simp only [noLIdsE] at h; exact nomatch h

private theorem elimDynComp_size_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (L : PureOpLift ℓ Pt O) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (h : noLIdsC c = true) :
    (elimDynComp L c).size ≤ c.size := by
  induction c with
  | ret e =>
      have := elimDynExpr_size_le_of_noLIds L e h
      simp only [elimDynComp, Comp.size]; omega
  | sample _ e | query _ e =>
      have := elimDynExpr_size_le_of_noLIds L e h
      simp only [elimDynComp, Comp.size]; omega
  | bind c k ihc ihk =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := ihc h.1; have := ihk h.2
      simp only [elimDynComp, Comp.size]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := elimDynExpr_size_le_of_noLIds L b h.1.1
      have := ihc h.1.2; have := ihd h.2
      simp only [elimDynComp, Comp.size]; omega
  | iter n e body ih | findM n e body ih | anyM n e body ih | mapM n e body ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := elimDynExpr_size_le_of_noLIds L e h.1
      have := ih h.2
      simp only [elimDynComp, Comp.size]; omega
  | consumeFirstM n l p mk ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := elimDynExpr_size_le_of_noLIds L l h.1.1
      have := ih h.1.2
      have := elimDynExpr_size_le_of_noLIds L mk h.2
      simp only [elimDynComp, Comp.size]; omega
  | foldM n l z f ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := elimDynExpr_size_le_of_noLIds L l h.1.1
      have := elimDynExpr_size_le_of_noLIds L z h.1.2
      have := ih h.2
      simp only [elimDynComp, Comp.size]; omega

private theorem comp_renameM_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u)
      {t : Ty S} (c : Comp O I Γ t), (c.renameM ξ).size = c.size := by
  intro Γ Δ ξ t c; induction c generalizing Δ <;> simp [Comp.renameM, Comp.size, *]

theorem dynPatchInitOnlyRed_size_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out) :
    (dynPatchInitOnlyRed L R₀).size ≤ R₀.size + 18 * R₀.init.size + 16 ∧
    (dynPatchInitOnlyRed L R₀).handle.cost = R₀.handle.cost ∧
    (dynPatchInitOnlyRed L R₀).finish.cost = R₀.finish.cost := by
  have hNo := noLIdsC_patchIdsInComp R₀.init
  have hPsz := patchIdsInComp_size R₀.init
  have hEsz := elimDynComp_size_le_of_noLIds L (patchIdsInComp R₀.init) hNo
  refine ⟨?_, rfl, rfl⟩
  simp only [dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, CostedReduction.size,
    Comp.size, Expr.size, Expr.v0, Expr.v1, comp_renameM_size]
  omega

@[expose] def sessBankedPrimCap (ℓ : ℕ) : SessOp → ℕ
  | .spqr .spqrBraidSend => 2 ^ 20
  | o => sessOpAnsCap ℓ o

theorem sessBankedPrimCap_le_opCap (ℓ : ℕ) (o : SessOp) :
    sessBankedPrimCap ℓ o ≤ sessOpAnsCap ℓ o := by
  rcases o with o | o | o | _ | _ | o | _
  · cases o <;> dsimp only [sessBankedPrimCap, sessOpAnsCap] <;> omega
  · cases o <;> dsimp only [sessBankedPrimCap, sessOpAnsCap] <;> omega
  · cases o <;> dsimp only [sessBankedPrimCap, sessOpAnsCap] <;> omega
  all_goals dsimp only [sessBankedPrimCap, sessOpAnsCap]; omega

theorem ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso
    {S₀ : Sig} {O : Ops S₀} {ι ιW : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {W : OracleSpec ιW}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W)
    {w : ℕ} (hw : 0 < w) (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel Q B bankSize : ℕ) (ansW : W.Domain → ℕ)
    (hNE : ShortAnsNonemptyAt W ansW) (hBank : B ≤ bankSize)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG
      w RAMMacros.none enc Ans p fuel snap bs cm ρ m Rel)
    (hQfit : Computational.Proofs.WordRAM.Compile.CompileSim.compQFit Ans Q_dom cm ρ)
    (hPA : ∀ g x y, Q_dom g x →
      ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hQ : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hTouch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ))
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B)
    (hPost : ∀ out (s : RAMSnapshot numRegs) v,
      v ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (wireEval cm ρ) →
      v ∈ gsupp I Ans (wireEval cm ρ) →
      Rel (out, s) (m v) → post out s) :
    RAMPhaseHaltsStepAt W w p fuel Q bankSize ansW
      (fun s => ∀ a ∈ s, a < bankSize)
      (fun out snap' => post out snap' ∧ ∀ a ∈ snap'.touched, a < B) snap bs := by
  have hHalts : RAMPhaseHaltsAt W w RAMMacros.none p fuel Q bankSize ansW post snap bs :=
    ramPhaseHaltsAt_of_phaseOKG_q_wireIso e w RAMMacros.none enc Ans Q_dom p fuel Q bankSize
      ansW snap bs cm ρ m Rel post hOK hQfit hPA hQ
      (fun o ho out c hsome => by
        subst hsome
        exact fun a ha => lt_of_lt_of_le (hTouch ho a ha) hBank)
      (fun out s v _ hvW hvg hrel => hPost out s v hvW hvg hrel)
  refine Computational.Proofs.WordRAM.Compile.Touched.NativePhase.ramPhaseHaltsAt_to_ramPhaseHaltsStepAt
    W hw hNE hBank hHalts (fun {out c_end} ho => ?_)
  rw [Computational.Proofs.WordRAM.Session.WireTransport.ramRunPhase_transport e] at ho
  exact hTouch (Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe.supportWhere_wireIso_subset e
    (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (ShortAnsAt W ansW)
    (fun q a ha =>
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe.shortAnsAt_wireIso_iff
        e ansW q a).mp ha)
    _ ho)

end BankedSpecAndSliceS1Headline

end Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Banked
