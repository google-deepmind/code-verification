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

/-!
# SessionTouchedSlicesS1Codecs — Slice s1 Spqr query codes, game codecs, and static closers

**Not trusted.** Split sub-module of `SessionTouchedSlices` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Codecs

open Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer (RAMPhaseRawHaltsAt
  nativeRC_phases_haltStep_of_raw_halts detBT_straightN detBT_loop_sum
  assocSum_blockExitsTouched desFOKT_assocSum desFOKT_of_constZero_desFOKNT desOKT_of_desFOKT
  putBitK_blockTouched putBitK_detBT wrConstK_detBT wrConstK_blockTouched wrConstSeqK_detBT
  wrNatK_blockTouched wrBlobK_blockTouched navStepsK_isSimpleAll navCodeK_isSimpleAll
  navStepsK_instrsTouchedBelow navCodeK_instrsTouchedBelow KSerIT blockTouched_after_navK
  kserPrefixed_t kserUnit_t kserBool_t kserNat_t kserBase_t kserProd_t kserOpt_t kserSum_t
  kserListGen_t kserListInner_t kserListOuter_t kFlatSer_t)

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

section SliceS1SpqrAndCodecs

theorem spqrDirKSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (π : List Bool) :
    KSerIT (spqrDirKSer (ℓ := ℓ) (Pt := Pt) w h13 π) :=
  kserProd_t h13 (KSerIT.liftLvl _ (kFlatSer_t h13 U32 rfl _))
    (kserProd_t h13 (KSerIT.liftLvl _ (kFlatSer_t h13 (B 32) rfl _))
      (kserProd_t h13 (kserListInner_t h13 (kFlatSer_t h13 spqrPrevEntryT rfl [false]) _)
        (KSerIT.liftLvl _ (kFlatSer_t h13 (B 35) rfl _))))

theorem spqrEpochLinkKSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (π : List Bool) :
    KSerIT (spqrEpochLinkKSer (ℓ := ℓ) (Pt := Pt) w h13 π) :=
  kserProd_t h13 (kserOpt_t h13 (spqrDirKSer_t w h13 _)) (kserOpt_t h13 (spqrDirKSer_t w h13 _))

theorem spqrChainKSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (π : List Bool) :
    KSerIT (spqrChainKSer (ℓ := ℓ) (Pt := Pt) w h13 π) :=
  kserProd_t h13 (KSerIT.liftLvl _ (kFlatSer_t h13 U32 rfl _))
    (kserProd_t h13 (KSerIT.liftLvl _ (kFlatSer_t h13 U64 rfl _))
      (kserProd_t h13 (kserListOuter_t h13 (spqrEpochLinkKSer_t w h13 [false]) _)
        (KSerIT.liftLvl _ (kFlatSer_t h13 (.prod (B 32) (.prod U64 (.opt spqrParamsT))) rfl _))))

/-- **Unconditional `NSerIT` for `spqrChainAddEpochDomSer`** (closing `hAddEpoch` with zero open
hypotheses!). -/
theorem spqrChainAddEpochDomSer_nserIT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerIT (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre) :=
  KSerIT.toNSerI_t le_rfl h13
    (kserPrefixed_t h13 (pre ++ sessOpTagBits (.spqr .spqrChainAddEpoch))
      (kserProd_t (π := []) h13 (spqrChainKSer_t (ℓ := ℓ) (Pt := Pt) w h13 [false])
        (KSerIT.liftLvl _ (kFlatSer_t h13 (.prod U64 BV256) rfl [true]))))

/-- **Unconditional `NSerIT` for `sessAllOpDomSer` across all 32 `SessOp`s** (31 flat +
`.spqrChainAddEpoch`). -/
theorem sessAllOpDomSer_nserIT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : SessOp) :
    NSerIT (sessAllOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o) := by
  unfold sessAllOpDomSer
  split_ifs with ho
  · exact sessDomSer_t w h13 pre o ho
  · rcases o with o | o | o | _ | _ | o | _
    · cases o <;> cases ho rfl
    · cases o <;> cases ho rfl
    · cases o <;> first | cases ho rfl | exact spqrChainAddEpochDomSer_nserIT w h13 pre
    · cases ho rfl
    · cases ho rfl
    · cases o <;> cases ho rfl
    · cases ho rfl

/-! ### 1.1 Closed `QueryCodeOKOnHT` & `ExtOKCHaltOn` for Slice `s1` (`Spk` & `OuterCoin`) -/

/-- **Closed 0-hypothesis full-tag `QueryCodeOKOnHT` for `sessBasePtPrfQueryCode` across
`(fun _ => True)`!** -/
theorem sessBasePtPrfQueryCode_okOnHT_closed (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros)
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
      (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0))).Domain, (wireSpec _).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y →
      sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam g x y) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f)
      P w M (aEnc ℓ Pt) (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam) Bmul (fun _ => True)
      (Computational.Proofs.WordRAM.Session.Fig8ExtCode.reSampQC f
        (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)) :=
  sessBasePtPrfQueryCode_okOnHT ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap M
    (spqrChainAddEpochDomSer_nserIT w regQ_ge13 [false]) P hPA

theorem sessBasePtPrfExtCodeC_extOKCHaltOn_closed (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw0 : 0 < w) (hw64 : 64 ≤ w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
      (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0))).Domain, (wireSpec _).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y →
      sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam g x y) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    ExtOKCHaltOn P (fun _ => True) w M (aEnc ℓ Pt)
      (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam) 35 E
      (LiftCompileSessPt.reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode)) := by
  intro f BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  rw [reSampEC_sessBase_eq w hw0]
  exact asmExtOKCHaltOn P (fun _ => True) _ _ _ (by decide)
    (sessAtomicSampCodeR_ok35HT (hw0 := hw0) hw64 M P _ rfl)
    (sessBasePtPrfQueryCode_okOnHT_closed ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap M P
      hPA)
    (concreteCompMapCfmCode_okHT P (by decide : 35 ≤ 35))

theorem spkPureRestQueryCode_okOnHT_closed (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w cap B : ℕ} (hw0 : 0 < w) (hcap : Fits w cap) (M : RAMMacros)
    (P : ∀ q : (wireSpec (reSampI (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt)))
      (sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0))).Domain, (wireSpec _).Range q → Prop)
    (hPA : ∀ x y, P ⟨.inl (.inr (.inr ())), x⟩ y →
      (layEnc (aEnc ℓ Pt)
        (sLayPt ℓ Pt (BV256 (ℓ := ℓ) (Pt := Pt)) trivial) y).length ≤ cap) :
    let wb := sessRestReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := wb.domCodec
    letI := wb.pairCodec
    let J_rs := reSampI (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt)))
      (sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0)
    let qc0 := spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 cap
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) P w M (aEnc ℓ Pt)
      (fun g' _ y =>
        (layEnc (aEnc ℓ Pt)
          (sLayPt ℓ Pt (J_rs.cod g')
            (adm_noTbl (J_rs.cod g') (sessRest_ptPrf_adm ℓ Pt C K Dh encPt encT decT lam w hw0 g')))
          y).length ≤ cap)
      B (fun g => g = .inl (.inr (.inr ())))
      ({ gQ := qc0.gQ, lQ := qc0.lQ, rQ := qc0.rQ, XQ := qc0.XQ } : QueryCode J_rs) := by
  intro wb
  let _ := wb.domCodec
  let _ := wb.pairCodec
  intro J_rs qc0 g hg
  subst hg
  have hDomLaw := lawful_wireBij_domCodec wb (ptPrf_primAdd_domain ℓ Pt hLaw)
  have hPrim := nativeQueryPrimOKNPt_cap_HT
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs) P (M := M)
    hw0 (fun _ => cap) (.inl (.inr (.inr ()))) hcap hPt
    (sessRest_ptPrf_adm ℓ Pt C K Dh encPt encT decT lam w hw0) rfl
    (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
    (extractPtPrfChalSer_t w regQ_ge13 [true])
    (fun x => extractPtPrfChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] x)
    (fun x => by
      have h := hDomLaw ⟨.inl (.inr (.inr ())), x⟩ []
      rwa [List.append_nil] at h)
    (sessRest_ptPrf_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0)
    hPA
  have hTimeLe : ∀ x : (J_rs.dom (.inl (.inr (.inr ())))).denote,
      (let Lx := (BitCodec.encode (⟨.inl (.inr (.inr ())), x⟩ :
          Σ g' : J_rs.Tag, (J_rs.dom g').denote)).length + cap
       2 * (5 + (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).time x + 5) + Lx + 4 +
         ndesTD (sLayPt ℓ Pt (BV256 (ℓ := ℓ) (Pt := Pt)) trivial) w cap + 12) ≤
      B * J_rs.qCost (.inl (.inr (.inr ()))) + qc0.XQ (.inl (.inr (.inr ()))) x := by
    intro x
    have hnd := ndesTD_mono (sLayPt ℓ Pt (BV256 (ℓ := ℓ) (Pt := Pt)) trivial) w
      (Nat.le_add_left cap
        (BitCodec.encode (.inr x : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)).length)
    change _ ≤ B * J_rs.qCost (.inl (.inr (.inr ()))) +
      (let Lx := (BitCodec.encode (.inr x : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)).length + cap
       2 * (5 + (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).time x + 5) + Lx + 4 +
         ndesTD (sLayPt ℓ Pt (BV256 (ℓ := ℓ) (Pt := Pt)) trivial) w Lx + 12)
    have hEq : (BitCodec.encode (⟨.inl (.inr (.inr ())), x⟩ :
        Σ g' : J_rs.Tag, (J_rs.dom g').denote)).length =
        (BitCodec.encode (.inr x : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)).length := rfl
    dsimp only
    rw [hEq]; omega
  exact PrimOKCHT.mono_time hPrim hTimeLe

/-- **Closed 0-hypothesis `ExtOKCHaltOn` (`B = 35`) for `spkPureRestQueryCode` (`spkLeakRedUParams.EC`)!** -/
theorem spkPureRestExtCodeC_extOKCHaltOn_closed (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w cap : ℕ} (hw0 : 0 < w) (hw64 : 64 ≤ w) (hcap : Fits w cap) (M : RAMMacros)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (P : ∀ q : (wireSpec (reSampI (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt)))
      (sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0))).Domain, (wireSpec _).Range q → Prop)
    (hPA : ∀ x y, P ⟨.inl (.inr (.inr ())), x⟩ y →
      (layEnc (aEnc ℓ Pt)
        (sLayPt ℓ Pt (BV256 (ℓ := ℓ) (Pt := Pt)) trivial) y).length ≤ cap) :
    let f := sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let wb := sessRestReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := wb.domCodec
    letI := wb.pairCodec
    let J_rs := reSampI (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) f
    ExtOKCHaltOn P (fun g => g = .inl (.inr (.inr ()))) w M (aEnc ℓ Pt)
      (fun g' _ y =>
        (layEnc (aEnc ℓ Pt)
          (sLayPt ℓ Pt (J_rs.cod g')
            (adm_noTbl (J_rs.cod g') (sessRest_ptPrf_adm ℓ Pt C K Dh encPt encT decT lam w hw0 g')))
          y).length ≤ cap)
      35 E
      (LiftCompileSessPt.reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 cap)
        concreteCompMapCfmCode)) := by
  intro f wb
  let _ := wb.domCodec
  let _ := wb.pairCodec
  intro J_rs
  rw [reSampEC_sessRest_eq w hw0]
  exact asmExtOKCHaltOn P (fun g => g = .inl (.inr (.inr ()))) _ _ _ (by decide)
    (sessAtomicSampCodeR_ok35HT (hw0 := hw0) hw64 M P _ rfl)
    (spkPureRestQueryCode_okOnHT_closed ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap M P hPA)
    (concreteCompMapCfmCode_okHT P (by decide : 35 ≤ 35))

/-! ### 1.2 Closed `DesOKT` & `SerNatOKPT` for `flatPtCodecCode` & `sessGameCodecCode` (`s1`) -/

/-- **Closed `DesOKT` for `flatPtCodecCode` on any `adm` + `layNoNatTag` Session type!** -/
theorem flatPtCodecCode_desOKT_of_fits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : ℕ} (hw0 : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {tD tS : ℕ} (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    (hno : layNoNatTag (sLayPt ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB : ℕ) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = (t.bitCodec (adm_noTbl t ha)).encode v ∧
      Fits w bs.length ∧
      4 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length ≤ tD)
    (hT3 : 3 ≤ tD)
    (hc : BlockAt p o ((flatPtCodecCode ℓ Pt w hw0 tD tS).des t o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o ((flatPtCodecCode ℓ Pt w hw0 tD tS).desLen t)
      HB tD t In := by
  dsimp only [flatPtCodecCode] at hc ⊢
  rw [dite_eq_left_of_eq_true (eq_true ha)] at hc ⊢
  exact sLayPt_phaseDesOKT_of_fits (spec := spec) hw0 hPt t ha hno M p o HB tD In
    (fun bs v hin => by
      obtain ⟨h1, h2, h3⟩ := hIn bs v hin
      exact ⟨h1.trans (sLayPt_layEnc t (adm_noTbl t ha) v).symm, h2, h3⟩)
    hT3 hc

/-- **Closed `SerNatOKPT` for `flatPtCodecCode` on any `tyFlat` Session type!** -/
theorem flatPtCodecCode_serNatOKPT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : ℕ} (hw0 : 0 < w) {tD tS : ℕ} (t : Ty (atomicSig ℓ Pt)) (hf : tyFlat t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ) (P : t.denote → Prop) (Extra : RAMCfg numRegs → Prop)
    (htS : ∀ v, P v →
      2 * (5 + (48 * ((t.bitCodec (tyFlat_noTbl t hf)).encode v).length +
        flatTimeConst t []) + 5) ≤ tS)
    (hc : BlockAt p o ((flatPtCodecCode ℓ Pt w hw0 tD tS).ser t o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o ((flatPtCodecCode ℓ Pt w hw0 tD tS).serLen t)
      HB Hmax tS t P Extra (fun bs v => bs = (t.bitCodec (tyFlat_noTbl t hf)).encode v) := by
  dsimp only [flatPtCodecCode] at hc ⊢
  rw [dite_eq_left_of_eq_true (eq_true hf)] at hc ⊢
  exact serNatOKPT_of_flatSer (spec := spec) (M := M) hw0 t hf (P := P) (Extra := Extra)
    (HB := HB) (Hmax := Hmax) (tS := tS) htS hc

private theorem serNatOKPT_of_proj_flatSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw0 : 0 < w) {M : RAMMacros}
    {Rt Ut : Ty (atomicSig ℓ Pt)} (hf : tyFlat Ut = true)
    (proj : Rt.denote → Ut.denote)
    (projCode : List (RAMInstr numRegs)) (lP : ℕ) (hlP : projCode.length = lP)
    (hSimp : isSimpleAll projCode = true)
    (hSafe : ∀ (HB Hmax : ℕ) (v : Rt.denote) (c : RAMCfg numRegs),
      Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem Rt v (c.data.regs regX) →
      Fits w (Hmax + 1) → c.data.regs regHp ≤ Hmax →
      SafeAll w projCode c ∧
      InstrsTouchedBelow (c.data.regs regHp + 1) projCode c ∧
      Repr w (aEnc ℓ Pt) HB ((execs projCode c).data.regs regHp) (execs projCode c).data.mem Ut
        (proj v) ((execs projCode c).data.regs regX) ∧
      (execs projCode c).data.regs regHp = c.data.regs regHp ∧
      (execs projCode c).data.regs regFp = c.data.regs regFp ∧
      (execs projCode c).data.regs regSt = c.data.regs regSt ∧
      (execs projCode c).data.regs regOut = c.data.regs regOut ∧
      (execs projCode c).data.regs regC = c.data.regs regC ∧
      (execs projCode c).data.mem = c.data.mem)
    {p : RAMProgram numRegs} {o HB Hmax tS : ℕ}
    {P : Rt.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v →
      2 * lP + 2 * (5 + (48 * ((Ut.bitCodec (tyFlat_noTbl Ut hf)).encode (proj v)).length +
        flatTimeConst Ut []) + 5) ≤ tS)
    (hlP_pos : 0 < lP) (hlP_le : 2 * lP ≤ tS)
    (hc : BlockAt p o
      (projCode ++ nwSerCode (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 Ut hf []) regX
        (o + lP))) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      (lP + (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 Ut hf []).len + 5))
      HB Hmax tS Rt P Extra
      (fun bs v => bs = (Ut.bitCodec (tyFlat_noTbl Ut hf)).encode (proj v)) := by
  obtain ⟨hPblk, hSblk⟩ := blockAt_app hc hlP
  have hSub : SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p (o + lP)
      (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 Ut hf []).len + 5)
      HB Hmax (tS - 2 * lP) Ut (fun u => ∃ v, P v ∧ proj v = u) (fun _ => True)
      (fun bs u => bs = (Ut.bitCodec (tyFlat_noTbl Ut hf)).encode u) :=
    serNatOKPT_of_flatSer (spec := spec) (M := M) hw0 Ut hf
      (fun u ⟨v, hvP, hvu⟩ => by subst hvu; have := htS v hvP; omega) hSblk
  obtain ⟨tS', hw', hsum, hSubSpec, hSubTch⟩ := hSub
  refine ⟨lP + tS', hw', by omega, fun v hvP => ?_, fun v hvP => ?_⟩
  · obtain ⟨gS, hgS⟩ := hSubSpec (proj v) ⟨v, hvP, rfl⟩
    have hD1 := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) projCode o
        hPblk) hlP).mono'
      (Pre' := SerNatPre w (aEnc ℓ Pt) HB Hmax tS Rt v Extra)
      (Q' := fun c c' => c' = execs projCode c) (t' := lP)
      (fun c ⟨hR, _, _, _, hHm, hFit, _⟩ =>
        (hSafe HB Hmax v c hR (fits_mono (by omega) hFit) hHm).1)
      (fun _ _ _ _ => rfl) hlP.le
    have hSeq := det_seq hD1 (det_of hgS) (fun c _ ⟨hR, hOut, hC, hHB, hHm, hFit, _⟩ rfl => by
      obtain ⟨_, _, hRu, eHp, _, _, eOut, eC, _⟩ :=
        hSafe HB Hmax v c hR (fits_mono (by omega) hFit) hHm
      refine ⟨hRu, by rw [eOut, eHp, hOut], by rw [eC, eHp, hC], by rw [eHp]; exact hHB,
        by rw [eHp]; exact hHm, fits_mono (by omega) hFit, trivial⟩)
    refine ⟨_, hSeq.mono (fun _ h => h) ?_ le_rfl⟩
    rintro c c'' ⟨_, hR, _, _, _, hHm, hFit, _⟩ ⟨hpc'', rfl, -, ⟨oOut, oFit, oWords,
      oHp, oFp, oSt, oMem⟩, oRegOut⟩
    obtain ⟨_, _, _, eHp, eFp, eSt, eOut, _, eMem⟩ :=
      hSafe HB Hmax v c hR (fits_mono (by omega) hFit) hHm
    refine ⟨hpc'', ⟨oOut, oFit, oWords, oHp.trans eHp, oFp.trans eFp, oSt.trans eSt,
      fun a ha => ?_⟩, oRegOut.trans eOut⟩
    rw [oMem a (by rw [eHp]; exact ha), eMem]
  · obtain ⟨gS, hgS⟩ := hSubSpec (proj v) ⟨v, hvP, rfl⟩
    have hS1 := block_mono (hlP ▸ straight_spec (spec := spec) w M p projCode o hPblk)
      (Pre' := SerNatPre w (aEnc ℓ Pt) HB Hmax tS Rt v Extra)
      (fun c _ ⟨hR, _, _, _, hHm, hFit, _⟩ =>
        (hSafe HB Hmax v c hR (fits_mono (by omega) hFit) hHm).1)
      (fun _ _ _ _ _ h => h) le_rfl
    have hT1 : BlockTouched (spec := spec) w M p o lP
        (SerNatPre w (aEnc ℓ Pt) HB Hmax tS Rt v Extra)
        (fun c => c.data.regs regHp + tS) :=
      hlP ▸ simple_blockTouched projCode hPblk hSimp
        (fun c _ ⟨hR, _, _, _, hHm, hFit, _⟩ =>
          InstrsTouchedBelow.mono
            (hSafe HB Hmax v c hR (fits_mono (by omega) hFit) hHm).2.1
            (by omega))
    have hT2 : BlockExitsTouched (spec := spec) w M p (o + lP)
        (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 Ut hf []).len + 5)
        (SerNatPre w (aEnc ℓ Pt) HB Hmax (tS - 2 * lP) Ut (proj v) (fun _ => True))
        (fun d => d.data.regs regHp + (tS - 2 * lP)) :=
      blockExitsTouched_of_det hgS
        (fun d hpc hd => (hSubTch (proj v) ⟨v, hvP, rfl⟩) (d.time + tS') d (gS d) ⟨hpc, hd⟩
          (by rw [hgS.run d ⟨hpc, hd⟩ _ le_rfl]; simp))
    refine (blockExitsTouched_seq_of_left hS1 hT1 hT2 (fun _ _ _ => le_rfl) ?_).toBlockTouched
    rintro c _ _ ⟨hR, hOut, hC, hHB, hHm, hFit, _⟩ _ rfl
    obtain ⟨_, _, hRu, eHp, _, _, eOut, eC, _⟩ :=
      hSafe HB Hmax v c hR (fits_mono (by omega) hFit) hHm
    exact ⟨⟨hRu, by rw [eOut, eHp, hOut], by rw [eC, eHp, hC], by rw [eHp]; exact hHB,
      by rw [eHp]; exact hHm, fits_mono (by omega) hFit, trivial⟩, by rw [eHp]; omega⟩

private theorem smRArm0_serNatOKPT {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw0 : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs}
    {o HB Hmax tS : ℕ} {P : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Prop}
    {Extra : RAMCfg numRegs → Prop} (htS0 : 2 ≤ tS)
    (htS : ∀ v, P v →
      2 + 2 * (5 + (48 * (((Ty.opt (B 32) (S := atomicSig ℓ Pt)).bitCodec
          (optBytes_noTbl ℓ Pt)).encode v.1).length +
        flatTimeConst (Ty.opt (B 32) (S := atomicSig ℓ Pt)) []) + 5) ≤ tS)
    (hc : BlockAt p o (smRArm0Code ℓ Pt w o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o (smRArm0Len ℓ Pt w) HB Hmax tS
      (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) P Extra
      (fun bs v =>
        bs = ((Ty.opt (B 32) (S := atomicSig ℓ Pt)).bitCodec (optBytes_noTbl ℓ Pt)).encode v.1) :=
  serNatOKPT_of_proj_flatSer (Rt := smRT (ℓ := ℓ) (Pt := Pt) GhostStT)
    (Ut := .opt (B 32)) hw0 rfl Prod.fst [.load regX regX] 1 rfl rfl
    (fun _ _ _ c hR _ _ =>
      ⟨by simp [SafeAll, Safe],
       by have := hR.2.2.1; simp [InstrsTouchedBelow, InstrTouchedBelow]; omega,
       by simpa [exec, RAMData.set, regHp, regX] using hR.2.2.2.1,
       rfl, rfl, rfl, rfl, rfl, rfl⟩)
    htS (by decide) htS0 hc

private theorem smRArm1_serNatOKPT {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw0 : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs}
    {o HB Hmax tS : ℕ} {P : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Prop}
    {Extra : RAMCfg numRegs → Prop} (htS0 : 8 ≤ tS)
    (htS : ∀ v, P v →
      8 + 2 * (5 + (48 * (((Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).bitCodec
          (optRecv_noTbl ℓ Pt)).encode v.2.1).length +
        flatTimeConst (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) []) + 5) ≤ tS)
    (hc : BlockAt p o (smRArm1Code ℓ Pt w o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o (smRArm1Len ℓ Pt w) HB Hmax tS
      (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) P Extra
      (fun bs v =>
        bs = ((Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).bitCodec
          (optRecv_noTbl ℓ Pt)).encode v.2.1) :=
  serNatOKPT_of_proj_flatSer (Rt := smRT (ℓ := ℓ) (Pt := Pt) GhostStT)
    (Ut := .opt (recvResultT (ℓ := ℓ) (Pt := Pt))) hw0 rfl
    (fun v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote => v.2.1)
    [.const rONE 1, .bin .add rD regX rONE, .load regX rD, .load regX regX] 4 rfl rfl
    (fun _ _ _ c hR hFit _ => by
      have h1 : Fits w 1 := fits_one hw0
      have hxH := hR.2.2.1
      have hyH := hR.2.2.2.2.2.2.1
      have hfX1 : Fits w (c.data.regs regX + 1) := fits_mono (by omega) hFit
      simp only [regHp, regX] at hfX1 hxH hyH
      refine ⟨by simp [SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, regX, rONE, h1, hfX1],
        ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, regHp,
          regX, rD, rONE]
        omega
      · simpa [exec, RAMData.set, RAMBinOp.eval, regHp, regX, rD, rONE] using hR.2.2.2.2.2.2.2.1)
    htS (by decide) htS0 hc

private theorem smRArm2_serNatOKPT {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw0 : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs}
    {o HB Hmax tS : ℕ} {P : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Prop}
    {Extra : RAMCfg numRegs → Prop} (htS0 : 10 ≤ tS)
    (htS : ∀ v, P v →
      10 + 2 * (5 + (48 * (((Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))).bitCodec
          (optGhost_noTbl ℓ Pt)).encode v.2.2).length +
        flatTimeConst (Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))) []) + 5) ≤ tS)
    (hc : BlockAt p o (smRArm2Code ℓ Pt w o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o (smRArm2Len ℓ Pt w) HB Hmax tS
      (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) P Extra
      (fun bs v =>
        bs = ((Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))).bitCodec
          (optGhost_noTbl ℓ Pt)).encode v.2.2) :=
  serNatOKPT_of_proj_flatSer (Rt := smRT (ℓ := ℓ) (Pt := Pt) GhostStT)
    (Ut := .opt (GhostStT (ℓ := ℓ) (Pt := Pt))) hw0 rfl
    (fun v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote => v.2.2)
    [.const rONE 1, .bin .add rD regX rONE, .load regX rD, .bin .add rD regX rONE, .load regX rD]
    5 rfl rfl
    (fun _ _ _ c hR hFit _ => by
      have h1 : Fits w 1 := fits_one hw0
      have hxH := hR.2.2.1
      have hyH := hR.2.2.2.2.2.2.1
      have hfX1 : Fits w (c.data.regs regX + 1) := fits_mono (by omega) hFit
      have hfY1 : Fits w (c.data.mem (c.data.regs regX + 1) + 1) := fits_mono (by omega) hFit
      simp only [regHp, regX] at hfX1 hfY1 hxH hyH
      refine ⟨by simp [SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, regX, rD, rONE, h1, hfX1,
          hfY1],
        ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, regHp,
          regX, rD, rONE]
        omega
      · simpa [exec, RAMData.set, RAMBinOp.eval, regHp, regX, rD, rONE] using hR.2.2.2.2.2.2.2.2)
    htS (by decide) htS0 hc

private theorem serSumStep_inl_t {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw0 : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {serA serB : ℕ → List (RAMInstr numRegs)}
    {lA lB o HB Hmax tS : ℕ} {QtA QtB Rt : Ty S} (qa : QtA.denote)
    {P : Rt.denote → Prop} {Out : List Bool → Rt.denote → Prop}
    (hAlen : ∀ o', (serA o').length = lA)
    (hBlen : ∀ o', (serB o').length = lB)
    (htS0 : 10 ≤ tS)
    (hc : BlockAt p o (serSumStepCode serA serB o))
    (hA : BlockAt p (o + 3 + (2 + lB) + 2) (serA (o + 3 + (2 + lB) + 2)) →
      SerNatOKPT (spec := spec) w M enc p (o + 3 + (2 + lB) + 2) lA HB Hmax (tS - 10) Rt P
        (fun _ => True) Out) :
    SerNatOKPT (spec := spec) w M enc p o (7 + lA + lB) HB Hmax tS Rt P
      (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem (.sum QtA QtB) (.inl qa)
        (c.data.regs rR)) Out := by
  obtain ⟨hpre, hite⟩ := blockAt_app hc
    (rfl : ([RAMInstr.const rONE 1, .const rZ 0, .load rT rR]).length = 3)
  dsimp only [List.length_cons, List.length_nil] at hite
  obtain ⟨hbr, hj, _, hT⟩ := iteC_parts hite
  have hELen : ([RAMInstr.bin .add rD rR rONE, .load rR rD] ++ serB (o + 3 + 1 + 2)).length =
      2 + lB := by simp [hBlen]; omega
  have hTLen : (serA (o + 3 + (2 + lB) + 2)).length = lA := hAlen _
  rw [hELen] at hbr hj hT
  rw [hTLen] at hj
  obtain ⟨tS', hw', hsum, hASpec, hATch⟩ := hA hT
  have h1fit : Fits w 1 := fits_one hw0
  have h0fit : Fits w 0 := fits_of_le_w (Nat.zero_le w)
  refine ⟨5 + tS', hw', by omega, fun v hvP => ?_, fun v hvP => ?_⟩
  · obtain ⟨gA, hgA⟩ := hASpec v hvP
    have hPreB := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.const rONE 1, .const rZ 0, .load rT rR] o hpre) (rfl : _ = 3)).mono'
      (Pre' := SerNatPre w enc HB Hmax tS Rt v
        (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem (.sum QtA QtB) (.inl qa)
          (c.data.regs rR)))
      (Q' := fun c c' => c' = execs [.const rONE 1, .const rZ 0, .load rT rR] c) (t' := 3)
      (fun _ _ => by simp [SafeAll, Safe, h1fit, h0fit])
      (fun _ _ _ _ => rfl) le_rfl
    have hIte := det_ite_true (.eq rT rZ)
      (Pre := fun d => d.data.regs rT = 0 ∧ d.data.regs rZ = 0 ∧
        SerNatPre w enc HB Hmax (tS - 10) Rt v (fun _ => True) d)
      hbr hj (det_of hgA)
      (fun d _ ⟨hT0, hZ0, _⟩ => by simp [condHolds, hT0, hZ0])
      (fun _ _ ⟨_, _, hR, hOut, hC, hHB, hHm, hFit, _⟩ =>
        ⟨hR, hOut, hC, hHB, hHm, hFit, trivial⟩)
    have hFull := DetB.len_eq (len' := 7 + lA + lB)
      (det_seq hPreB hIte (fun c _ ⟨hR, hOut, hC, hHB, hHm, hFit, hRq⟩ rfl => by
        have htag0 : c.data.mem (c.data.regs rR) = 0 := hRq.2.2.2.1
        refine ⟨by simp [exec, RAMData.set, rONE, rZ, rT, rR, htag0],
          by simp [exec, RAMData.set, rONE, rZ, rT],
          ?_, ?_, ?_, ?_, ?_, fits_mono (by omega) hFit, trivial⟩
        · simpa [exec, RAMData.set, regHp, regX, rONE, rZ, rT] using hR
        · simpa [exec, RAMData.set, regOut, regHp, rONE, rZ, rT] using hOut
        · simpa [exec, RAMData.set, regC, regHp, rONE, rZ, rT] using hC
        · simpa [exec, RAMData.set, regHp, rONE, rZ, rT] using hHB
        · simpa [exec, RAMData.set, regHp, rONE, rZ, rT] using hHm))
      (by omega)
    refine ⟨_, hFull.mono (fun _ h => h) ?_ (by omega)⟩
    rintro c c'' _ ⟨hpc'', rfl, -, ⟨oOut, oFit, oWords, oHp, oFp, oSt, oMem⟩, oRegOut⟩
    refine ⟨hpc'', ⟨oOut, oFit, oWords, ?_, ?_, ?_, fun a ha => ?_⟩, ?_⟩
    · simpa [exec, RAMData.set, regHp, rONE, rZ, rT] using oHp
    · simpa [exec, RAMData.set, regFp, rONE, rZ, rT] using oFp
    · simpa [exec, RAMData.set, regSt, rONE, rZ, rT] using oSt
    · exact oMem a (by simpa [exec, RAMData.set, regHp, rONE, rZ, rT] using ha)
    · simpa [exec, RAMData.set, regOut, rONE, rZ, rT] using oRegOut
  · obtain ⟨gA, hgA⟩ := hASpec v hvP
    have hABT := DetBT.of_detB_blockTouched (det_of hgA) (hATch v hvP)
    have hPreBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.const rONE 1, .const rZ 0, .load rT rR] o
      (Pre := SerNatPre w enc HB Hmax tS Rt v
        (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem (.sum QtA QtB) (.inl qa)
          (c.data.regs rR)))
      (B := fun c => c.data.regs regHp + tS) hpre
      (fun _ _ => by simp [SafeAll, Safe, h1fit, h0fit])
      (fun c ⟨_, _, _, _, _, _, hRq⟩ => by
        have h := hRq.2.2.1
        simp only [regHp, rR] at h
        simp [InstrsTouchedBelow, InstrTouchedBelow, set_regs, exec, regHp, rONE, rZ, rR]
        omega)) (rfl : _ = 3)
    have hIteBT := detBT_ite_true (.eq rT rZ)
      (Pre := fun d => d.data.regs rT = 0 ∧ d.data.regs rZ = 0 ∧
        SerNatPre w enc HB Hmax (tS - 10) Rt v (fun _ => True) d)
      (B := fun d => d.data.regs regHp + tS)
      hbr hj hABT
      (fun d _ ⟨hT0, hZ0, _⟩ => by simp [condHolds, hT0, hZ0])
      (fun _ _ ⟨_, _, hR, hOut, hC, hHB, hHm, hFit, _⟩ =>
        ⟨hR, hOut, hC, hHB, hHm, hFit, trivial⟩)
      (fun _ _ _ => by simp [goto_data])
    have hFullBT := DetBT.len_eq (len' := 7 + lA + lB)
      (detBT_seq hPreBT hIteBT
        (fun c _ ⟨hR, hOut, hC, hHB, hHm, hFit, hRq⟩ _ => by
          have htag0 : c.data.mem (c.data.regs rR) = 0 := hRq.2.2.2.1
          refine ⟨by simp [exec, RAMData.set, rONE, rZ, rT, rR, htag0],
            by simp [exec, RAMData.set, rONE, rZ, rT],
            ?_, ?_, ?_, ?_, ?_, fits_mono (by omega) hFit, trivial⟩
          · simpa [exec, RAMData.set, regHp, regX, rONE, rZ, rT] using hR
          · simpa [exec, RAMData.set, regOut, regHp, rONE, rZ, rT] using hOut
          · simpa [exec, RAMData.set, regC, regHp, rONE, rZ, rT] using hC
          · simpa [exec, RAMData.set, regHp, rONE, rZ, rT] using hHB
          · simpa [exec, RAMData.set, regHp, rONE, rZ, rT] using hHm)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => by simp [exec, RAMData.set, regHp, rONE, rZ, rT]))
      (by omega)
    exact hFullBT.toBlockTouched

private theorem serSumStep_inr_t {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw0 : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {serA serB : ℕ → List (RAMInstr numRegs)}
    {lA lB o HB Hmax tS : ℕ} {QtA QtB Rt : Ty S} (qb : QtB.denote)
    {P : Rt.denote → Prop} {Out : List Bool → Rt.denote → Prop}
    (hAlen : ∀ o', (serA o').length = lA)
    (hBlen : ∀ o', (serB o').length = lB)
    (htS0 : 14 ≤ tS)
    (hc : BlockAt p o (serSumStepCode serA serB o))
    (hB : BlockAt p (o + 3 + 1 + 2) (serB (o + 3 + 1 + 2)) →
      SerNatOKPT (spec := spec) w M enc p (o + 3 + 1 + 2) lB HB Hmax (tS - 14) Rt P
        (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem QtB qb (c.data.regs rR)) Out) :
    SerNatOKPT (spec := spec) w M enc p o (7 + lA + lB) HB Hmax tS Rt P
      (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem (.sum QtA QtB) (.inr qb)
        (c.data.regs rR)) Out := by
  obtain ⟨hpre, hite⟩ := blockAt_app hc
    (rfl : ([RAMInstr.const rONE 1, .const rZ 0, .load rT rR]).length = 3)
  dsimp only [List.length_cons, List.length_nil] at hite
  obtain ⟨hbr, hj, hE, _⟩ := iteC_parts hite
  have hELen : ([RAMInstr.bin .add rD rR rONE, .load rR rD] ++ serB (o + 3 + 1 + 2)).length =
      2 + lB := by simp [hBlen]; omega
  have hTLen : (serA (o + 3 + (2 + lB) + 2)).length = lA := hAlen _
  rw [hELen] at hbr hj
  rw [hTLen] at hj
  obtain ⟨hAdv, hBblk⟩ := blockAt_app hE
    (rfl : ([RAMInstr.bin .add rD rR rONE, .load rR rD]).length = 2)
  dsimp only [List.length_cons, List.length_nil] at hBblk
  obtain ⟨tS', hw', hsum, hBSpec, hBTch⟩ := hB hBblk
  have h1fit : Fits w 1 := fits_one hw0
  have h0fit : Fits w 0 := fits_of_le_w (Nat.zero_le w)
  refine ⟨7 + tS', hw', by omega, fun v hvP => ?_, fun v hvP => ?_⟩
  · obtain ⟨gB, hgB⟩ := hBSpec v hvP
    have hPreB := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.const rONE 1, .const rZ 0, .load rT rR] o hpre) (rfl : _ = 3)).mono'
      (Pre' := SerNatPre w enc HB Hmax tS Rt v
        (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem (.sum QtA QtB) (.inr qb)
          (c.data.regs rR)))
      (Q' := fun c c' => c' = execs [.const rONE 1, .const rZ 0, .load rT rR] c) (t' := 3)
      (fun _ _ => by simp [SafeAll, Safe, h1fit, h0fit])
      (fun _ _ _ _ => rfl) le_rfl
    have hAdvB := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.bin .add rD rR rONE, .load rR rD] _ hAdv) (rfl : _ = 2)).mono'
      (Pre' := fun d => d.data.regs rONE = 1 ∧
        SerNatPre w enc HB Hmax (tS - 14) Rt v
          (fun d' => Repr w enc HB (d'.data.regs regHp) d'.data.mem (.sum QtA QtB) (.inr qb)
            (d'.data.regs rR)) d ∧ Fits w (Hmax + 1))
      (Q' := fun d d' => d' = execs [.bin .add rD rR rONE, .load rR rD] d) (t' := 2)
      (fun d ⟨h1, ⟨_, _, _, _, hHm, _, hRq⟩, hF1⟩ => by
        have hrH := hRq.2.2.1
        have hfR1 : Fits w (d.data.regs rR + 1) := fits_mono (by omega) hF1
        simp [SafeAll, Safe, RAMBinOp.eval, rR, rONE, h1, hfR1])
      (fun _ _ _ _ => rfl) le_rfl
    have hElse := det_seq hAdvB (det_of hgB)
      (fun d _ ⟨h1, ⟨hR, hOut, hC, hHB, hHm, hFit, hRq⟩, _⟩ rfl => by
        refine ⟨?_, ?_, ?_, ?_, ?_, hFit, ?_⟩
        · simpa [exec, RAMData.set, regHp, regX, rD, rR] using hR
        · simpa [exec, RAMData.set, regOut, regHp, rD, rR] using hOut
        · simpa [exec, RAMData.set, regC, regHp, rD, rR] using hC
        · simpa [exec, RAMData.set, regHp, rD, rR] using hHB
        · simpa [exec, RAMData.set, regHp, rD, rR] using hHm
        · simpa [exec, RAMData.set, RAMBinOp.eval, regHp, rD, rR, rONE, h1] using hRq.2.2.2.2)
    have hIte := det_ite_false (.eq rT rZ)
      (Pre := fun d => d.data.regs rT = 1 ∧ d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
        SerNatPre w enc HB Hmax (tS - 14) Rt v
          (fun d' => Repr w enc HB (d'.data.regs regHp) d'.data.mem (.sum QtA QtB) (.inr qb)
            (d'.data.regs rR)) d ∧ Fits w (Hmax + 1))
      hbr hj hElse
      (fun d _ ⟨hT1, _, hZ0, _⟩ => by simp [condHolds, hT1, hZ0])
      (fun _ _ ⟨_, h1, _, hS, hF1⟩ => ⟨h1, hS, hF1⟩)
    have hFull := DetB.len_eq (len' := 7 + lA + lB)
      (det_seq hPreB hIte (fun c _ ⟨hR, hOut, hC, hHB, hHm, hFit, hRq⟩ rfl => by
        have htag1 : c.data.mem (c.data.regs rR) = 1 := hRq.2.2.2.1
        refine ⟨by simp [exec, RAMData.set, rONE, rZ, rT, rR, htag1],
          by simp [exec, RAMData.set, rONE, rZ, rT],
          by simp [exec, RAMData.set, rONE, rZ, rT],
          ⟨?_, ?_, ?_, ?_, ?_, fits_mono (by omega) hFit, ?_⟩,
          fits_mono (by omega) hFit⟩
        · simpa [exec, RAMData.set, regHp, regX, rONE, rZ, rT] using hR
        · simpa [exec, RAMData.set, regOut, regHp, rONE, rZ, rT] using hOut
        · simpa [exec, RAMData.set, regC, regHp, rONE, rZ, rT] using hC
        · simpa [exec, RAMData.set, regHp, rONE, rZ, rT] using hHB
        · simpa [exec, RAMData.set, regHp, rONE, rZ, rT] using hHm
        · simpa [exec, RAMData.set, regHp, rR, rONE, rZ, rT] using hRq))
      (by omega)
    refine ⟨_, hFull.mono (fun _ h => h) ?_ (by omega)⟩
    rintro c c'' _ ⟨hpc'', rfl, -, -, ⟨oOut, oFit, oWords, oHp, oFp, oSt, oMem⟩, oRegOut⟩
    refine ⟨hpc'', ⟨oOut, oFit, oWords, ?_, ?_, ?_, fun a ha => ?_⟩, ?_⟩
    · simpa [goto_data, exec, RAMData.set, regHp, rD, rR, rONE, rZ, rT] using oHp
    · simpa [goto_data, exec, RAMData.set, regFp, rD, rR, rONE, rZ, rT] using oFp
    · simpa [goto_data, exec, RAMData.set, regSt, rD, rR, rONE, rZ, rT] using oSt
    · exact oMem a (by simpa [goto_data, exec, RAMData.set, regHp, rD, rR, rONE, rZ, rT] using ha)
    · simpa [goto_data, exec, RAMData.set, regOut, rD, rR, rONE, rZ, rT] using oRegOut
  · obtain ⟨gB, hgB⟩ := hBSpec v hvP
    have hBBT := DetBT.of_detB_blockTouched (det_of hgB) (hBTch v hvP)
    have hPreBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.const rONE 1, .const rZ 0, .load rT rR] o
      (Pre := SerNatPre w enc HB Hmax tS Rt v
        (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem (.sum QtA QtB) (.inr qb)
          (c.data.regs rR)))
      (B := fun c => c.data.regs regHp + tS) hpre
      (fun _ _ => by simp [SafeAll, Safe, h1fit, h0fit])
      (fun c ⟨_, _, _, _, _, _, hRq⟩ => by
        have h := hRq.2.2.1
        simp only [regHp, rR] at h
        simp [InstrsTouchedBelow, InstrTouchedBelow, set_regs, exec, regHp, rONE, rZ, rR]
        omega)) (rfl : _ = 3)
    have hAdvBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.bin .add rD rR rONE, .load rR rD] _
      (Pre := fun d => d.data.regs rONE = 1 ∧
        SerNatPre w enc HB Hmax (tS - 14) Rt v
          (fun d' => Repr w enc HB (d'.data.regs regHp) d'.data.mem (.sum QtA QtB) (.inr qb)
            (d'.data.regs rR)) d ∧ Fits w (Hmax + 1))
      (B := fun d => d.data.regs regHp + tS) hAdv
      (fun d ⟨h1, ⟨_, _, _, _, hHm, _, hRq⟩, hF1⟩ => by
        have hrH := hRq.2.2.1
        have hfR1 : Fits w (d.data.regs rR + 1) := fits_mono (by omega) hF1
        simp [SafeAll, Safe, RAMBinOp.eval, rR, rONE, h1, hfR1])
      (fun d ⟨h1, ⟨_, _, _, _, _, _, hRq⟩, _⟩ => by
        have h := hRq.2.2.1
        simp only [regHp, rR] at h
        simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, regHp,
          rD, rR, rONE, h1]
        omega)) (rfl : _ = 2)
    have hElseBT := detBT_seq hAdvBT hBBT
      (fun d _ ⟨h1, ⟨hR, hOut, hC, hHB, hHm, hFit, hRq⟩, _⟩ _ => by
        refine ⟨?_, ?_, ?_, ?_, ?_, hFit, ?_⟩
        · simpa [exec, RAMData.set, regHp, regX, rD, rR] using hR
        · simpa [exec, RAMData.set, regOut, regHp, rD, rR] using hOut
        · simpa [exec, RAMData.set, regC, regHp, rD, rR] using hC
        · simpa [exec, RAMData.set, regHp, rD, rR] using hHB
        · simpa [exec, RAMData.set, regHp, rD, rR] using hHm
        · simpa [exec, RAMData.set, RAMBinOp.eval, regHp, rD, rR, rONE, h1] using hRq.2.2.2.2)
      (fun _ _ _ => le_rfl)
      (fun _ _ _ _ => by simp [exec, RAMData.set, regHp, rD, rR])
    have hIteBT := detBT_ite_false (.eq rT rZ)
      (Pre := fun d => d.data.regs rT = 1 ∧ d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
        SerNatPre w enc HB Hmax (tS - 14) Rt v
          (fun d' => Repr w enc HB (d'.data.regs regHp) d'.data.mem (.sum QtA QtB) (.inr qb)
            (d'.data.regs rR)) d ∧ Fits w (Hmax + 1))
      (B := fun d => d.data.regs regHp + tS)
      hbr hj hElseBT
      (fun d _ ⟨hT1, _, hZ0, _⟩ => by simp [condHolds, hT1, hZ0])
      (fun _ _ ⟨_, h1, _, hS, hF1⟩ => ⟨h1, hS, hF1⟩)
      (fun _ _ _ => le_rfl)
    have hFullBT := DetBT.len_eq (len' := 7 + lA + lB)
      (detBT_seq hPreBT hIteBT
        (fun c _ ⟨hR, hOut, hC, hHB, hHm, hFit, hRq⟩ _ => by
          have htag1 : c.data.mem (c.data.regs rR) = 1 := hRq.2.2.2.1
          refine ⟨by simp [exec, RAMData.set, rONE, rZ, rT, rR, htag1],
            by simp [exec, RAMData.set, rONE, rZ, rT],
            by simp [exec, RAMData.set, rONE, rZ, rT],
            ⟨?_, ?_, ?_, ?_, ?_, fits_mono (by omega) hFit, ?_⟩,
            fits_mono (by omega) hFit⟩
          · simpa [exec, RAMData.set, regHp, regX, rONE, rZ, rT] using hR
          · simpa [exec, RAMData.set, regOut, regHp, rONE, rZ, rT] using hOut
          · simpa [exec, RAMData.set, regC, regHp, rONE, rZ, rT] using hC
          · simpa [exec, RAMData.set, regHp, rONE, rZ, rT] using hHB
          · simpa [exec, RAMData.set, regHp, rONE, rZ, rT] using hHm
          · simpa [exec, RAMData.set, regHp, rR, rONE, rZ, rT] using hRq)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => by simp [exec, RAMData.set, regHp, rONE, rZ, rT]))
      (by omega)
    exact hFullBT.toBlockTouched

/-- **Closed `SerNatOKPT` for `smRSerCode` (`smRT GhostStT`)!** -/
theorem smRSerCode_serNatOKPT {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw0 : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs}
    (FB o HB Hmax tS respCap : ℕ) (hFB : FB + 1 < HB)
    (q : (SessG ℓ).Domain)
    (htS : 70 + 2 * (5 + (48 * respCap + smRMaxFlatConst ℓ Pt) + 5) ≤ tS)
    (hc : BlockAt p o (smRSerCode ℓ Pt FB w o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o (smRSerLen ℓ Pt w) HB Hmax tS
      (smRT (ℓ := ℓ) (Pt := Pt) GhostStT)
      (fun v => (smRBits q v).length ≤ respCap)
      (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
        (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc q) (c.data.mem (FB + 1)))
      (fun bs v => bs = smRBits q v) := by
  obtain ⟨hld, hbody⟩ := blockAt_app hc
    (rfl : ([RAMInstr.const rD (FB + 1), .load rR rD]).length = 2)
  dsimp only [List.length_cons, List.length_nil] at hbody
  have hc0 : flatTimeConst (Ty.opt (B 32) (S := atomicSig ℓ Pt)) [] ≤ smRMaxFlatConst ℓ Pt :=
    Nat.le_max_left _ _
  have hc1 : flatTimeConst (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) [] ≤ smRMaxFlatConst ℓ Pt :=
    le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hc2 : flatTimeConst (Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))) [] ≤ smRMaxFlatConst ℓ Pt :=
    le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have l4 := serSumStepCode_length (smRArm1Code ℓ Pt w) (smRArm2Code ℓ Pt w)
    (smRArm1Len ℓ Pt w) (smRArm2Len ℓ Pt w) (smRArm1Code_length ℓ Pt w) (smRArm2Code_length ℓ Pt w)
  have l3 := serSumStepCode_length (smRArm1Code ℓ Pt w) _
    (smRArm1Len ℓ Pt w) _ (smRArm1Code_length ℓ Pt w) l4
  have l2 := serSumStepCode_length (smRArm0Code ℓ Pt w) _
    (smRArm0Len ℓ Pt w) _ (smRArm0Code_length ℓ Pt w) l3
  have hBodyOK : SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p (o + 2) (smRBodyLen ℓ Pt w)
      HB Hmax (tS - 4) (smRT (ℓ := ℓ) (Pt := Pt) GhostStT)
      (fun v => (smRBits q v).length ≤ respCap)
      (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
        (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc q) (c.data.regs rR))
      (fun bs v => bs = smRBits q v) := by
    rcases q with ((((⟨p0, m0, r0⟩ | ⟨p0, m0, m1, r0⟩) | ⟨p0, c0⟩) | ⟨p0, c0⟩) | p0)
    · exact serSumStep_inl_t hw0 _ (smRArm0Code_length ℓ Pt w) l2 (by omega) hbody fun hA =>
        smRArm0_serNatOKPT hw0 (by omega) (fun v hv => by dsimp [smRBits] at hv; omega) hA
    · exact serSumStep_inr_t hw0 _ (smRArm0Code_length ℓ Pt w) l2 (by omega) hbody fun hB1 =>
        serSumStep_inl_t hw0 _ (smRArm0Code_length ℓ Pt w) l3 (by omega) hB1 fun hA =>
          smRArm0_serNatOKPT hw0 (by omega) (fun v hv => by dsimp [smRBits] at hv; omega) hA
    · exact serSumStep_inr_t hw0 _ (smRArm0Code_length ℓ Pt w) l2 (by omega) hbody fun hB1 =>
        serSumStep_inr_t hw0 _ (smRArm0Code_length ℓ Pt w) l3 (by omega) hB1 fun hB2 =>
          serSumStep_inl_t hw0 _ (smRArm1Code_length ℓ Pt w) l4 (by omega) hB2 fun hA =>
            smRArm1_serNatOKPT hw0 (by omega) (fun v hv => by dsimp [smRBits] at hv; omega) hA
    · exact serSumStep_inr_t hw0 _ (smRArm0Code_length ℓ Pt w) l2 (by omega) hbody fun hB1 =>
        serSumStep_inr_t hw0 _ (smRArm0Code_length ℓ Pt w) l3 (by omega) hB1 fun hB2 =>
          serSumStep_inr_t hw0 _ (smRArm1Code_length ℓ Pt w) l4 (by omega) hB2 fun hB3 =>
            serSumStep_inl_t hw0 _ (smRArm1Code_length ℓ Pt w) (smRArm2Code_length ℓ Pt w)
              (by omega) hB3 fun hA =>
              smRArm1_serNatOKPT hw0 (by omega) (fun v hv => by dsimp [smRBits] at hv; omega) hA
    · exact serSumStep_inr_t hw0 _ (smRArm0Code_length ℓ Pt w) l2 (by omega) hbody fun hB1 =>
        serSumStep_inr_t hw0 _ (smRArm0Code_length ℓ Pt w) l3 (by omega) hB1 fun hB2 =>
          serSumStep_inr_t hw0 _ (smRArm1Code_length ℓ Pt w) l4 (by omega) hB2 fun hB3 =>
            serSumStep_inr_t hw0 _ (smRArm1Code_length ℓ Pt w) (smRArm2Code_length ℓ Pt w)
              (by omega) hB3 fun hB4 =>
              smRArm2_serNatOKPT hw0 (by omega) (fun v hv => by dsimp [smRBits] at hv; omega) hB4
  obtain ⟨tS', hw', hsum, hBodySpec, hBodyTch⟩ := hBodyOK
  refine ⟨2 + tS', hw', by omega, fun v hvP => ?_, fun v hvP => ?_⟩
  · obtain ⟨gB, hgB⟩ := hBodySpec v hvP
    have hLdD := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.const rD (FB + 1), .load rR rD] o hld) (rfl : _ = 2)).mono'
      (Pre' := SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) v
        (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
          (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc q) (c.data.mem (FB + 1))))
      (Q' := fun c c' => c' = execs [.const rD (FB + 1), .load rR rD] c) (t' := 2)
      (fun c ⟨_, _, _, hHB, hHm, hFit, _⟩ => by
        have hfFB : Fits w (FB + 1) := fits_mono (by omega) hFit
        simp [SafeAll, Safe, hfFB])
      (fun _ _ _ _ => rfl) le_rfl
    have hSeq := det_seq hLdD (det_of hgB)
      (fun c _ ⟨hR, hOut, hC, hHB, hHm, hFit, hRq⟩ rfl =>
        ⟨by simpa [exec, RAMData.set, regHp, regX, rD, rR] using hR,
         by simpa [exec, RAMData.set, regOut, regHp, rD, rR] using hOut,
         by simpa [exec, RAMData.set, regC, regHp, rD, rR] using hC,
         by simpa [exec, RAMData.set, regHp, rD, rR] using hHB,
         by simpa [exec, RAMData.set, regHp, rD, rR] using hHm,
         fits_mono (by omega) hFit,
         by simpa [exec, RAMData.set, regHp, rD, rR] using hRq⟩)
    refine ⟨_, hSeq.mono (fun _ h => h) ?_ le_rfl⟩
    rintro c c'' _ ⟨hpc'', rfl, -, ⟨oOut, oFit, oWords, oHp, oFp, oSt, oMem⟩, oRegOut⟩
    refine ⟨hpc'', ⟨oOut, oFit, oWords, ?_, ?_, ?_, fun a ha => ?_⟩, ?_⟩
    · simpa [exec, RAMData.set, regHp, rD, rR] using oHp
    · simpa [exec, RAMData.set, regFp, rD, rR] using oFp
    · simpa [exec, RAMData.set, regSt, rD, rR] using oSt
    · exact oMem a (by simpa [exec, RAMData.set, regHp, rD, rR] using ha)
    · simpa [exec, RAMData.set, regOut, rD, rR] using oRegOut
  · obtain ⟨gB, hgB⟩ := hBodySpec v hvP
    have hBBT := DetBT.of_detB_blockTouched (det_of hgB) (hBodyTch v hvP)
    have hLdBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.const rD (FB + 1), .load rR rD] o
      (Pre := SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) v
        (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
          (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc q) (c.data.mem (FB + 1))))
      (B := fun c => c.data.regs regHp + tS) hld
      (fun c ⟨_, _, _, hHB, hHm, hFit, _⟩ => by
        have hfFB : Fits w (FB + 1) := fits_mono (by omega) hFit
        simp [SafeAll, Safe, hfFB])
      (fun c ⟨_, _, _, hHB, _, _, _⟩ => by
        simp only [regHp] at hHB
        simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, regHp]
        omega)) (rfl : _ = 2)
    have hSeqBT := detBT_seq hLdBT hBBT
      (fun c _ ⟨hR, hOut, hC, hHB, hHm, hFit, hRq⟩ _ =>
        ⟨by simpa [exec, RAMData.set, regHp, regX, rD, rR] using hR,
         by simpa [exec, RAMData.set, regOut, regHp, rD, rR] using hOut,
         by simpa [exec, RAMData.set, regC, regHp, rD, rR] using hC,
         by simpa [exec, RAMData.set, regHp, rD, rR] using hHB,
         by simpa [exec, RAMData.set, regHp, rD, rR] using hHm,
         fits_mono (by omega) hFit,
         by simpa [exec, RAMData.set, regHp, rD, rR] using hRq⟩)
      (fun _ _ _ => le_rfl)
      (fun _ _ _ _ => by simp [exec, RAMData.set, regHp, rD, rR])
    exact (DetBT.len_eq hSeqBT rfl).toBlockTouched

theorem sessGameCodecCode_desOKT_flat {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : ℕ} (hw0 : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {FB tD tS : ℕ} (t : Ty (atomicSig ℓ Pt))
    (hNotSum : ∀ a b, t ≠ .sum a b)
    (ha : adm ℓ Pt t = true)
    (hno : layNoNatTag (sLayPt ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB : ℕ) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = (t.bitCodec (adm_noTbl t ha)).encode v ∧
      Fits w bs.length ∧
      4 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length ≤ tD)
    (hT3 : 3 ≤ tD)
    (hc : BlockAt p o ((sessGameCodecCode ℓ Pt FB w hw0 tD tS).des t o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      ((sessGameCodecCode ℓ Pt FB w hw0 tD tS).desLen t) HB tD t In := by
  cases t with
  | sum a b => exact absurd rfl (hNotSum a b)
  | base _ | unit | bool | nat | opt _ | prod _ _ | list _ | tbl _ =>
      exact flatPtCodecCode_desOKT_of_fits (tS := tS) hw0 hPt _ ha hno M p o HB In hIn hT3 hc

/-- **Closed `SerNatOKPT` for `sessGameCodecCode` on `(e2eSessionCodec ℓ Pt).R` (`handle` phase)!** -/
theorem sessGameCodecCode_serNatOKPT_step {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : ℕ} (hw0 : 0 < w) {FB tD tS : ℕ} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax respCap : ℕ) (hFB : FB + 1 < HB)
    (q : (SessG ℓ).Domain)
    (htS : 70 + 2 * (5 + (48 * respCap + smRMaxFlatConst ℓ Pt) + 5) ≤ tS)
    (hc : BlockAt p o ((sessGameCodecCode ℓ Pt FB w hw0 tD tS).ser (e2eSessionCodec ℓ Pt).R o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      ((sessGameCodecCode ℓ Pt FB w hw0 tD tS).serLen (e2eSessionCodec ℓ Pt).R)
      HB Hmax tS (e2eSessionCodec ℓ Pt).R
      (fun v => (smRBits q v).length ≤ respCap)
      (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
        (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc q) (c.data.mem (FB + 1)))
      (fun bs v => bs = smRBits q v) :=
  smRSerCode_serNatOKPT hw0 FB o HB Hmax tS respCap hFB q htS hc

/-- **Closed `SerNatOKPT` for `sessGameCodecCode` on any non-prod `tyFlat` output type
(`.unit`, `.bool`)!** -/
theorem sessGameCodecCode_serNatOKPT_flat {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : ℕ} (hw0 : 0 < w) {FB tD tS : ℕ} (t : Ty (atomicSig ℓ Pt))
    (hNotProd : ∀ a b, t ≠ .prod a b) (hf : tyFlat t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ) (P : t.denote → Prop) (Extra : RAMCfg numRegs → Prop)
    (htS : ∀ v, P v →
      2 * (5 + (48 * ((t.bitCodec (tyFlat_noTbl t hf)).encode v).length +
        flatTimeConst t []) + 5) ≤ tS)
    (hc : BlockAt p o ((sessGameCodecCode ℓ Pt FB w hw0 tD tS).ser t o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      ((sessGameCodecCode ℓ Pt FB w hw0 tD tS).serLen t) HB Hmax tS t P Extra
      (fun bs v => bs = (t.bitCodec (tyFlat_noTbl t hf)).encode v) := by
  cases t with
  | prod a b => exact absurd rfl (hNotProd a b)
  | base _ | unit | bool | nat | opt _ | sum _ _ | list _ | tbl _ =>
      exact flatPtCodecCode_serNatOKPT (tD := tD) hw0 _ hf M p o HB Hmax P Extra htS hc

private theorem smQL_layK_eq_s1 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] :
    layK (sLayPt ℓ Pt (smQL ℓ Pt) (smQL_noTbl ℓ Pt)) = 1460 := by
  simp [smQL, sumL5, smQ0, smQ1, smQ23, sLayPt, aFramePt, Frame.size, layK]

private theorem smQ23_layK_eq_s1 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] :
    layK (sLayPt ℓ Pt (smQ23 ℓ Pt) ⟨trivial, trivial⟩) = 184 := by
  simp [smQ23, sLayPt, aFramePt, Frame.size, layK]

private theorem smQL_alloc_time_le_s1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (q : (SessG ℓ).Domain) :
    let L := sLayPt ℓ Pt (smQL ℓ Pt) (smQL_noTbl ℓ Pt)
    let hL := sLayPt_layW w (smQL ℓ Pt) (smQL_noTbl ℓ Pt)
    let v := smQLOfQ (Pt := Pt) q
    (ndes w (aEnc ℓ Pt) hw L hL).alloc v + (ndes w (aEnc ℓ Pt) hw L hL).time v ≤
      184 * (BitCodec.encode q).length + 24000 * ℓ + 800000 := by
  intro L hL v
  have henc : (layEnc (aEnc ℓ Pt) L v).length = (BitCodec.encode q).length := by rw [smQL_layEnc]
  rcases q with ((((⟨par, m, optR⟩ | ⟨par, m0, m1, optR⟩) | ⟨par, ct⟩) | ⟨par, ct⟩) | par)
  · have hcost := ndes_cost (enc := aEnc ℓ Pt) hw L hL v
    rw [smQL_layK_eq_s1, henc] at hcost
    have hlen : (BitCodec.encode (.inl (.inl (.inl (.inl (par, m, optR)))) :
        (SessG ℓ).Domain)).length ≤ 8 * ℓ + 520 := by
      have hm : (BitCodec.encode m).length = 8 * ℓ := vector_bv8_length (n := ℓ) m
      cases par <;> cases optR
      · change (false :: false :: false :: false :: false :: (BitCodec.encode m ++ [false])).length ≤ _
        simp [hm]
      · rename_i bv
        have hbv : (BitCodec.encode bv).length = 512 := encode_bitVec_length bv
        change (false :: false :: false :: false :: false ::
          (BitCodec.encode m ++ (true :: BitCodec.encode bv))).length ≤ _
        simp [hm, hbv]
      · change (false :: false :: false :: false :: true :: (BitCodec.encode m ++ [false])).length ≤ _
        simp [hm]
      · rename_i bv
        have hbv : (BitCodec.encode bv).length = 512 := encode_bitVec_length bv
        change (false :: false :: false :: false :: true ::
          (BitCodec.encode m ++ (true :: BitCodec.encode bv))).length ≤ _
        simp [hm, hbv]
    omega
  · have hcost := ndes_cost (enc := aEnc ℓ Pt) hw L hL v
    rw [smQL_layK_eq_s1, henc] at hcost
    have hlen : (BitCodec.encode (.inl (.inl (.inl (.inr (par, m0, m1, optR)))) :
        (SessG ℓ).Domain)).length ≤ 16 * ℓ + 520 := by
      have hm0 : (BitCodec.encode m0).length = 8 * ℓ := vector_bv8_length (n := ℓ) m0
      have hm1 : (BitCodec.encode m1).length = 8 * ℓ := vector_bv8_length (n := ℓ) m1
      cases par <;> cases optR
      · change (false :: false :: false :: true :: false ::
          (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ [false]))).length ≤ _
        simp [hm0, hm1]; omega
      · rename_i bv
        have hbv : (BitCodec.encode bv).length = 512 := encode_bitVec_length bv
        change (false :: false :: false :: true :: false ::
          (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ (true :: BitCodec.encode bv)))).length ≤ _
        simp [hm0, hm1, hbv]; omega
      · change (false :: false :: false :: true :: true ::
          (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ [false]))).length ≤ _
        simp [hm0, hm1]; omega
      · rename_i bv
        have hbv : (BitCodec.encode bv).length = 512 := encode_bitVec_length bv
        change (false :: false :: false :: true :: true ::
          (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ (true :: BitCodec.encode bv)))).length ≤ _
        simp [hm0, hm1, hbv]; omega
    omega
  · let L23 := sLayPt ℓ Pt (smQ23 ℓ Pt) ⟨trivial, trivial⟩
    let hL23 := sLayPt_layW w (smQ23 ℓ Pt) ⟨trivial, trivial⟩
    let q23 : (smQ23 ℓ Pt).denote := (partyToBool par, ct)
    have hstep : (ndes w (aEnc ℓ Pt) hw L hL).alloc v + (ndes w (aEnc ℓ Pt) hw L hL).time v =
        3 * 38 + ((ndes w (aEnc ℓ Pt) hw L23 hL23).alloc q23 +
          (ndes w (aEnc ℓ Pt) hw L23 hL23).time q23) := by
      dsimp only [L, L23, v, q23, smQLOfQ, smQL, sumL5, sLayPt, ndes, ndesSum, ndesSumAlloc,
        ndesSumTime]
      omega
    have hc23 := ndes_cost (enc := aEnc ℓ Pt) hw L23 hL23 q23
    rw [smQ23_layK_eq_s1] at hc23
    have hle23 : (layEnc (aEnc ℓ Pt) L23 q23).length + 3 =
        (BitCodec.encode (.inl (.inl (.inr (par, ct))) : (SessG ℓ).Domain)).length := by
      rw [sLayPt_layEnc (smQ23 ℓ Pt) ⟨trivial, trivial⟩ q23]
      cases par
      · change (false :: BitCodec.encode ct).length + 3 =
          (false :: false :: true :: false :: BitCodec.encode ct).length
        simp only [List.length_cons]
      · change (true :: BitCodec.encode ct).length + 3 =
          (false :: false :: true :: true :: BitCodec.encode ct).length
        simp only [List.length_cons]
    omega
  · let L23 := sLayPt ℓ Pt (smQ23 ℓ Pt) ⟨trivial, trivial⟩
    let hL23 := sLayPt_layW w (smQ23 ℓ Pt) ⟨trivial, trivial⟩
    let q23 : (smQ23 ℓ Pt).denote := (partyToBool par, ct)
    have hstep : (ndes w (aEnc ℓ Pt) hw L hL).alloc v + (ndes w (aEnc ℓ Pt) hw L hL).time v =
        2 * 38 + ((ndes w (aEnc ℓ Pt) hw L23 hL23).alloc q23 +
          (ndes w (aEnc ℓ Pt) hw L23 hL23).time q23) := by
      dsimp only [L, L23, v, q23, smQLOfQ, smQL, sumL5, sLayPt, ndes, ndesSum, ndesSumAlloc,
        ndesSumTime]
      omega
    have hc23 := ndes_cost (enc := aEnc ℓ Pt) hw L23 hL23 q23
    rw [smQ23_layK_eq_s1] at hc23
    have hle23 : (layEnc (aEnc ℓ Pt) L23 q23).length + 2 =
        (BitCodec.encode (.inl (.inr (par, ct)) : (SessG ℓ).Domain)).length := by
      rw [sLayPt_layEnc (smQ23 ℓ Pt) ⟨trivial, trivial⟩ q23]
      cases par
      · change (false :: BitCodec.encode ct).length + 2 =
          (false :: true :: false :: BitCodec.encode ct).length
        simp only [List.length_cons]
      · change (true :: BitCodec.encode ct).length + 2 =
          (false :: true :: true :: BitCodec.encode ct).length
        simp only [List.length_cons]
    omega
  · have hcost := ndes_cost (enc := aEnc ℓ Pt) hw L hL v
    rw [smQL_layK_eq_s1, henc] at hcost
    have hlen : (BitCodec.encode (.inr par : (SessG ℓ).Domain)).length = 2 := by
      cases par <;> rfl
    rw [hlen] at hcost ⊢
    omega

private theorem htSharp_le_s1 {ℓ w T m : ℕ}
    (hT : 186 * m + 25000 * ℓ + w + 850000 ≤ T) :
    3 + (((1 + (185 * m + 24000 * ℓ + w + 800020)) + 26 + 26) + 26) ≤ T :=
  calc 3 + (((1 + (185 * m + 24000 * ℓ + w + 800020)) + 26 + 26) + 26)
      = 185 * m + 24000 * ℓ + w + 800102 := by ring
    _ ≤ 186 * m + 25000 * ℓ + w + 850000 := by linarith
    _ ≤ T := hT

/-- **Sharp closed `DesOKT` for `smQDesCode`** (`186 * bs.length + 25000 * ℓ + w + 850000 ≤ T`,
matching `spkSessTD ℓ n`)! -/
theorem smQDesCode_desOKT_sharp {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : ℕ} (hw0 : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : ℕ) (In : List Bool → (e2eSessionCodec ℓ Pt).Q.denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ q : (SessG ℓ).Domain,
      bs = BitCodec.encode q ∧
      vR = (e2eSessionCodec ℓ Pt).qenc q ∧
      Fits w bs.length ∧
      186 * bs.length + 25000 * ℓ + w + 850000 ≤ T)
    (hT3 : 3 ≤ T)
    (hc : BlockAt p o (smQDesCode ℓ Pt w hw0 o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o (smQDesLen ℓ Pt w hw0) HB T
      (e2eSessionCodec ℓ Pt).Q In := by
  set lD := sLayPtDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (smQL ℓ Pt) (smQL_noTbl ℓ Pt)
  obtain ⟨hpro, hrest1⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  obtain ⟨h0, hrest2⟩ := blockAt_app hrest1 (rfl : ([RAMInstr.const regQ 0]).length = 1)
  rw [show o + desPrologue.length + ([RAMInstr.const regQ 0]).length = o + 4 by
    simp [desPrologue]] at hrest2
  obtain ⟨hdes, haAll⟩ := blockAt_app hrest2
    (sLayPtDesCode_length w hw0 (smQL ℓ Pt) (smQL_noTbl ℓ Pt) (o + 4))
  obtain ⟨ha1, ha23⟩ := blockAt_app haAll (assocSumCode_length _)
  obtain ⟨ha2, ha3⟩ := blockAt_app ha23 (assocSumCode_length _)
  let tSharp : ℕ → ℕ := fun m => 185 * m + 24000 * ℓ + w + 800020
  let In0 : List Bool → (smQL ℓ Pt).denote → Prop := fun bs v =>
    ∃ q : (SessG ℓ).Domain,
      bs = BitCodec.encode q ∧ v = smQLOfQ (Pt := Pt) q ∧ Fits w bs.length
  have hFOKNT : DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p (o + 4) lD HB regC regQ regT regX
      (· = regSt) (smQL ℓ Pt) tSharp In0 :=
    ndes_desFOKNT (sLayPt ℓ Pt (smQL ℓ Pt) (smQL_noTbl ℓ Pt))
      (sLayPt_layW w (smQL ℓ Pt) (smQL_noTbl ℓ Pt)) hw0 M p (o + 4) HB regC regQ regT regX
      (· = regSt) tSharp In0 nwRegs_regC_regQ regX_ne_regHp keep_regSt
      (fun bs v ⟨q, hbs, hv, hfit⟩ => by
        subst hv
        have hcost := smQL_alloc_time_le_s1 (Pt := Pt) hw0 q
        have hlay_q := smQL_layEnc (Pt := Pt) q
        refine ⟨hbs.trans hlay_q.symm,
          sLayPt_layOK hPt (smQL ℓ Pt) (smQL_noTbl ℓ Pt) rfl _,
          valFitsW_of_layNoNatTag (sLayPt ℓ Pt (smQL ℓ Pt) (smQL_noTbl ℓ Pt)) rfl _
            ((hbs.trans hlay_q.symm) ▸ hfit), ?_⟩
        dsimp only [tSharp]
        rw [hbs]; omega)
      hdes
  have hF0 := desFOKT_of_constZero_desFOKNT hw0 (by simpa [desPrologue] using h0) hFOKNT
    (by decide)
  let In1 : List Bool → _ → Prop := fun bs v1 => ∃ v0, In0 bs v0 ∧ assocSumVal v0 = v1
  let In2 : List Bool → _ → Prop := fun bs v2 => ∃ v1, In1 bs v1 ∧ assocSumVal v1 = v2
  have hF1 := desFOKT_assocSum (spec := spec) hw0 (In' := In1) (by omega) rfl hF0 ha1
    (fun _ _ h => h)
  have hF2 := desFOKT_assocSum (spec := spec) hw0 (In' := In2) (by omega) rfl hF1 ha2
    (fun _ _ h => h)
  have hF3 := desFOKT_assocSum (spec := spec) hw0 (len' := 1 + lD + 78) (In' := In)
    (by omega) (by omega) hF2 ha3
    (fun bs vR hvR => by
      obtain ⟨q, hbs, rfl, hfit, -⟩ := hIn bs vR hvR
      refine ⟨assocSumVal (assocSumVal (smQLOfQ (Pt := Pt) q)),
        ⟨assocSumVal (smQLOfQ (Pt := Pt) q), ⟨smQLOfQ (Pt := Pt) q, ⟨q, hbs, rfl, hfit⟩, rfl⟩,
          rfl⟩, ?_⟩
      have hassoc : assocSumVal (assocSumVal (assocSumVal (smQLOfQ (Pt := Pt) q))) =
          assoc5Val (smQLOfQ (Pt := Pt) q) := by
        rcases q with ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _) <;> rfl
      rw [hassoc, assoc5Val_smQLOfQ])
  have hDOKT := desOKT_of_desFOKT (T := T) hpro hF3 rfl hT3
    (fun bs vR hvR => by
      obtain ⟨_, -, -, -, hT⟩ := hIn bs vR hvR
      exact htSharp_le_s1 hT)
  simpa only [smQDesLen, show 3 + (1 + lD + 78) = 4 + lD + 78 by omega] using hDOKT

/-- **Sharp closed `DesOKT` for `sessGameCodecCode` on `(e2eSessionCodec ℓ Pt).Q`!** -/
theorem sessGameCodecCode_desOKT_step_sharp {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : ℕ} (hw0 : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {FB tD tS : ℕ} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB : ℕ) (In : List Bool → (e2eSessionCodec ℓ Pt).Q.denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ q : (SessG ℓ).Domain,
      bs = BitCodec.encode q ∧
      vR = (e2eSessionCodec ℓ Pt).qenc q ∧
      Fits w bs.length ∧
      186 * bs.length + 25000 * ℓ + w + 850000 ≤ tD)
    (hT3 : 3 ≤ tD)
    (hc : BlockAt p o ((sessGameCodecCode ℓ Pt FB w hw0 tD tS).des (e2eSessionCodec ℓ Pt).Q o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      ((sessGameCodecCode ℓ Pt FB w hw0 tD tS).desLen (e2eSessionCodec ℓ Pt).Q)
      HB tD (e2eSessionCodec ℓ Pt).Q In :=
  smQDesCode_desOKT_sharp hw0 hPt M p o HB tD In hIn hT3 hc

/-- **Closed `HB₀ = 0` `SerNatOKPT` for `smRSerCode`** (matching `nativeRC_handle_touched_lt`
directly)! -/
theorem smRSerCode_serNatOKPT_zero {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw0 : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs}
    (FB o HB Hmax tS respCap : ℕ) (hFB : FB + 1 < HB)
    (q : (SessG ℓ).Domain)
    (htS : 70 + 2 * (5 + (48 * respCap + smRMaxFlatConst ℓ Pt) + 5) ≤ tS)
    (hc : BlockAt p o (smRSerCode ℓ Pt FB w o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o (smRSerLen ℓ Pt w) 0 Hmax tS
      (smRT (ℓ := ℓ) (Pt := Pt) GhostStT)
      (fun v => (smRBits q v).length ≤ respCap)
      (fun c => HB ≤ c.data.regs regHp ∧ Repr w (aEnc ℓ Pt) 0 (c.data.regs regHp) c.data.mem
        (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc q) (c.data.mem (FB + 1)))
      (fun bs v => bs = smRBits q v) := by
  obtain ⟨hld, hbody⟩ := blockAt_app hc
    (rfl : ([RAMInstr.const rD (FB + 1), .load rR rD]).length = 2)
  dsimp only [List.length_cons, List.length_nil] at hbody
  have hc0 : flatTimeConst (Ty.opt (B 32) (S := atomicSig ℓ Pt)) [] ≤ smRMaxFlatConst ℓ Pt :=
    Nat.le_max_left _ _
  have hc1 : flatTimeConst (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) [] ≤ smRMaxFlatConst ℓ Pt :=
    le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hc2 : flatTimeConst (Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))) [] ≤ smRMaxFlatConst ℓ Pt :=
    le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have l4 := serSumStepCode_length (smRArm1Code ℓ Pt w) (smRArm2Code ℓ Pt w)
    (smRArm1Len ℓ Pt w) (smRArm2Len ℓ Pt w) (smRArm1Code_length ℓ Pt w) (smRArm2Code_length ℓ Pt w)
  have l3 := serSumStepCode_length (smRArm1Code ℓ Pt w) _
    (smRArm1Len ℓ Pt w) _ (smRArm1Code_length ℓ Pt w) l4
  have l2 := serSumStepCode_length (smRArm0Code ℓ Pt w) _
    (smRArm0Len ℓ Pt w) _ (smRArm0Code_length ℓ Pt w) l3
  have hBodyOK : SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p (o + 2) (smRBodyLen ℓ Pt w)
      0 Hmax (tS - 4) (smRT (ℓ := ℓ) (Pt := Pt) GhostStT)
      (fun v => (smRBits q v).length ≤ respCap)
      (fun c => Repr w (aEnc ℓ Pt) 0 (c.data.regs regHp) c.data.mem
        (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc q) (c.data.regs rR))
      (fun bs v => bs = smRBits q v) := by
    rcases q with ((((⟨p0, m0, r0⟩ | ⟨p0, m0, m1, r0⟩) | ⟨p0, c0⟩) | ⟨p0, c0⟩) | p0)
    · exact serSumStep_inl_t hw0 _ (smRArm0Code_length ℓ Pt w) l2 (by omega) hbody fun hA =>
        smRArm0_serNatOKPT hw0 (by omega) (fun v hv => by dsimp [smRBits] at hv; omega) hA
    · exact serSumStep_inr_t hw0 _ (smRArm0Code_length ℓ Pt w) l2 (by omega) hbody fun hB1 =>
        serSumStep_inl_t hw0 _ (smRArm0Code_length ℓ Pt w) l3 (by omega) hB1 fun hA =>
          smRArm0_serNatOKPT hw0 (by omega) (fun v hv => by dsimp [smRBits] at hv; omega) hA
    · exact serSumStep_inr_t hw0 _ (smRArm0Code_length ℓ Pt w) l2 (by omega) hbody fun hB1 =>
        serSumStep_inr_t hw0 _ (smRArm0Code_length ℓ Pt w) l3 (by omega) hB1 fun hB2 =>
          serSumStep_inl_t hw0 _ (smRArm1Code_length ℓ Pt w) l4 (by omega) hB2 fun hA =>
            smRArm1_serNatOKPT hw0 (by omega) (fun v hv => by dsimp [smRBits] at hv; omega) hA
    · exact serSumStep_inr_t hw0 _ (smRArm0Code_length ℓ Pt w) l2 (by omega) hbody fun hB1 =>
        serSumStep_inr_t hw0 _ (smRArm0Code_length ℓ Pt w) l3 (by omega) hB1 fun hB2 =>
          serSumStep_inr_t hw0 _ (smRArm1Code_length ℓ Pt w) l4 (by omega) hB2 fun hB3 =>
            serSumStep_inl_t hw0 _ (smRArm1Code_length ℓ Pt w) (smRArm2Code_length ℓ Pt w)
              (by omega) hB3 fun hA =>
              smRArm1_serNatOKPT hw0 (by omega) (fun v hv => by dsimp [smRBits] at hv; omega) hA
    · exact serSumStep_inr_t hw0 _ (smRArm0Code_length ℓ Pt w) l2 (by omega) hbody fun hB1 =>
        serSumStep_inr_t hw0 _ (smRArm0Code_length ℓ Pt w) l3 (by omega) hB1 fun hB2 =>
          serSumStep_inr_t hw0 _ (smRArm1Code_length ℓ Pt w) l4 (by omega) hB2 fun hB3 =>
            serSumStep_inr_t hw0 _ (smRArm1Code_length ℓ Pt w) (smRArm2Code_length ℓ Pt w)
              (by omega) hB3 fun hB4 =>
              smRArm2_serNatOKPT hw0 (by omega) (fun v hv => by dsimp [smRBits] at hv; omega) hB4
  obtain ⟨tS', hw', hsum, hBodySpec, hBodyTch⟩ := hBodyOK
  refine ⟨2 + tS', hw', by omega, fun v hvP => ?_, fun v hvP => ?_⟩
  · obtain ⟨gB, hgB⟩ := hBodySpec v hvP
    have hLdD := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.const rD (FB + 1), .load rR rD] o hld) (rfl : _ = 2)).mono'
      (Pre' := SerNatPre w (aEnc ℓ Pt) 0 Hmax tS (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) v
        (fun c => HB ≤ c.data.regs regHp ∧ Repr w (aEnc ℓ Pt) 0 (c.data.regs regHp) c.data.mem
          (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc q) (c.data.mem (FB + 1))))
      (Q' := fun c c' => c' = execs [.const rD (FB + 1), .load rR rD] c) (t' := 2)
      (fun c ⟨_, _, _, _, hHm, hFit, hHB, _⟩ => by
        have hfFB : Fits w (FB + 1) := fits_mono (by omega) hFit
        simp [SafeAll, Safe, hfFB])
      (fun _ _ _ _ => rfl) le_rfl
    have hSeq := det_seq hLdD (det_of hgB)
      (fun c _ ⟨hR, hOut, hC, _, hHm, hFit, _, hRq⟩ rfl =>
        ⟨by simpa [exec, RAMData.set, regHp, regX, rD, rR] using hR,
         by simpa [exec, RAMData.set, regOut, regHp, rD, rR] using hOut,
         by simpa [exec, RAMData.set, regC, regHp, rD, rR] using hC,
         Nat.zero_le _,
         by simpa [exec, RAMData.set, regHp, rD, rR] using hHm,
         fits_mono (by omega) hFit,
         by simpa [exec, RAMData.set, regHp, rD, rR] using hRq⟩)
    refine ⟨_, hSeq.mono (fun _ h => h) ?_ le_rfl⟩
    rintro c c'' _ ⟨hpc'', rfl, -, ⟨oOut, oFit, oWords, oHp, oFp, oSt, oMem⟩, oRegOut⟩
    refine ⟨hpc'', ⟨oOut, oFit, oWords, ?_, ?_, ?_, fun a ha => ?_⟩, ?_⟩
    · simpa [exec, RAMData.set, regHp, rD, rR] using oHp
    · simpa [exec, RAMData.set, regFp, rD, rR] using oFp
    · simpa [exec, RAMData.set, regSt, rD, rR] using oSt
    · exact oMem a (by simpa [exec, RAMData.set, regHp, rD, rR] using ha)
    · simpa [exec, RAMData.set, regOut, rD, rR] using oRegOut
  · obtain ⟨gB, hgB⟩ := hBodySpec v hvP
    have hBBT := DetBT.of_detB_blockTouched (det_of hgB) (hBodyTch v hvP)
    have hLdBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.const rD (FB + 1), .load rR rD] o
      (Pre := SerNatPre w (aEnc ℓ Pt) 0 Hmax tS (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) v
        (fun c => HB ≤ c.data.regs regHp ∧ Repr w (aEnc ℓ Pt) 0 (c.data.regs regHp) c.data.mem
          (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc q) (c.data.mem (FB + 1))))
      (B := fun c => c.data.regs regHp + tS) hld
      (fun c ⟨_, _, _, _, hHm, hFit, hHB, _⟩ => by
        have hfFB : Fits w (FB + 1) := fits_mono (by omega) hFit
        simp [SafeAll, Safe, hfFB])
      (fun c ⟨_, _, _, _, _, _, hHB, _⟩ => by
        simp only [regHp] at hHB
        simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, regHp]
        omega)) (rfl : _ = 2)
    have hSeqBT := detBT_seq hLdBT hBBT
      (fun c _ ⟨hR, hOut, hC, _, hHm, hFit, _, hRq⟩ _ =>
        ⟨by simpa [exec, RAMData.set, regHp, regX, rD, rR] using hR,
         by simpa [exec, RAMData.set, regOut, regHp, rD, rR] using hOut,
         by simpa [exec, RAMData.set, regC, regHp, rD, rR] using hC,
         Nat.zero_le _,
         by simpa [exec, RAMData.set, regHp, rD, rR] using hHm,
         fits_mono (by omega) hFit,
         by simpa [exec, RAMData.set, regHp, rD, rR] using hRq⟩)
      (fun _ _ _ => le_rfl)
      (fun _ _ _ _ => by simp [exec, RAMData.set, regHp, rD, rR])
    exact (DetBT.len_eq hSeqBT rfl).toBlockTouched

/-- **Closed `HB₀ = 0` `SerNatOKPT` for `sessGameCodecCode` on `(e2eSessionCodec ℓ Pt).R`!** -/
theorem sessGameCodecCode_serNatOKPT_step_zero {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : ℕ} (hw0 : 0 < w) {FB tD tS : ℕ} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax respCap : ℕ) (hFB : FB + 1 < HB)
    (q : (SessG ℓ).Domain)
    (htS : 70 + 2 * (5 + (48 * respCap + smRMaxFlatConst ℓ Pt) + 5) ≤ tS)
    (hc : BlockAt p o ((sessGameCodecCode ℓ Pt FB w hw0 tD tS).ser (e2eSessionCodec ℓ Pt).R o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      ((sessGameCodecCode ℓ Pt FB w hw0 tD tS).serLen (e2eSessionCodec ℓ Pt).R)
      0 Hmax tS (e2eSessionCodec ℓ Pt).R
      (fun v => (smRBits q v).length ≤ respCap)
      (fun c => HB ≤ c.data.regs regHp ∧ Repr w (aEnc ℓ Pt) 0 (c.data.regs regHp) c.data.mem
        (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc q) (c.data.mem (FB + 1)))
      (fun bs v => bs = smRBits q v) :=
  smRSerCode_serNatOKPT_zero hw0 FB o HB Hmax tS respCap hFB q htS hc

/-! ### 1.3 Concrete Slice `s1` `< B` Touched & `RAMPhaseHaltsStepAt` Closers (0 Open Touched/Codec Hypotheses!) -/

theorem spkPureRest_cod_le_cap (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (y : (BV256 (ℓ := ℓ) (Pt := Pt)).denote) :
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (BV256 (ℓ := ℓ) (Pt := Pt)) trivial) y).length ≤
      spkLeakUCap := by
  have h1 : layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (BV256 (ℓ := ℓ) (Pt := Pt)) trivial) y =
      BitCodec.encode y :=
    (sLayPt_layEnc_eq_sLay (BV256 (ℓ := ℓ) (Pt := Pt)) trivial y).trans
      (sLay_layEnc (BV256 (ℓ := ℓ) (Pt := Pt)) trivial y)
  exact (congrArg List.length h1).le.trans (by rw [encode_bitVec_length]; unfold spkLeakUCap; decide)

/-- **Unconditional `ExtOKCHaltOn` (`B = 35`, zero `hPA` premise!) for `spkPureRestQueryCode` at
`spkLeakUCap`** (`|layEnc BV256 y| = 256 ≤ spkLeakUCap` holds for every `y : BitVec 256`). -/
theorem spkPureRestExtCodeC_extOKCHaltOn_uncond (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw0 : 0 < w) (hw64 : 64 ≤ w) (M : RAMMacros)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (P : ∀ q : (wireSpec (reSampI (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt)))
      (sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0))).Domain, (wireSpec _).Range q → Prop) :
    let f := sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let wb := sessRestReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := wb.domCodec
    letI := wb.pairCodec
    let J_rs := reSampI (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) f
    ExtOKCHaltOn P (fun g => g = .inl (.inr (.inr ()))) w M (aEnc ℓ Pt)
      (fun g' _ y =>
        (layEnc (aEnc ℓ Pt)
          (sLayPt ℓ Pt (J_rs.cod g')
            (adm_noTbl (J_rs.cod g') (sessRest_ptPrf_adm ℓ Pt C K Dh encPt encT decT lam w hw0 g')))
          y).length ≤ spkLeakUCap)
      35 E
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 spkLeakUCap)
        concreteCompMapCfmCode)) := by
  have hCapFit : Fits w spkLeakUCap :=
    (show 2 ^ 25 + 2 ^ 20 < 2 ^ 64 by decide).trans_le (Nat.pow_le_pow_right (by decide) hw64)
  exact spkPureRestExtCodeC_extOKCHaltOn_closed ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hw64
    hCapFit M E P (fun _ y _ => spkPureRest_cod_le_cap ℓ Pt y)

theorem desSerOK_nativeRC_init {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (hw0 : 0 < w) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀)
    (FB HB dst xI xS xF Δ qFuel tB : ℕ)
    (hlB : (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5)).length = compLen E EC R.init)
    (InD : List Bool → rIn.denote → Prop) (dec : List Bool → aIn.denote)
    (Out : List Bool → aIn.denote → Prop)
    (hWH : Fits w (Hmax HB Δ qFuel + cc.tS)) (hL : LayoutOK FB HB dst (compReq E EC R.init))
    (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init) 1 (cc.desLen rIn)
      HB cc.tD rIn InD)
    (hser : SerNatOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init)
      (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (cc.serLen aIn) HB (Hmax HB Δ qFuel)
      cc.tS aIn (fun _ => True) (fun _ => True) Out)
    (hgA : ∀ bs r, Out bs r → dec bs = r)
    (bs : List Bool) (x : rIn.denote) (hin : InOK w HB bs) (hx : InD bs x) :
    DesSerOK I w M enc (nativeRC E EC R cc FB HB dst xI xS xF).init
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init)
      (compLen E EC R.init) tB (RAMSnapshot.empty numRegs) bs (.prod aIn R.σ) (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : aIn.denote × R.σ.denote) =>
        dec p.1 = z.1 ∧ InvN w enc HB Δ qFuel R.σ qFuel p.2 z.2) := by
  have hPinit : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init =
      phaseProg (initPCN cc FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn)
        (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5)) := by
    dsimp only [compilePhase, nativeRC, initPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.init [1] dst) ?_)
    simp [cc.des_length, stStoreCode]; omega
  rw [hPinit] at hDes hser ⊢
  dsimp only [nativeRC]
  exact desSerOK_initN w hw0 M enc cc FB HB dst _ Δ qFuel xI _ tB (σ := R.σ) _ hlB InD dec Out
    hWH hL hΔ hDes hser hgA bs x hin hx

theorem desSerOKG_nativeRC_handle {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀)
    (FB HB dst xI xS xF Δ qFuel tB : ℕ)
    (hlB : (compileComp w E EC R.handle [0, 1] dst (cc.desLen Cd.Q + 5)).length =
      compLen E EC R.handle)
    (InD : List Bool → Cd.Q.denote → Prop) {β : Type} (rd : Cd.R.denote → β) (dec : List Bool → β)
    (P_out : Cd.R.denote → Prop) (Out : List Bool → Cd.R.denote → Prop)
    (hWH : Fits w (Hmax HB Δ qFuel + cc.tS)) (hL : LayoutOK FB HB dst (compReq E EC R.handle))
    (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle) 0
      (cc.desLen Cd.Q) HB cc.tD Cd.Q InD)
    (n : ℕ) (hn : n < qFuel) (snap : RAMSnapshot numRegs) (s : R.σ.denote)
    (hinv : InvN w enc HB Δ qFuel R.σ (n + 1) snap s)
    (bs : List Bool) (q : Cd.Q.denote) (hin : InOK w HB bs) (hq : InD bs q)
    (hPout : ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons q .nil))), P_out v.1)
    (hser : SerNatOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle)
      (cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2) (cc.serLen Cd.R) HB (Hmax HB Δ qFuel)
      cc.tS Cd.R P_out
      (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem Cd.Q q (c.data.mem (FB + 1))) Out)
    (hOut : ∀ bs' v, v ∈ gsupp I A (wireEval R.handle (.cons s (.cons q .nil))) →
      Out bs' v.1 → dec bs' = rd v.1) :
    DesSerOKG I w M enc A (nativeRC E EC R cc FB HB dst xI xS xF).step
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle)
      (compLen E EC R.handle) tB snap bs R.handle (.cons s (.cons q .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
        dec p.1 = rd v.1 ∧ InvN w enc HB Δ qFuel R.σ n p.2 v.2) := by
  have hPstep : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle =
      phaseProg (handlePCN cc FB dst (compReq E EC R.handle) xS (compLen E EC R.handle) Cd.Q Cd.R)
        (compileComp w E EC R.handle [0, 1] dst (cc.desLen Cd.Q + 5)) := by
    dsimp only [compilePhase, nativeRC, handlePCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.handle [0, 1] dst) ?_)
    simp [cc.des_length, stStoreCode]
  rw [hPstep] at hDes hser ⊢
  dsimp only [nativeRC]
  exact desSerOKG_handleN w M enc A cc FB HB dst _ Δ qFuel xS _ tB R.handle _ hlB InD rd dec P_out
    Out hWH hL hΔ hDes n hn snap s hinv bs q hin hq hPout hser hOut

theorem desSerOKG_nativeRC_finish {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀)
    (FB HB dst xI xS xF Δ qFuel tB : ℕ)
    (hlB : (compileComp w E EC R.finish [0, 1] dst (cc.desLen aOut + 5)).length =
      compLen E EC R.finish)
    (InD : List Bool → aOut.denote → Prop) (dec : List Bool → out.denote)
    (P_out : out.denote → Prop) (Out : List Bool → out.denote → Prop)
    (hWH : Fits w (Hmax HB Δ qFuel + cc.tS)) (hL : LayoutOK FB HB dst (compReq E EC R.finish))
    (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish) 0
      (cc.desLen aOut) HB cc.tD aOut InD)
    (n : ℕ) (hn : n ≤ qFuel) (snap : RAMSnapshot numRegs) (s : R.σ.denote)
    (hinv : InvN w enc HB Δ qFuel R.σ n snap s)
    (bs : List Bool) (b : aOut.denote) (hin : InOK w HB bs) (hb : InD bs b)
    (hPout : ∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))), P_out v)
    (hser : SerNatOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish)
      (cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2) (cc.serLen out) HB (Hmax HB Δ qFuel)
      cc.tS out P_out (fun _ => True) Out)
    (hOut : ∀ bs' v, v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))) →
      Out bs' v → dec bs' = v) :
    DesSerOKG I w M enc A (nativeRC E EC R cc FB HB dst xI xS xF).fin
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish)
      (compLen E EC R.finish) tB snap bs R.finish (.cons s (.cons b .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => dec p.1 = o) := by
  have hPfin : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish =
      phaseProg (finishPCN cc FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut out)
        (compileComp w E EC R.finish [0, 1] dst (cc.desLen aOut + 5)) := by
    dsimp only [compilePhase, nativeRC, finishPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.finish [0, 1] dst) ?_)
    simp [cc.des_length, stStoreCode]
  rw [hPfin] at hDes hser ⊢
  dsimp only [nativeRC]
  exact desSerOKG_finishN w M enc A cc FB HB dst _ Δ qFuel xF _ tB R.finish _ hlB InD dec P_out Out
    hWH hL hΔ hDes n hn snap s hinv bs b hin hb hPout hser hOut

theorem spkSess_lay_ok_s1 {r sz sz0 n : ℕ}
    (hr : r ≤ 1024 * sz) (hsz : sz ≤ sz0) (hsz0 : 516 + 1024 * sz0 ≤ spkSessHB n) :
    LayoutOK spkSessFB (spkSessHB n) spkSessDst r :=
  ⟨by unfold spkSessDst; decide, by unfold spkSessHB; linarith, by
    unfold spkSessFB spkSessDst; linarith⟩

theorem spkSess_tD_ge3_s1 (ℓ n : ℕ) : 3 ≤ spkSessTD ℓ n := by
  unfold spkSessTD; linarith

theorem spkSess_q_tD_le_s1 {ℓ w n m : ℕ} (hm : m ≤ n) (hw : w ≤ 192) :
    186 * m + 25000 * ℓ + w + 850000 ≤ spkSessTD ℓ n := by
  unfold spkSessTD; linarith

theorem spkSess_bool_tD_le_s1 (Pt : Type) [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw : w ≤ 192) :
    4 + ndesTD (sLayPt ℓ Pt .bool trivial) w 1 ≤ spkSessTD ℓ n := by
  dsimp only [ndesTD, layK, sLayPt, spkSessTD]; linarith

theorem queriesIn_true_s1 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t), QueriesIn (fun _ : I.Tag => True) cm
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => trivial
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_true_s1 c, queriesIn_true_s1 k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_true_s1 b

end SliceS1SpqrAndCodecs

end Computational.Proofs.WordRAM.Session.SessionTouchedSlicesS1Codecs
