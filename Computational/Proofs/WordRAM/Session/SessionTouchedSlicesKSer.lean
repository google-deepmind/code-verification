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
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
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

/-!
# SessionTouchedSlicesKSer — shared touched combinators and KSerIT serializers

**Not trusted.** Split sub-module of `SessionTouchedSlices` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer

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
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG PhaseOKG RedGenOK1 compQFit
  compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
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
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_q_where_halts_queries
  phaseOKG_where_halts_queries phaseOK_where_halts_queries shortAnsAt_wireIso_iff
  supportWhere_wireIso_subset touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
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
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunPhase_transport)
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
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (Inv1SessT Inv2SessT InvPSessT InvSessT codeQueryN_haltTouched_cap compileComp_fsEMF97_okHT compileComp_sessPureExtCode_ok35HT compileComp_sessSpqrExtCode_ok35HT compileExpr_fsEMF0_okT compileExpr_fsEMF97_okT fsAdvSampCode_ok35HT fsCoinSampCode_ok35HT nativeQueryPrimOKNPt_cap_HT nativeRC2_cd_touched_lt nativeRC2_fin_touched_lt nativeRC2_init_touched_lt nativeRC2_post_touched_lt nativeRC2_pre_touched_lt nativeRC2_res_touched_lt nativeRC_finish_touched_lt nativeRC_handle_touched_lt nativeRC_init_touched_lt ramPhaseHaltsStepAt_mono_post_sess sLayPt_phaseDesOKT_of_fits sessAtomicSampCodeR_ok35HT sessBasePtPrfQueryCode_okOnHT sessSpqrExtCode_genOKT_35 sessionBankSize sessionTouched_witness_regimeA_w64 shortAnsNonemptyAt_ptPrf shortAnsNonemptyAt_sessGA shortAnsNonemptyAt_sessPrim spqrStateSplitInline97)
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

/-! ## §0. Shared Touched Combinators (`detBT_loop_sum`, `assocSum_blockTouched`, `desFOKT_assocSum`) -/

section SharedCombinators

theorem detBT_straightN {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {M : RAMMacros} {p : RAMProgram r}
    (is : List (RAMInstr r)) (o n : ℕ) {Pre : RAMCfg r → Prop}
    {B : RAMCfg r → ℕ} (hb : BlockAt p o is)
    (hsafe : ∀ c, Pre c → SafeAll w is c)
    (htch : ∀ c, Pre c → InstrsTouchedBelow (B c) is c)
    (hl : is.length = n) :
    DetBT (spec := spec) w M p o n Pre (execs is) (fun _ _ => True) n B :=
  hl ▸ detBT_straight (spec := spec) (w := w) (M := M) (p := p) is o hb hsafe htch

/-- **Variable-time counted loop with constant ceiling `B₀`** (`OuterDFNativeKitSpqr.det_loop_sum`
upgraded to `DetBT`). -/
theorem detBT_loop_sum {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {M : RAMMacros} {p : RAMProgram r} {o lb : ℕ}
    (cnd : RAMCond r) (Inv : ℕ → RAMCfg r → Prop) (B₀ : ℕ)
    {gB : ℕ → RAMCfg r → RAMCfg r} {tB : ℕ → ℕ}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, DetBT (spec := spec) w M p (o + 1) lb (Inv (k + 1)) (gB k)
      (fun _ c' => Inv k c') (tB k) (fun _ => B₀))
    (K : ℕ) :
    DetBT (spec := spec) w M p o (lb + 2) (Inv K) (loopGSum o (o + lb + 2) gB K)
      (fun _ c' => Inv 0 c') (loopTSum tB K) (fun _ => B₀) := by
  have hEx : ∃ g, DetBT (spec := spec) w M p o (lb + 2) (Inv K) g
      (fun _ c' => Inv 0 c') (loopTSum tB K) (fun _ => B₀) := by
    refine detBT_point (Inv K) (fun _ c' => Inv 0 c') (fun _ => B₀) (fun c0 _ hc0 => ?_)
    let InvT : ℕ → RAMCfg r → Prop := fun k c => Inv k c ∧ TouchedBelow B₀ c0 c
    have hL := det_loop_sum (spec := spec) (w := w) (M := M) (p := p) (o := o) (lb := lb)
      cnd InvT (gB := gB) (tB := tB) hbr hj
      (fun k c pc' h => ⟨hInv k c pc' h.1, TouchedBelow.goto_right.2 h.2⟩)
      (fun c hpc h => hcnd0 c hpc h.1)
      (fun k c hpc h => hcndS k c hpc h.1)
      (fun k => (hB k).mono' (fun _ h => h.1)
        (fun _ _ h ⟨hi, htb⟩ => ⟨hi, h.2.trans htb⟩) le_rfl) K
    exact ⟨_, hL.mono' (fun c e => by subst e; exact ⟨hc0, TouchedBelow.refl B₀ c⟩)
      (fun c _ e ⟨hi0, htb⟩ => by subst e; exact ⟨fun _ => hi0, htb⟩) le_rfl⟩
  obtain ⟨_, hEx'⟩ := hEx
  exact DetBT.of_detB_blockTouched
    (det_loop_sum cnd Inv hbr hj hInv hcnd0 hcndS (fun k => (hB k).toDetB) K)
    hEx'.toBlockTouched

/-- **`assocSumCode o` exits with all newly touched words strictly `< c.data.regs regHp + 4`.** -/
theorem assocSum_blockExitsTouched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} (o hb : ℕ) (A B C : Ty S)
    (v : (Ty.sum (.sum A B) C).denote) (hc : BlockAt p o (assocSumCode o)) :
    BlockExitsTouched (spec := spec) w M p o 26
      (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum (.sum A B) C) v
          (c.data.regs regX) ∧
        0 < hb ∧ hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + 4))
      (fun c => c.data.regs regHp + 4) := by
  obtain ⟨hpre, hite⟩ := blockAt_app hc
    (rfl : ([RAMInstr.const rONE 1, .const rZ 0, .load rT regX]).length = 3)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have h1fit : Fits w 1 := fits_one hw
  have h0fit : Fits w 0 := fits_of_le_w (Nat.zero_le w)
  have hEx : ∃ g, DetBT (spec := spec) w M p o 26
      (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum (.sum A B) C) v
          (c.data.regs regX) ∧
        0 < hb ∧ hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + 4))
      g (fun _ _ => True) 26 (fun c => c.data.regs regHp + 4) := by
    rcases v with (va | vb) | vc
    · refine detBT_point _ _ _ (fun c0 _ ⟨hR0, _, _, hF⟩ => ?_)
      set B₀ := c0.data.regs regHp + 4 with hB₀
      have hxlt0 : c0.data.regs regX < B₀ := by have := hR0.2.2.1; simp only [hB₀]; omega
      have hP := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.const rONE 1, .const rZ 0, .load rT regX] o 3
        (Pre := fun c => c.data = c0.data) (B := fun _ => B₀) hpre
        (fun _ _ => by simp [SafeAll, Safe, h1fit, h0fit])
        (fun c ec => by
          simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, ec]
          exact hxlt0) rfl
      have hELen : assocSumInrArm.length = 5 := rfl
      rw [hELen] at hT
      obtain ⟨hIpre, hIite⟩ := blockAt_app hT
        (rfl : ([RAMInstr.bin .add rD regX rONE, .load regX rD, .load rT regX]).length = 3)
      obtain ⟨hIbr, hIj, _, hIT⟩ := iteC_parts hIite
      have hsub := hR0.2.2.2.2
      have htag0 : c0.data.mem (c0.data.regs regX) = 0 := hR0.2.2.2.1
      have htagA : c0.data.mem (c0.data.mem (c0.data.regs regX + 1)) = 0 := hsub.2.2.2.1
      have hx1lt : c0.data.regs regX + 1 < B₀ := by have := hR0.2.2.1; simp only [hB₀]; omega
      have hylt : c0.data.mem (c0.data.regs regX + 1) < B₀ := by
        have := hsub.2.2.1; simp only [hB₀]; omega
      set d0 := execs [.const rONE 1, .const rZ 0, .load rT regX] c0
      have hI1 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.bin .add rD regX rONE, .load regX rD, .load rT regX] _ 3
        (Pre := fun d => d.data = d0.data) (B := fun _ => B₀) hIpre
        (fun d ed => by
          have hf1 : Fits w (c0.data.regs regX + 1) :=
            fits_mono (by have := hR0.2.2.1; omega) hF
          simp only [regX] at hf1
          simp [SafeAll, Safe, exec, set_regs, RAMBinOp.eval, ed, d0, regX, rONE, rZ, rT,
            hf1])
        (fun d ed => by
          simp only [regX] at hx1lt hylt
          simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, ed, d0,
            regX, rD, rONE, rZ, rT, hx1lt, hylt]) rfl
      have hIT0 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p) [] _ 0
        (Pre := fun _ => True) (B := fun _ => B₀) hIT (fun _ _ => trivial) (fun _ _ => trivial)
        rfl
      have hI2 := detBT_ite_true (.eq rT rZ)
        (Pre := fun d => d.data =
          (execs [.bin .add rD regX rONE, .load regX rD, .load rT regX] d0).data)
        (B := fun _ => B₀) hIbr hIj hIT0
        (fun d _ ed => by
          simp only [regX] at htagA
          simp [condHolds, ed, d0, exec, set_regs, RAMBinOp.eval, regX, rD, rONE, rZ, rT, htagA])
        (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
      have hInl := detBT_seq hI1 hI2
        (fun d _ ed _ => by simp [exec, ed])
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have hInl' := DetBT.len_eq
        (len' := (assocSumInlArm (o + 3 + 5 + 2)).length)
        hInl (by simp [assocSumInlArm, assocSumInlInrArm, iteC])
      have hOuter := detBT_ite_true (.eq rT rZ)
        (Pre := fun d => d.data = d0.data)
        (B := fun _ => B₀) hbr hj hInl'
        (fun d _ ed => by
          simp only [regX] at htag0
          simp [condHolds, ed, d0, exec, set_regs, regX, rONE, rZ, rT, htag0])
        (fun _ _ ed => by simpa [goto_data] using ed) (fun _ _ _ => le_rfl)
      have hFull := detBT_seq hP hOuter
        (fun c _ ec _ => by simp [d0, exec, ec])
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      exact ⟨_, DetBT.len_eq (hFull.mono (fun _ e => congrArg RAMCfg.data e)
        (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (by omega))
        (by simp [assocSumInlArm, assocSumInrArm, assocSumInlInrArm, iteC])⟩
    · refine detBT_point _ _ _ (fun c0 _ ⟨hR0, _, _, hF⟩ => ?_)
      set B₀ := c0.data.regs regHp + 4 with hB₀
      have hxlt0 : c0.data.regs regX < B₀ := by have := hR0.2.2.1; simp only [hB₀]; omega
      have hP := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.const rONE 1, .const rZ 0, .load rT regX] o 3
        (Pre := fun c => c.data = c0.data) (B := fun _ => B₀) hpre
        (fun _ _ => by simp [SafeAll, Safe, h1fit, h0fit])
        (fun c ec => by
          simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, ec]
          exact hxlt0) rfl
      have hELen : assocSumInrArm.length = 5 := rfl
      rw [hELen] at hT
      obtain ⟨hIpre, hIite⟩ := blockAt_app hT
        (rfl : ([RAMInstr.bin .add rD regX rONE, .load regX rD, .load rT regX]).length = 3)
      obtain ⟨hIbr, hIj, hIE, _⟩ := iteC_parts hIite
      have hsub := hR0.2.2.2.2
      have htag0 : c0.data.mem (c0.data.regs regX) = 0 := hR0.2.2.2.1
      have htagB : c0.data.mem (c0.data.mem (c0.data.regs regX + 1)) = 1 := hsub.2.2.2.1
      have hx1lt : c0.data.regs regX + 1 < B₀ := by have := hR0.2.2.1; simp only [hB₀]; omega
      have hylt : c0.data.mem (c0.data.regs regX + 1) < B₀ := by
        have := hsub.2.2.1; simp only [hB₀]; omega
      have hy1lt : c0.data.mem (c0.data.regs regX + 1) + 1 < B₀ := by
        have := hsub.2.2.1; simp only [hB₀]; omega
      set d0 := execs [.const rONE 1, .const rZ 0, .load rT regX] c0
      have hI1 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.bin .add rD regX rONE, .load regX rD, .load rT regX] _ 3
        (Pre := fun d => d.data = d0.data) (B := fun _ => B₀) hIpre
        (fun d ed => by
          have hf1 : Fits w (c0.data.regs regX + 1) :=
            fits_mono (by have := hR0.2.2.1; omega) hF
          simp only [regX] at hf1
          simp [SafeAll, Safe, exec, set_regs, RAMBinOp.eval, ed, d0, regX, rONE, rZ, rT,
            hf1])
        (fun d ed => by
          simp only [regX] at hx1lt hylt
          simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, ed, d0,
            regX, rD, rONE, rZ, rT, hx1lt, hylt]) rfl
      set d1 := execs [.bin .add rD regX rONE, .load regX rD, .load rT regX] d0
      have hIE0 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        assocSumInlInrArm _ 11 (Pre := fun d => d.data = d1.data) (B := fun _ => B₀) hIE
        (fun d ed => by
          have hfY1 : Fits w (c0.data.mem (c0.data.regs regX + 1) + 1) :=
            fits_mono (by have := hsub.2.2.1; omega) hF
          have hfH1 : Fits w (c0.data.regs regHp + 1) := fits_mono (by omega) hF
          have hfH2 : Fits w (c0.data.regs regHp + 1 + 1) := fits_mono (by omega) hF
          have hfH3 : Fits w (c0.data.regs regHp + 1 + 1 + 1) := fits_mono (by omega) hF
          have hfH4 : Fits w (c0.data.regs regHp + 1 + 1 + 1 + 1) :=
            fits_mono (by omega) hF
          simp only [regHp, regX] at hfY1 hfH1 hfH2 hfH3 hfH4
          simp [assocSumInlInrArm, SafeAll, Safe, exec, set_regs, set_mem, RAMBinOp.eval, ed, d1,
            d0, regHp, regX, rD, rN, rT, rZ, rONE, hfY1, hfH1, hfH2, hfH3, hfH4])
        (fun d ed => by
          simp only [regHp, regX] at hy1lt hB₀
          simp [assocSumInlInrArm, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem,
            RAMBinOp.eval, ed, d1, d0, regHp, regX, rD, rN, rT, rZ, rONE, hB₀]
          omega) rfl
      have hI2 := detBT_ite_false (.eq rT rZ)
        (Pre := fun d => d.data = d1.data)
        (B := fun _ => B₀) hIbr hIj hIE0
        (fun d _ ed => by
          simp only [regX] at htagB
          simp [condHolds, ed, d1, d0, exec, set_regs, RAMBinOp.eval, regX, rD, rONE, rZ, rT,
            htagB])
        (fun _ _ ed => by simpa [goto_data] using ed) (fun _ _ _ => le_rfl)
      have hInl := detBT_seq hI1 hI2
        (fun d _ ed _ => by simp [d1, exec, ed])
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have hInl' := DetBT.len_eq
        (len' := (assocSumInlArm (o + 3 + 5 + 2)).length)
        hInl (by simp [assocSumInlArm, assocSumInlInrArm, iteC])
      have hOuter := detBT_ite_true (.eq rT rZ)
        (Pre := fun d => d.data = d0.data)
        (B := fun _ => B₀) hbr hj hInl'
        (fun d _ ed => by
          simp only [regX] at htag0
          simp [condHolds, ed, d0, exec, set_regs, regX, rONE, rZ, rT, htag0])
        (fun _ _ ed => by simpa [goto_data] using ed) (fun _ _ _ => le_rfl)
      have hFull := detBT_seq hP hOuter
        (fun c _ ec _ => by simp [d0, exec, ec])
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      exact ⟨_, DetBT.len_eq (hFull.mono (fun _ e => congrArg RAMCfg.data e)
        (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (by omega))
        (by simp [assocSumInlArm, assocSumInrArm, assocSumInlInrArm, iteC])⟩
    · refine detBT_point _ _ _ (fun c0 _ ⟨hR0, _, _, hF⟩ => ?_)
      set B₀ := c0.data.regs regHp + 4 with hB₀
      have hxlt0 : c0.data.regs regX < B₀ := by have := hR0.2.2.1; simp only [hB₀]; omega
      have hP := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.const rONE 1, .const rZ 0, .load rT regX] o 3
        (Pre := fun c => c.data = c0.data) (B := fun _ => B₀) hpre
        (fun _ _ => by simp [SafeAll, Safe, h1fit, h0fit])
        (fun c ec => by
          simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, ec]
          exact hxlt0) rfl
      have htag1 : c0.data.mem (c0.data.regs regX) = 1 := hR0.2.2.2.1
      set d0 := execs [.const rONE 1, .const rZ 0, .load rT regX] c0
      have hE0 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        assocSumInrArm _ 5 (Pre := fun d => d.data = d0.data) (B := fun _ => B₀) hE
        (fun d ed => by
          have hf1 : Fits w (c0.data.regs regHp + 1) := fits_mono (by omega) hF
          have hf2 : Fits w (c0.data.regs regHp + 1 + 1) := fits_mono (by omega) hF
          simp only [regHp] at hf1 hf2
          simp [assocSumInrArm, SafeAll, Safe, exec, set_regs, set_mem, RAMBinOp.eval, ed, d0,
            regHp, regX, rD, rONE, rZ, rT, hf1, hf2])
        (fun d ed => by
          simp only [regHp] at hB₀
          simp [assocSumInrArm, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem,
            RAMBinOp.eval, ed, d0, regHp, regX, rD, rONE, rZ, rT, hB₀]) rfl
      have hOuter := detBT_ite_false (.eq rT rZ)
        (Pre := fun d => d.data = d0.data)
        (B := fun _ => B₀) hbr hj hE0
        (fun d _ ed => by
          simp only [regX] at htag1
          simp [condHolds, ed, d0, exec, set_regs, regX, rONE, rZ, rT, htag1])
        (fun _ _ ed => by simpa [goto_data] using ed) (fun _ _ _ => le_rfl)
      have hFull := detBT_seq hP hOuter
        (fun c _ ec _ => by simp [d0, exec, ec])
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      exact ⟨_, DetBT.len_eq (hFull.mono (fun _ e => congrArg RAMCfg.data e)
        (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (by omega))
        (by simp [assocSumInlArm, assocSumInrArm, assocSumInlInrArm, iteC])⟩
  obtain ⟨_, hEx'⟩ := hEx
  exact hEx'.toBlockExitsTouched

/-- Append `assocSumCode` to a `DesFOKT` block keeping `regSt`. -/
theorem desFOKT_assocSum {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len o' len' hb : ℕ} {A B C : Ty S} {tD : ℕ → ℕ}
    {In : List Bool → ((A.sum B).sum C).denote → Prop}
    {In' : List Bool → (A.sum (B.sum C)).denote → Prop}
    (ho' : o + len = o') (hlen' : len + 26 = len')
    (hD : DesFOKT (spec := spec) w M enc p o len hb regC regT regX (· = regSt)
      (.sum (.sum A B) C) tD In)
    (hc : BlockAt p o' (assocSumCode o'))
    (hIn : ∀ bs v', In' bs v' → ∃ v, In bs v ∧ assocSumVal v = v') :
    DesFOKT (spec := spec) w M enc p o len' hb regC regT regX (· = regSt)
      (.sum A (.sum B C)) (fun n => tD n + 26) In' := by
  subst ho'; subst hlen'
  refine ⟨desFOK_assocSum hw hD.1 hc hIn, fun bs v' hv' => ?_⟩
  obtain ⟨v, hv, _⟩ := hIn bs v' hv'
  obtain ⟨g1, hg1⟩ := hD.1 bs v hv
  have hg1' := block_mono hg1
    (Pre' := DesFPre w hb regC regT (tD bs.length + 26) bs)
    (fun _ _ ⟨hT, hW, hpk, h0b, hhb, hF⟩ =>
      ⟨hT, hW, hpk, h0b, hhb, fits_mono (by omega) hF⟩)
    (fun _ _ _ _ _ h => h) le_rfl
  have hT1 := (hD.2 bs v hv).mono
    (Pre' := DesFPre w hb regC regT (tD bs.length + 26) bs)
    (B' := fun c => c.data.regs regHp + (tD bs.length + 26))
    (fun _ _ ⟨hT, hW, hpk, h0b, hhb, hF⟩ =>
      ⟨hT, hW, hpk, h0b, hhb, fits_mono (by omega) hF⟩)
    (fun _ _ _ => by omega)
  have hT2 := assocSum_blockExitsTouched (spec := spec) hw (M := M) (enc := enc) (o + len) hb
    A B C v hc
  refine (blockExitsTouched_seq_of_left hg1' hT1 hT2 (fun _ _ _ => le_rfl) ?_).toBlockTouched
  rintro c d _ ⟨-, -, -, h0b, hhb, hF⟩ _ ⟨hR, hle, hle', -, -, -⟩
  exact ⟨⟨hR, h0b, by omega, fits_mono (by omega) hF⟩, by omega⟩

/-- Prepending `[.const regQ 0]` turns a `DesFOKNT` block into `DesFOKT` at `pre = []`. -/
theorem desFOKT_of_constZero_desFOKNT {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len hb : ℕ} {Keep : Fin numRegs → Prop}
    {t : Ty S} {tD : ℕ → ℕ} {In : List Bool → t.denote → Prop}
    (h0 : BlockAt p o [.const regQ 0])
    (hN : DesFOKNT (spec := spec) w M enc p (o + 1) len hb regC regQ regT regX Keep t tD In)
    (hKeepQ : ¬ Keep regQ) :
    DesFOKT (spec := spec) w M enc p o (1 + len) hb regC regT regX Keep t
      (fun n => 1 + tD n) In := by
  refine ⟨Computational.Proofs.WordRAM.Session.SpkExtCode.desFOK_of_constZero_desFOKN hw h0 hN.1
    hKeepQ, fun bs v hin => ?_⟩
  have hf0 : Fits w 0 := Nat.two_pow_pos w
  have hS1 := block_mono (straight_spec (spec := spec) w M p [.const regQ 0] o h0)
    (Pre' := DesFPre w hb regC regT (1 + tD bs.length) bs)
    (fun _ _ _ => by simp [SafeAll, Safe, hf0])
    (fun _ _ _ _ _ h => h) le_rfl
  have hT1 : BlockTouched (spec := spec) w M p o 1 (DesFPre w hb regC regT (1 + tD bs.length) bs)
      (fun c => c.data.regs regHp + (1 + tD bs.length)) :=
    simple_blockTouched [.const regQ 0] h0 rfl
      (fun _ _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  obtain ⟨g2, hg2⟩ := hN.1 [] bs v hin
  have hT2 : BlockExitsTouched (spec := spec) w M p (o + 1) len
      (DesFPreN w hb regC regQ regT (tD bs.length) [] bs)
      (fun d => d.data.regs regHp + tD bs.length) :=
    blockExitsTouched_of_det hg2
      (fun d hpc hd => (hN.2 [] bs v hin) (d.time + tD bs.length) d (g2 d) ⟨hpc, hd⟩
        (by rw [hg2.run d ⟨hpc, hd⟩ _ le_rfl]; simp))
  refine (blockExitsTouched_seq_of_left hS1 hT1 hT2 (fun _ _ _ => le_rfl) ?_).toBlockTouched
  rintro c _ _ ⟨hLen, hW, hInp, h0hb, hhb, hF⟩ _ rfl
  have hHp : (execs [.const regQ 0] c).data.regs regHp = c.data.regs regHp := by
    simp [execs, exec, show regHp ≠ regQ by decide]
  refine ⟨⟨by simp [execs, exec], ?_, ?_, ?_, h0hb, ?_, fits_mono (by omega) hF⟩,
    by rw [hHp]; omega⟩
  · simpa [execs, exec, show regT ≠ regQ by decide] using hLen
  · simpa [execs, exec, show regC ≠ regQ by decide] using hW
  · simpa [execs, exec, show regC ≠ regQ by decide, show regHp ≠ regQ by decide] using hInp
  · simpa [execs, exec, show regHp ≠ regQ by decide] using hhb

/-- Lift `DesFOKT` after `desPrologue` (`3` instrs) into `DesOKT`. -/
theorem desOKT_of_desFOKT {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len HB T : ℕ} {Keep : Fin numRegs → Prop}
    {t : Ty S} {tD : ℕ → ℕ} {In : List Bool → t.denote → Prop}
    (hpro : BlockAt p o desPrologue)
    (hF : DesFOKT (spec := spec) w M enc p (o + 3) len HB regC regT regX Keep t tD In)
    (hst : Keep regSt) (hT3 : 3 ≤ T)
    (hT : ∀ bs v, In bs v → 3 + tD bs.length ≤ T) :
    DesOKT (spec := spec) w M enc p o (3 + len) HB T t In := by
  have hDOK := DesFOK.toDesOK (T := T - 3) hpro hF.1 hst
    (fun bs v hin => by have := hT bs v hin; omega)
  refine ⟨by simpa [show 3 + (T - 3) = T by omega] using hDOK, fun bs v hin => ?_⟩
  have hTb := hT bs v hin
  have hS1 := block_mono (straight_spec (spec := spec) w M p desPrologue o hpro)
    (Pre' := DesPre w HB T bs)
    (fun c _ hc => by
      have h1 : Fits w 1 := fits_mono (show 1 ≤ c.data.regs regHp + T by omega) hc.2.2.2.2
      have h0 : Fits w 0 := fits_mono (Nat.zero_le 1) h1
      simp +decide [desPrologue, SafeAll, Safe, h0, h1])
    (fun _ _ _ _ _ h' => h') le_rfl
  have hT1 : BlockTouched (spec := spec) w M p o 3 (DesPre w HB T bs)
      (fun c => c.data.regs regHp + T) := by
    simpa [show desPrologue.length = 3 from rfl] using
      (simple_blockExitsTouched desPrologue hpro rfl
        (fun c _ hc => by
          have h0pos : 0 < c.data.regs regHp + T := by
            have := hc.2.2.1; have := hc.2.2.2.1; omega
          simp [desPrologue, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
            Function.update, regC, regT]
          omega)).toBlockTouched
  obtain ⟨g2, hg2⟩ := hF.1 bs v hin
  have hT2 : BlockExitsTouched (spec := spec) w M p (o + 3) len
      (DesFPre w HB regC regT (tD bs.length) bs)
      (fun d => d.data.regs regHp + tD bs.length) :=
    blockExitsTouched_of_det hg2
      (fun d hpc hd => (hF.2 bs v hin) (d.time + tD bs.length) d (g2 d) ⟨hpc, hd⟩
        (by rw [hg2.run d ⟨hpc, hd⟩ _ le_rfl]; simp))
  refine (blockExitsTouched_seq_of_left hS1 hT1 hT2 (fun _ _ _ => le_rfl) ?_).toBlockTouched
  rintro c _ _ ⟨hm, hpk, h0, hHB, hF'⟩ _ rfl
  obtain ⟨hC, hTr, hHp, -, hmem⟩ := desPrologue_exec c
  refine ⟨⟨?_, ?_, ?_, h0, by rw [hHp]; exact hHB, by rw [hHp]; exact fits_mono (by omega) hF'⟩,
    by rw [hHp]; omega⟩
  · rw [hTr, hm 0 (by omega)]; rfl
  · intro k hk
    rw [hmem, hC, Nat.add_comm, hm (k + 1) (by omega)]
    simp [List.getElem?_eq_getElem hk]
  · rw [hC, hHp]; omega

end SharedCombinators

/-! ## §1. `KSerIT`, `spqrChainAddEpochDomSer_nserIT`, `sessAllOpDomSer_nserIT`, & Slice `s1` (`Spk` & `OuterCoin`) -/

section KSerTouched

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : ℕ} {M : RAMMacros} {p : RAMProgram numRegs}

private theorem preK_safe_local (hw : 0 < w) (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (c : RAMCfg numRegs) : SafeAll w (preK w lenR) c := by
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  have hw2 : Fits w w := fits_of_le_w le_rfl
  have h0 : Fits w 0 := fits_of_le_w (Nat.zero_le w)
  have hmod : Fits w (c.data.regs lenR % w) := lt_trans (Nat.mod_lt _ hw) Nat.lt_two_pow_self
  simp [preK, SafeAll, Safe, exec, RAMBinOp.eval, hLX, hw2, h0, hmod]

private theorem preK_facts_local (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (c : RAMCfg numRegs) :
    (execs (preK w lenR) c).data.mem = c.data.mem ∧
    (execs (preK w lenR) c).data.regs rX = c.data.regs lenR % w ∧
    (execs (preK w lenR) c).data.regs rD = 0 ∧
    ∀ i, i ≠ rX → i ≠ rD → (execs (preK w lenR) c).data.regs i = c.data.regs i := by
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  refine ⟨by simp [preK, exec], ?_, by simp [preK, exec], fun i a b => ?_⟩
  · simp [preK, exec, RAMBinOp.eval, hLX]
  · simp [preK, exec, a, b]

private theorem zeroArmK_safe_local (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (c : RAMCfg numRegs) (hfit : Fits w (c.data.regs rC + c.data.regs lenR)) :
    SafeAll w (zeroArmK w lenR) c := by
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  have hw2 : Fits w w := fits_of_le_w le_rfl
  have h0 : Fits w 0 := fits_of_le_w (Nat.zero_le w)
  have hdiv : c.data.regs lenR / w ≤ c.data.regs lenR := Nat.div_le_self _ _
  have hf1 : Fits w (c.data.regs lenR / w) := fits_mono (by omega) hfit
  have hf2 : Fits w (c.data.regs lenR / w + c.data.regs rC) := fits_mono (by omega) hfit
  simp [zeroArmK, SafeAll, Safe, exec, RAMBinOp.eval, hLX, hw2, h0, hf1, hf2]

private theorem zeroArmK_facts_local (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (c : RAMCfg numRegs) (hD0 : c.data.regs rD = 0) :
    (execs (zeroArmK w lenR) c).data.mem =
      Function.update c.data.mem (c.data.regs rC + c.data.regs lenR / w) 0 ∧
    (execs (zeroArmK w lenR) c).data.regs rX = 0 ∧
    ∀ i, i ≠ rX → (execs (zeroArmK w lenR) c).data.regs i = c.data.regs i := by
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  refine ⟨?_, by simp [zeroArmK, exec], fun i hi => by simp [zeroArmK, exec, hi]⟩
  simp [zeroArmK, exec, RAMBinOp.eval, hLX, hD0, Nat.add_comm]

private theorem tailK_safe_local (hw : 0 < w) (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (b : Bool) (c : RAMCfg numRegs)
    (hT : c.data.regs rT = if b then 1 else 0)
    (hX : c.data.regs rX < w)
    (hor : Fits w (c.data.mem (c.data.regs rC + c.data.regs lenR / w) |||
      ((if b then 1 else 0) <<< c.data.regs rX)))
    (hfit : Fits w (c.data.regs rC + c.data.regs lenR + 1)) :
    SafeAll w (tailK w lenR) c := by
  have hLD : lenR ≠ rD := lenR_ne h13 (by decide)
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  have hLT : lenR ≠ rT := lenR_ne h13 (by decide)
  have hw2 : Fits w w := fits_of_le_w le_rfl
  have h1 : Fits w 1 := fits_one hw
  have hdiv : c.data.regs lenR / w ≤ c.data.regs lenR := Nat.div_le_self _ _
  have hf1 : Fits w (c.data.regs lenR / w) := fits_mono (by omega) hfit
  have hf2 : Fits w (c.data.regs lenR / w + c.data.regs rC) := fits_mono (by omega) hfit
  have hf3 : Fits w ((if b then 1 else 0) <<< c.data.regs rX) := bit_fits b hX
  have hf4 : Fits w (c.data.regs lenR + 1) := fits_mono (by omega) hfit
  rw [Nat.add_comm (c.data.regs rC)] at hor
  simp [tailK, SafeAll, Safe, exec, RAMBinOp.eval, hLD, hLX, hLT, hT, hw2, h1, hf1, hf2, hf3,
    hor, hf4]

/-- **`putBitK w lenR o` touches strictly `< c.data.regs rC + wordsFor w (c.data.regs lenR + 1)`.** -/
theorem putBitK_blockTouched (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (o : ℕ)
    (hb : BlockAt p o (putBitK w lenR o)) :
    BlockTouched (spec := spec) w M p o 19
      (fun c => ∃ m0 r0 acc new k, ∃ b : Bool, KWrInv w lenR m0 r0 acc new (k + 1) c ∧
        c.data.regs rT = if b then 1 else 0)
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  have hpre : BlockAt p o (preK w lenR) := hb.left
  have hite : BlockAt p (o + 3)
      (iteC (.eq rX rD) (o + 3) (fun _ => []) (fun _ => zeroArmK w lenR)) := hb.right.left
  have htail : BlockAt p (o + 3 + 7) (tailK w lenR) := hb.right.right
  obtain ⟨hbr, hj, hEb, hTb⟩ := iteC_parts hite
  have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
  have hLD : lenR ≠ rD := lenR_ne h13 (by decide)
  have hLT : lenR ≠ rT := lenR_ne h13 (by decide)
  have hP : ∃ g, DetBT (spec := spec) w M p o 19
      (fun c => ∃ m0 r0 acc new k, ∃ b : Bool, KWrInv w lenR m0 r0 acc new (k + 1) c ∧
        c.data.regs rT = if b then 1 else 0)
      g (fun _ _ => True) 19
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
    refine detBT_point _ _ _ (fun c0 _ ⟨m0, r0, acc, new, k, b, hW, hT⟩ => ?_)
    set B₀ := c0.data.regs rC + wordsFor w (c0.data.regs lenR + 1) with hB₀
    have hDlt : c0.data.regs rC + (acc ++ new).length / w < B₀ := by
      simp only [hB₀, hW.pre.len, wordsFor_succ hW.pre.wpos]; omega
    have hDlt' : (acc ++ new).length / w + c0.data.regs rC < B₀ := by omega
    have hA := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
      (preK w lenR) o 3 (Pre := fun c => c.data = c0.data) (B := fun _ => B₀) hpre
      (fun c _ => preK_safe_local hW.pre.wpos lenR h13 c)
      (fun _ _ => by simp [preK, InstrsTouchedBelow, InstrTouchedBelow]) rfl
    obtain ⟨m1, rX1, rD1, ro1⟩ := preK_facts_local (w := w) lenR h13 c0
    by_cases hd : (acc ++ new).length % w = 0
    · set c1 := execs (preK w lenR) c0
      have c1D : c1.data.regs rD = 0 := rD1
      have c1C : c1.data.regs rC = c0.data.regs rC := ro1 rC (by decide) (by decide)
      have c1L : c1.data.regs lenR = (acc ++ new).length :=
        (ro1 lenR hLX hLD).trans hW.pre.len
      have hZ := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        (zeroArmK w lenR) _ 5 (Pre := fun c => c.data = c1.data) (B := fun _ => B₀) hTb
        (fun c ec => zeroArmK_safe_local lenR h13 c
          (by rw [ec, c1C, c1L]; exact fits_mono (by omega) hW.pre.fit))
        (fun c ec => by
          simp only [List.length_append] at hDlt'
          simp [zeroArmK, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
            ec, hLX, c1C, c1L, hDlt']) rfl
      have hI := DetBT.len_eq (detBT_ite_true (spec := spec) (w := w) (M := M) (p := p)
        (o := o + 3) (le := 0) (lt := 5) (.eq rX rD)
        (Pre := fun c => c.data = c1.data) (B := fun _ => B₀)
        hbr hj hZ
        (fun c _ ec => by
          have hd' := hd; simp only [List.length_append] at hd'
          simp [condHolds, ec, c1, rX1, rD1, hW.pre.len, hd'])
        (fun _ _ ec => by simpa [goto_data] using ec) (fun _ _ _ => le_rfl)) (rfl : 0 + 2 + 5 = 7)
      have hAI := detBT_seq hA hI
        (fun c _ ec _ => by simp [c1, preK, exec, ec])
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      obtain ⟨mZ, rXZ, roZ⟩ := zeroArmK_facts_local (w := w) lenR h13 c1 c1D
      set mid := execs (zeroArmK w lenR) c1
      have rTZ : mid.data.regs rT = if b then 1 else 0 := by
        simp [mid, roZ rT (by decide), c1, ro1 rT (by decide) (by decide), hT]
      have rCZ : mid.data.regs rC = c0.data.regs rC := by
        simp [mid, roZ rC (by decide), c1C]
      have rLZ : mid.data.regs lenR = (acc ++ new).length := by
        simp [mid, roZ lenR hLX, c1L]
      have hC := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        (tailK w lenR) (o + 3 + 7) 9 (Pre := fun c => c.data = mid.data) (B := fun _ => B₀) htail
        (fun c ec => by
          apply tailK_safe_local hW.pre.wpos lenR h13 b c (by rw [ec]; exact rTZ)
            (by rw [ec]; simp [mid, rXZ, hW.pre.wpos])
          · rw [ec]
            simp only [mid, mZ, rCZ, rLZ, rXZ, c1C, c1L, Function.update_self]
            have hw0 := new_word0 b hd; rw [hd] at hw0; rw [hw0]
            exact tail_word_lt hW.pre.wpos (acc ++ new) b
          · rw [ec, rCZ, rLZ]; exact fits_mono (by omega) hW.pre.fit)
        (fun c ec => by
          simp only [List.length_append] at hDlt'
          simp [tailK, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
            ec, hLD, rCZ, rLZ, hDlt']) rfl
      have hAll := detBT_seq hAI hC
        (fun c _ ec _ => by
          have hc1_eq : (execs (preK w lenR) c).data = c1.data := by simp [c1, preK, exec, ec]
          simp [mid, zeroArmK, exec, goto_data, hc1_eq])
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      exact ⟨_, DetBT.len_eq (hAll.mono (fun _ e => congrArg RAMCfg.data e)
        (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (by omega)) (by omega)⟩
    · set c1 := execs (preK w lenR) c0
      have hE0 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p) [] _ 0
        (Pre := fun _ => True) (B := fun _ => B₀) hEb (fun _ _ => trivial) (fun _ _ => trivial)
        rfl
      have hI := DetBT.len_eq (detBT_ite_false (spec := spec) (w := w) (M := M) (p := p)
        (o := o + 3) (le := 0) (lt := 5) (.eq rX rD)
        (Pre := fun c => c.data = c1.data) (B := fun _ => B₀)
        hbr hj hE0
        (fun c _ ec => by
          have hd' := hd; simp only [List.length_append] at hd'
          simp [condHolds, ec, c1, rX1, rD1, hW.pre.len, hd'])
        (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) (rfl : 0 + 2 + 5 = 7)
      have hAI := detBT_seq hA hI
        (fun c _ ec _ => by simp [c1, preK, exec, ec])
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have hmidM : c1.data.mem = c0.data.mem := m1
      have hmidX : c1.data.regs rX = (acc ++ new).length % w := rX1.trans (by rw [hW.pre.len])
      have hmidT : c1.data.regs rT = if b then 1 else 0 :=
        (ro1 rT (by decide) (by decide)).trans hT
      have hmidC : c1.data.regs rC = c0.data.regs rC := ro1 rC (by decide) (by decide)
      have hmidL : c1.data.regs lenR = (acc ++ new).length :=
        (ro1 lenR hLX hLD).trans hW.pre.len
      have hC := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        (tailK w lenR) (o + 3 + 7) 9 (Pre := fun c => c.data = c1.data) (B := fun _ => B₀) htail
        (fun c ec => by
          apply tailK_safe_local hW.pre.wpos lenR h13 b c (by rw [ec]; exact hmidT)
            (by rw [ec, hmidX]; exact Nat.mod_lt _ hW.pre.wpos)
          · rw [ec, hmidM, hmidC, hmidL, hmidX, new_word hW.pre.wpos b hW.pre.words hd]
            exact tail_word_lt hW.pre.wpos (acc ++ new) b
          · rw [ec, hmidC, hmidL]; exact fits_mono (by omega) hW.pre.fit)
        (fun c ec => by
          simp only [List.length_append] at hDlt'
          simp [tailK, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
            ec, hLD, hmidC, hmidL, hDlt']) rfl
      have hAll := detBT_seq hAI hC
        (fun c _ ec _ => by simp [c1, preK, exec, goto_data, execs_nil, ec])
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      exact ⟨_, DetBT.len_eq (hAll.mono (fun _ e => congrArg RAMCfg.data e)
        (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (by omega)) (by omega)⟩
  obtain ⟨_, hP'⟩ := hP
  exact hP'.toBlockTouched

theorem putBitK_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (o : ℕ)
    (hb : BlockAt p o (putBitK w lenR o)) :
    ∃ g, DetBT (spec := spec) w M p o 19
      (fun c => ∃ m0 r0 acc new k, ∃ b : Bool, KWrInv w lenR m0 r0 acc new (k + 1) c ∧
        c.data.regs rT = if b then 1 else 0) g
      (fun c c' => ∀ m0 r0 acc new k b, KWrInv w lenR m0 r0 acc new (k + 1) c →
        c.data.regs rT = (if b then 1 else 0) → KWrInv w lenR m0 r0 acc (new ++ [b]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 19
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  obtain ⟨g, hg⟩ := OuterDFNativeKitSpqr.putBitK_det (spec := spec) (w := w) (M := M) (p := p)
    lenR h13 o hb
  exact ⟨g, DetBT.of_detB_blockTouched hg (putBitK_blockTouched lenR h13 o hb)⟩

theorem wrConstK_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (b : Bool) (o : ℕ)
    (hc : BlockAt p o (wrConstK w lenR b o)) :
    ∃ g, DetBT (spec := spec) w M p o 20
      (fun c => ∃ m0 r0 acc new k, KWrInv w lenR m0 r0 acc new (k + 1) c) g
      (fun c c' => ∀ m0 r0 acc new k, KWrInv w lenR m0 r0 acc new (k + 1) c →
        KWrInv w lenR m0 r0 acc (new ++ [b]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 20
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  obtain ⟨g0, hg0⟩ := wrConstK_inv (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hc
  obtain ⟨hc1, hc2⟩ := blockAt_app
    (show BlockAt p o ([RAMInstr.const rT (if b then 1 else 0)] ++ putBitK w lenR (o + 1)) from hc)
    rfl
  have h1 := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.const rT (if b then 1 else 0)] o
    (Pre := fun c => ∃ m0 r0 acc new k, KWrInv w lenR m0 r0 acc new (k + 1) c)
    (B := fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) hc1
    (fun _ ⟨_, _, _, _, _, hW⟩ => by
      cases b <;> simp [SafeAll, Safe, fits_one hW.pre.wpos, fits_of_le_w (Nat.zero_le w)])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
  obtain ⟨_, h2⟩ := putBitK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (o + 1) hc2
  have hLT : lenR ≠ rT := lenR_ne h13 (by decide)
  have h12 := detBT_seq h1 h2
    (fun c _ ⟨m0, r0, acc, new, k, hW⟩ _ =>
      ⟨m0, r0, acc, new, k, b,
       hW.congr h13 (by simp [exec]) (fun i _ h2' _ _ _ => by simp [exec, h2']),
       by simp [exec]⟩)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => by simp [exec, hLT])
  exact ⟨g0, DetBT.of_detB_blockTouched hg0 (DetBT.len_eq h12 rfl).toBlockTouched⟩

theorem wrConstK_blockTouched (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (b : Bool)
    (acc : List Bool) (o : ℕ) (hc : BlockAt p o (wrConstK w lenR b o)) :
    BlockTouched (spec := spec) w M p o 20 (KWrPre w lenR acc 1)
      (fun c => c.data.regs rC + wordsFor w (acc.length + 1)) := by
  obtain ⟨_, hg⟩ := wrConstK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hc
  exact hg.toBlockTouched.mono
    (fun c _ hc' => ⟨c.data.mem, c.data.regs, acc, [], 0, kWrInv_init hc'⟩)
    (fun _ _ hc' => by rw [hc'.len])

theorem wrConstSeqK_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) :
    ∀ (bs acc : List Bool) (o : ℕ), BlockAt p o (wrConstSeqK w lenR bs o) →
      ∃ g, DetBT (spec := spec) w M p o (20 * bs.length) (KWrPre w lenR acc bs.length) g
        (KWrPost 0 w lenR acc bs) (20 * bs.length)
        (fun c => c.data.regs rC + wordsFor w (acc.length + bs.length))
  | [], acc, o, hc => by
      obtain ⟨g0, hg0⟩ := wrConstSeqK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 []
        acc o hc
      exact ⟨g0, DetBT.of_detB_blockTouched hg0
        (simple_blockTouched [] hc rfl (fun _ _ _ => trivial))⟩
  | b :: bs, acc, o, hc => by
      obtain ⟨g0, hg0⟩ := wrConstSeqK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13
        (b :: bs) acc o hc
      obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstK_length w lenR b o)
      obtain ⟨_, h10⟩ := wrConstK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 b acc o hb1
      have h1 := (DetBT.of_detB_blockTouched h10
        (wrConstK_blockTouched lenR h13 b acc o hb1)).mono
        (Pre' := KWrPre w lenR acc (b :: bs).length)
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (b :: bs).length))
        (fun _ hc' => kWrPre_mono hc' (by simp))
        (fun _ _ _ hq => hq)
        (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
      obtain ⟨_, h2⟩ := wrConstSeqK_detBT lenR h13 bs (acc ++ [b]) (o + 20) hb2
      have h12 := detBT_seq h1 h2
        (fun _ _ hc' hq1 => by
          have hlen : (b :: bs).length = [b].length + bs.length := by simp; omega
          exact kWrPre_after_post h13 (hlen ▸ hc') hq1)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ hq1 => by
          rw [hq1.2.2 rC (kKeep_rC h13)]
          exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
      exact ⟨g0, DetBT.of_detB_blockTouched hg0
        (DetBT.len_eq h12 (by simp [List.length_cons]; omega)).toBlockTouched⟩

private def KNatInvLocal (w : ℕ) (lenR : Fin numRegs) (m0 : ℕ → ℕ)
    (r0 : Fin numRegs → ℕ) (acc : List Bool) (n j : ℕ) (c : RAMCfg numRegs) : Prop :=
  ∃ pre : List Bool,
    pre ++ natToBits (c.data.regs rN) = natToBits n ∧
    (natToBits (c.data.regs rN)).length = j ∧
    c.data.regs rN ≤ n ∧ Fits w n ∧ c.data.regs rSB = 0 ∧
    KWrInv w lenR m0 r0 acc (pre.flatMap fun b => [true, b]) (2 * j + 2) c

theorem wrNatK_blockTouched (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (n : ℕ)
    (acc : List Bool) (o : ℕ) (hn : Fits w n) (hc : BlockAt p o (wrNatK w lenR o)) :
    BlockTouched (spec := spec) w M p o 86
      (fun c => KWrPre w lenR acc (BitCodec.encode n).length c ∧ c.data.regs rN = n)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (BitCodec.encode n).length)) := by
  have hlen : (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by
    change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
    have hfl : ∀ l : List Bool, (l.flatMap fun b => [true, b]).length = 2 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [List.length_append, hfl]; simp
  obtain ⟨hc0, hrest⟩ := blockAt_app
    (show BlockAt p o ([RAMInstr.const rSB 0] ++
      (loopC (.eq rN rSB) (o + 1) (natBodyK w lenR) ++
        (wrConstK w lenR false (o + 46) ++ wrConstK w lenR false (o + 66)))) from hc)
    (rfl : ([RAMInstr.const rSB 0]).length = 1)
  obtain ⟨hloop, hfin⟩ := blockAt_app hrest
    (by simp [natBodyK_length] : (loopC (.eq rN rSB) (o + 1) (natBodyK w lenR)).length = 45)
  rw [show o + 1 + 45 = o + 46 by omega] at hfin
  obtain ⟨hb1, hb2⟩ := blockAt_app hfin (wrConstK_length w lenR false (o + 46))
  rw [show o + 46 + 20 = o + 66 by omega] at hb2
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop
  rw [natBodyK_length] at hbr hj
  have hP : ∃ g, DetBT (spec := spec) w M p o 86
      (fun c => KWrPre w lenR acc (BitCodec.encode n).length c ∧ c.data.regs rN = n) g
      (fun _ _ => True) (32 * (BitCodec.encode n).length + 40)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (BitCodec.encode n).length)) := by
    refine detBT_point _ _ _ (fun c0 _ ⟨hpre, hN⟩ => ?_)
    set B₀ := c0.data.regs rC + wordsFor w (acc.length + (BitCodec.encode n).length) with hB₀
    set m0 := c0.data.mem
    set r0 := c0.data.regs
    set qb := o + 1 + 1
    obtain ⟨hB1, hBr1⟩ := blockAt_app hbody (wrConstK_length w lenR true qb)
    obtain ⟨hB2, hBr2⟩ := blockAt_app hBr1
      (rfl : ([RAMInstr.const rT 1, .bin .and rT rN rT]).length = 2)
    have hBr2' : BlockAt p (qb + 22)
        (putBitK w lenR (qb + 22) ++ [.const rT 1, .bin .shiftRight rN rN rT]) := by
      simpa [Nat.add_assoc] using hBr2
    obtain ⟨hB3, hB4⟩ := blockAt_app hBr2' (putBitK_length w lenR (qb + 22))
    obtain ⟨gC1, hC1⟩ := wrConstK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 true
      qb hB1
    obtain ⟨gP, hP0⟩ := putBitK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (qb + 22)
      hB3
    let gBody : RAMCfg numRegs → RAMCfg numRegs := fun c =>
      execs [RAMInstr.const rT 1, .bin .shiftRight rN rN rT]
        (gP (execs [RAMInstr.const rT 1, .bin .and rT rN rT] (gC1 c)))
    have hfl : ∀ l : List Bool, (l.flatMap fun b => [true, b]).length = 2 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    have hBody : ∀ k, DetBT (spec := spec) w M p qb 43
        (KNatInvLocal w lenR m0 r0 acc n (k + 1)) gBody
        (fun _ c' => KNatInvLocal w lenR m0 r0 acc n k c') 43 (fun _ => B₀) := by
      intro k
      have hC1' := hC1.mono
        (Pre' := KNatInvLocal w lenR m0 r0 acc n (k + 1))
        (Q' := fun c c' => ∀ m0 r0 acc new k, KWrInv w lenR m0 r0 acc new (k + 1) c →
          KWrInv w lenR m0 r0 acc (new ++ [true]) k c' ∧
          ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i)
        (B' := fun _ => B₀)
        (fun _ ⟨pre, _, _, _, _, _, hW⟩ =>
          ⟨m0, r0, acc, pre.flatMap fun b => [true, b], 2 * k + 3,
            by simpa [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega] using hW⟩)
        (fun _ _ _ hq => hq)
        (fun c _ ⟨pre, hf, hl, _, _, _, hW⟩ => by
          have hrC := hW.frame rC (kKeep_rC h13)
          have hpl : pre.length + (k + 1) = (natToBits n).length := by
            have := congrArg List.length hf; rw [List.length_append, hl] at this; omega
          rw [hrC, hW.pre.len, List.length_append, hfl]
          simp only [hB₀]; exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
        le_rfl
      have hAnd := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.const rT 1, .bin .and rT rN rT] (qb + 20) 2
        (Pre := fun d => 0 < w) (B := fun _ => B₀) hB2
        (fun d hw0' => by
          have h1 : Fits w 1 := fits_one hw0'
          have hbit : Fits w (d.data.regs rN &&& 1) := by
            rw [and_one_bit]; split <;> [exact h1; exact fits_of_le_w (Nat.zero_le w)]
          simp only [SafeAll, Safe, exec, set_regs, Function.update_self, RAMBinOp.eval, and_true]
          exact ⟨h1, hbit⟩)
        (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow]) rfl
      have s1 := detBT_seq hC1' hAnd
        (fun _ _ ⟨_, _, _, _, _, _, hW⟩ _ => hW.pre.wpos)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have s2 := detBT_seq s1 hP0
        (fun c _ ⟨pre, _, _, _, _, _, hW⟩ ⟨hqC1, _⟩ => by
          obtain ⟨hW1, _⟩ := hqC1 m0 r0 acc (pre.flatMap fun b => [true, b]) (2 * k + 3)
            (by simpa [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega] using hW)
          set d1 := execs [RAMInstr.const rT 1, .bin .and rT rN rT] (gC1 c)
          refine ⟨m0, r0, acc, (pre.flatMap fun b => [true, b]) ++ [true], 2 * k + 2,
            decide ((gC1 c).data.regs rN % 2 = 1), ?_, ?_⟩
          · exact hW1.congr h13 (by simp [d1, exec]) (fun i _ h2' _ _ _ => by simp [d1, exec, h2'])
          · simp [d1, exec, RAMBinOp.eval]; split <;> omega)
        (fun _ _ _ => le_rfl)
        (fun c _ ⟨pre, hf, hl, _, _, _, hW⟩ ⟨hqC1, _⟩ => by
          obtain ⟨hW1, _⟩ := hqC1 m0 r0 acc (pre.flatMap fun b => [true, b]) (2 * k + 3)
            (by simpa [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega] using hW)
          have hLT : lenR ≠ rT := lenR_ne h13 (by decide)
          have hpl : pre.length + (k + 1) = (natToBits n).length := by
            have := congrArg List.length hf; rw [List.length_append, hl] at this; omega
          have hrC1 := hW1.frame rC (kKeep_rC h13)
          set d1 := execs [RAMInstr.const rT 1, .bin .and rT rN rT] (gC1 c)
          have hd1C : d1.data.regs rC = r0 rC := by
            simp [d1, exec, set_regs, hrC1]
          have hd1L : d1.data.regs lenR = (acc ++ ((pre.flatMap fun b => [true, b]) ++ [true])).length := by
            simp [d1, exec, set_regs, Function.update_of_ne hLT, hW1.pre.len]
          change d1.data.regs rC + wordsFor w (d1.data.regs lenR + 1) ≤ B₀
          rw [hd1C, hd1L, List.length_append, List.length_append, List.length_singleton, hfl]
          simp only [hB₀]
          exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
      have hShr := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.const rT 1, .bin .shiftRight rN rN rT] (qb + 22 + 19) 2
        (Pre := fun d2 => 0 < w ∧ d2.data.regs rN ≤ n ∧ Fits w n) (B := fun _ => B₀) hB4
        (fun d2 ⟨hw0', hNle, hfN⟩ => by
          have h1 : Fits w 1 := fits_one hw0'
          have hsh : Fits w (d2.data.regs rN >>> 1) := by
            rw [Nat.shiftRight_eq_div_pow]
            exact fits_mono (le_trans (Nat.div_le_self _ _) hNle) hfN
          simp only [SafeAll, Safe, exec, set_regs, Function.update_self,
            Function.update_of_ne (by decide : rN ≠ rT), RAMBinOp.eval, and_true]
          exact ⟨h1, hsh⟩)
        (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow]) rfl
      have s3 := detBT_seq s2 hShr
        (fun c _ ⟨pre, _, _, hNle, hfN, _, hW⟩ ⟨⟨hqC1, _⟩, hqp⟩ => by
          obtain ⟨hW1, hr1⟩ := hqC1 m0 r0 acc (pre.flatMap fun b => [true, b]) (2 * k + 3)
            (by simpa [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega] using hW)
          set d1 := execs [RAMInstr.const rT 1, .bin .and rT rN rT] (gC1 c)
          have hW1' : KWrInv w lenR m0 r0 acc ((pre.flatMap fun b => [true, b]) ++ [true])
              ((2 * k + 2) + 1) d1 :=
            hW1.congr h13 (by simp [d1, exec]) (fun i _ h2' _ _ _ => by simp [d1, exec, h2'])
          have hT1 : d1.data.regs rT = if decide ((gC1 c).data.regs rN % 2 = 1) then 1 else 0 := by
            simp [d1, exec, RAMBinOp.eval]; split <;> omega
          obtain ⟨_, hr2⟩ := hqp m0 r0 acc _ (2 * k + 2) _ hW1' hT1
          have hN2 : (gP d1).data.regs rN = c.data.regs rN := by
            rw [hr2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]
            simp [d1, exec, hr1 rN (by decide) (by decide) (by decide)
              (lenR_ne h13 (by decide)).symm]
          exact ⟨hW.pre.wpos, hN2 ▸ hNle, hfN⟩)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      refine DetBT.len_eq (s3.mono (fun _ h => h) (fun c _ hc' hq => ?_)
        (fun _ _ _ => le_rfl) (by omega)) (by omega)
      obtain ⟨pre, hcat, hjL, hNle, hfN, hSB, hW⟩ := hc'
      obtain ⟨⟨⟨hqC1, _⟩, hqp⟩, _⟩ := hq
      obtain ⟨hW1, hr1⟩ := hqC1 m0 r0 acc (pre.flatMap fun b => [true, b]) (2 * k + 3)
        (by simpa [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega] using hW)
      set d1 := execs [RAMInstr.const rT 1, .bin .and rT rN rT] (gC1 c)
      have hN1 : (gC1 c).data.regs rN = c.data.regs rN :=
        hr1 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
      have hW1' : KWrInv w lenR m0 r0 acc ((pre.flatMap fun b => [true, b]) ++ [true])
          ((2 * k + 2) + 1) d1 :=
        hW1.congr h13 (by simp [d1, exec]) (fun i _ h2' _ _ _ => by simp [d1, exec, h2'])
      let bit := decide (c.data.regs rN % 2 = 1)
      have hT1 : d1.data.regs rT = if bit then 1 else 0 := by
        simp [d1, exec, RAMBinOp.eval, hN1, bit]; split <;> omega
      obtain ⟨hW2, hr2⟩ := hqp m0 r0 acc _ (2 * k + 2) bit hW1' hT1
      set d2 := gP d1
      have hN2 : d2.data.regs rN = c.data.regs rN := by
        rw [hr2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]
        simp [d1, exec, hN1]
      have hSB2 : d2.data.regs rSB = 0 := by
        rw [hr2 rSB (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]
        simp [d1, exec, hr1 rSB (by decide) (by decide) (by decide)
          (lenR_ne h13 (by decide)).symm, hSB]
      have hneN : c.data.regs rN ≠ 0 := by
        intro h0; rw [h0, natToBits_eq_nil.mpr rfl] at hjL; simp at hjL
      have hstep := natToBits_ne hneN
      set d3 := execs [RAMInstr.const rT 1, .bin .shiftRight rN rN rT] d2
      have hN3 : d3.data.regs rN = c.data.regs rN / 2 := by
        simp [d3, exec, RAMBinOp.eval, hN2, Nat.shiftRight_eq_div_pow]
      refine ⟨pre ++ [bit], ?_, ?_, ?_, hfN, ?_, ?_⟩
      · rw [hN3, List.append_assoc, List.singleton_append, ← hstep]; exact hcat
      · rw [hN3]; rw [hstep, List.length_cons] at hjL; omega
      · rw [hN3]; omega
      · simp [d3, exec, hSB2]
      · have hW3 : KWrInv w lenR m0 r0 acc
            (((pre.flatMap fun b => [true, b]) ++ [true]) ++ [bit]) (2 * k + 2) d3 :=
          hW2.congr h13 (by simp [d3, exec]) (fun i _ h2' _ h4' _ => by simp [d3, exec, h2', h4'])
        exact hW3.new_eq (by simp [List.flatMap_append])
    have hL := detBT_loop_sum (spec := spec) (w := w) (M := M) (p := p) (o := o + 1) (lb := 43)
      (.eq rN rSB) (KNatInvLocal w lenR m0 r0 acc n) B₀ (gB := fun _ => gBody) (tB := fun _ => 43)
      hbr hj
      (fun _ _ _ ⟨pre, h1', h2', h3', h4', hSB, hW⟩ =>
        ⟨pre, h1', h2', h3', h4', hSB, hW.congr h13 rfl (fun _ _ _ _ _ _ => rfl)⟩)
      (fun c _ ⟨_, _, hl, _, _, hSB, _⟩ => by
        have h0 : c.data.regs rN = 0 := natToBits_eq_nil.mp (List.eq_nil_of_length_eq_zero hl)
        simp [condHolds, h0, hSB])
      (fun _ c _ ⟨_, _, hl, _, _, hSB, _⟩ => by
        have h0 : c.data.regs rN ≠ 0 := by
          intro h0; rw [h0, natToBits_eq_nil.mpr rfl] at hl; simp at hl
        simp [condHolds, h0, hSB])
      hBody (natToBits n).length
    have htsum : ∀ K, loopTSum (fun _ => 43) K = 45 * K + 1 := by
      intro K; induction K with
      | zero => rfl
      | succ K ih => simp only [loopTSum, ih]; omega
    have hInit := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.const rSB 0] o 1 (Pre := fun c => c = c0) (B := fun _ => B₀) hc0
      (fun _ _ => by simp [SafeAll, Safe, fits_of_le_w (Nat.zero_le w)])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow]) rfl
    have hIL := detBT_seq hInit hL
      (fun c _ ec _ => by
        subst c
        dsimp only [r0] at hN
        refine ⟨[], by simp [exec, set_regs, hN], by simp [exec, set_regs, hN],
          by simp [exec, set_regs, hN], hn, by simp [exec, set_regs], ?_⟩
        rw [hlen] at hpre
        exact (kWrInv_init hpre).congr h13 (by simp [exec])
          (fun i _ _ _ _ h5 => by simp [exec, set_regs, h5]))
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    obtain ⟨_, hF1⟩ := wrConstK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 false
      (o + 46) hb1
    obtain ⟨_, hF2⟩ := wrConstK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 false
      (o + 66) hb2
    have hIL1 := detBT_seq (DetBT.len_eq hIL (rfl : 1 + (43 + 2) = 46)) hF1
      (fun _ _ _ ⟨_, _, _, _, _, _, _, hW⟩ => ⟨m0, r0, acc, _, 1, hW⟩)
      (fun _ _ _ => le_rfl)
      (fun _ _ _ ⟨_, pre, hf, hl, _, _, _, hW⟩ => by
        have hrC := hW.frame rC (kKeep_rC h13)
        have e : pre = natToBits n := by
          rw [List.eq_nil_of_length_eq_zero hl, List.append_nil] at hf; exact hf
        rw [hrC, hW.pre.len, List.length_append, hfl, e]
        simp only [hB₀]; exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
    have hIL2 := detBT_seq (DetBT.len_eq hIL1 (rfl : 46 + 20 = 66)) hF2
      (fun _ _ _ ⟨⟨_, _, _, _, _, _, _, hW⟩, hq1⟩ =>
        ⟨m0, r0, acc, _, 0, (hq1 m0 r0 acc _ 1 hW).1⟩)
      (fun _ _ _ => le_rfl)
      (fun _ _ _ ⟨⟨_, pre, hf, hl, _, _, _, hW⟩, hq1⟩ => by
        have a := hq1 m0 r0 acc _ 1 hW
        have hrC := a.1.frame rC (kKeep_rC h13)
        have e : pre = natToBits n := by
          rw [List.eq_nil_of_length_eq_zero hl, List.append_nil] at hf; exact hf
        rw [hrC, a.1.pre.len, List.length_append, List.length_append, hfl, e,
          List.length_singleton]
        simp only [hB₀]; exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
    exact ⟨_, DetBT.len_eq (hIL2.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => le_rfl) (by rw [htsum, hlen]; omega)) (by omega)⟩
  obtain ⟨_, hP'⟩ := hP
  exact hP'.toBlockTouched

private theorem rdBitKN_safe_local (hw0 : 0 < w) (c : RAMCfg numRegs)
    (hfit : Fits w (c.data.regs rN + c.data.regs rSB + 1)) :
    SafeAll w (rdBitK w rN rSB) c := by
  have h1 : Fits w 1 := fits_one hw0
  have hk : c.data.regs rSB % w < w := Nat.mod_lt _ hw0
  have hmod : Fits w (c.data.regs rSB % w) := lt_trans hk Nat.lt_two_pow_self
  have hpk : 2 ^ (c.data.regs rSB % w) < 2 ^ w := Nat.pow_lt_pow_right (by omega) hk
  have hdiv : c.data.regs rSB / w ≤ c.data.regs rSB := Nat.div_le_self _ _
  unfold Fits at hfit
  simp only [rdBitK, SafeAll, Safe, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
    Fits]
  simp only [show (rT = rX) = False by decide, show (rD = rX) = False by decide,
    show (rD = rT) = False by decide, show (rSB = rX) = False by decide,
    show (rSB = rT) = False by decide, show (rSB = rD) = False by decide,
    show (rN = rX) = False by decide, show (rN = rT) = False by decide,
    show (rN = rD) = False by decide, show (rX = rT) = False by decide,
    show (rX = rD) = False by decide, show (rT = rD) = False by decide,
    ite_true, ite_false, Nat.one_shiftLeft, and_true, true_and]
  refine ⟨Nat.lt_two_pow_self, hmod, h1, hpk, by omega, by omega, ?_, ?_, by omega⟩
  · exact lt_of_le_of_lt Nat.and_le_right hpk
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt Nat.and_le_right hpk)

private theorem rdBitKN_facts_local (c : RAMCfg numRegs) :
    (execs (rdBitK w rN rSB) c).data.mem = c.data.mem ∧
    (execs (rdBitK w rN rSB) c).data.regs rT =
      (if (c.data.mem (c.data.regs rN + c.data.regs rSB / w)).testBit (c.data.regs rSB % w)
        then 1 else 0) ∧
    (execs (rdBitK w rN rSB) c).data.regs rSB = c.data.regs rSB + 1 ∧
    ∀ i, i ≠ rX → i ≠ rT → i ≠ rD → i ≠ rSB →
      (execs (rdBitK w rN rSB) c).data.regs i = c.data.regs i := by
  refine ⟨by simp [rdBitK, exec], ?_, by simp [rdBitK, exec, RAMBinOp.eval], fun i a b d e => ?_⟩
  · simp [rdBitK, exec, RAMBinOp.eval, Nat.add_comm]
    rw [← and_two_pow_div, Nat.one_shiftLeft]
  · simp [rdBitK, exec, a, b, d, e]

private def KBlobInvLocal (w : ℕ) (lenR : Fin numRegs) (m0 : ℕ → ℕ)
    (r0 : Fin numRegs → ℕ) (acc bs : List Bool) (hb hp x j : ℕ)
    (c : RAMCfg numRegs) : Prop :=
  j ≤ bs.length ∧ c.data.regs rSB = bs.length - j ∧ c.data.regs rN = x + 1 ∧
    c.data.regs rD = bs.length ∧ BlobAt w m0 hb hp x bs ∧ hp ≤ r0 rC ∧
    Fits w (x + 1 + bs.length) ∧ KWrInv w lenR m0 r0 acc (bs.take (bs.length - j)) j c

theorem wrBlobK_blockTouched (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (hb hp x : ℕ) (bs acc : List Bool) (o : ℕ) (hc : BlockAt p o (wrBlobK w lenR o)) :
    BlockTouched (spec := spec) w M p o 40
      (fun c => KWrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
        BlobAt w c.data.mem hb hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length))
      (fun c => c.data.regs rC + wordsFor w (acc.length + bs.length)) := by
  obtain ⟨hpre, hloop⟩ := blockAt_app hc
    (rfl : ([RAMInstr.const rD 1, .bin .add rN rN rD, .const rSB 0] ++ blobLenK).length = 6)
  simp only [blobLenK, List.length_append, List.length_cons, List.length_nil] at hloop
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop
  have hblen : (blobBodyK w lenR (o + 6 + 1)).length = 32 := by
    simp [blobBodyK, rdBitK, blobLenK, putBitK_length]
  rw [hblen] at hbr hj
  have hP : ∃ g, DetBT (spec := spec) w M p o 40
      (fun c => KWrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
        BlobAt w c.data.mem hb hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length)) g
      (fun _ _ => True) (48 * bs.length + 16)
      (fun c => c.data.regs rC + wordsFor w (acc.length + bs.length)) := by
    refine detBT_point _ _ _ (fun c0 _ ⟨hwp, hN, hBl, hpC, hF⟩ => ?_)
    set B₀ := c0.data.regs rC + wordsFor w (acc.length + bs.length) with hB₀
    set m0 := c0.data.mem
    set r0 := c0.data.regs
    have hxlt : x + 1 + wordsFor w bs.length ≤ hp := hBl.2.2.1
    set qb := o + 6 + 1
    obtain ⟨hbR, hbRest⟩ := blockAt_app hbody (rfl : (rdBitK w rN rSB).length = 10)
    obtain ⟨hbP, hbL⟩ := blockAt_app hbRest (putBitK_length w lenR (qb + 10))
    obtain ⟨gP, h2⟩ := putBitK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (qb + 10)
      hbP
    let gB : RAMCfg numRegs → RAMCfg numRegs := fun c =>
      execs blobLenK (gP (execs (rdBitK w rN rSB) c))
    have hBody : ∀ j, DetBT (spec := spec) w M p qb 32
        (KBlobInvLocal w lenR m0 r0 acc bs hb hp x (j + 1)) gB
        (fun _ c' => KBlobInvLocal w lenR m0 r0 acc bs hb hp x j c') 32 (fun _ => B₀) := by
      intro j
      have rdStep : ∀ c, KBlobInvLocal w lenR m0 r0 acc bs hb hp x (j + 1) c →
          SafeAll w (rdBitK w rN rSB) c ∧
          InstrsTouchedBelow B₀ (rdBitK w rN rSB) c ∧
          KWrInv w lenR m0 r0 acc (bs.take (bs.length - (j + 1))) (j + 1)
            (execs (rdBitK w rN rSB) c) ∧
          (execs (rdBitK w rN rSB) c).data.regs rT =
            (if bs.getD (bs.length - (j + 1)) false then 1 else 0) ∧
          (execs (rdBitK w rN rSB) c).data.regs rSB = bs.length - j ∧
          (execs (rdBitK w rN rSB) c).data.regs rN = x + 1 := by
        intro c ⟨hj1, hSB, hN', _, hBl', _, hF', hW⟩
        have hilt' : bs.length - (j + 1) < bs.length := by omega
        obtain ⟨hM, hT, hSB', hR⟩ := rdBitKN_facts_local (w := w) c
        have hw0' := hW.pre.wpos
        have hlt := wordsFor_lt hw0' hilt'
        have e2 : (c.data.mem (c.data.regs rN + c.data.regs rSB / w)).testBit
            (c.data.regs rSB % w) = bs.getD (bs.length - (j + 1)) false := by
          have hbits := (bitsAt_zero_iff hw0' m0 (x + 1) bs).mpr hBl'.2.2.2
          have e1 := hbits _ hilt'
          simp only [Nat.zero_add] at e1
          have hmem : c.data.mem (x + 1 + (bs.length - (j + 1)) / w) =
              m0 (x + 1 + (bs.length - (j + 1)) / w) := by
            rw [hW.mem]; exact writeWords_below _ _ _ (by omega)
          rw [hN', hSB, hmem, e1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt']
          rfl
        have htchR : InstrsTouchedBelow B₀ (rdBitK w rN rSB) c := by
          simp [rdBitK, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, hN', hSB, hB₀]
          omega
        exact ⟨rdBitKN_safe_local hw0' c (by rw [hN', hSB]; exact fits_mono (by omega) hF'),
          htchR, hW.congr h13 hM (fun i a b d _ e => hR i a b d e),
          by rw [hT, e2], by rw [hSB', hSB]; omega,
          by rw [hR rN (by decide) (by decide) (by decide) (by decide), hN']⟩
      have h1 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        (rdBitK w rN rSB) qb 10
        (Pre := KBlobInvLocal w lenR m0 r0 acc bs hb hp x (j + 1)) (B := fun _ => B₀) hbR
        (fun c hc' => (rdStep c hc').1)
        (fun c hc' => (rdStep c hc').2.1) rfl
      have s1 := detBT_seq h1 h2
        (fun c _ hc' _ => by
          obtain ⟨_, _, hW1, hT1, _, _⟩ := rdStep c hc'
          exact ⟨m0, r0, acc, _, j, _, hW1, hT1⟩)
        (fun _ _ _ => le_rfl)
        (fun c _ hc' _ => by
          have hj1 := hc'.1
          obtain ⟨_, _, hW1, _, _, _⟩ := rdStep c hc'
          have hrC := hW1.frame rC (kKeep_rC h13)
          rw [hrC, hW1.pre.len, List.length_append, List.length_take]
          simp only [hB₀]; exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
      have h3 := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
        blobLenK (qb + 10 + 19) 3
        (Pre := fun d2 => 0 < w ∧ d2.data.regs rN = x + 1 ∧ Fits w (x + 1 + bs.length))
        (B := fun _ => B₀) hbL
        (fun d2 ⟨hw0', hN2, hF'⟩ => by
          have h1' : Fits w 1 := fits_one hw0'
          have hx' : Fits w x := fits_mono (by omega) hF'
          simp [blobLenK, SafeAll, Safe, exec, RAMBinOp.eval, hN2, h1', hx'])
        (fun d2 ⟨_, hN2, _⟩ => by
          simp [blobLenK, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, hN2, hB₀]
          omega) rfl
      have s2 := detBT_seq s1 h3
        (fun c _ hc' ⟨_, hqp⟩ => by
          have ⟨_, _, _, _, _, _, hF', hW⟩ := hc'
          obtain ⟨_, _, hW1, hT1, _, hN1⟩ := rdStep c hc'
          obtain ⟨_, hr2⟩ := hqp m0 r0 acc _ j _ hW1 hT1
          have hN2 : (gP (execs (rdBitK w rN rSB) c)).data.regs rN = x + 1 := by
            rw [hr2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]
            exact hN1
          exact ⟨hW.pre.wpos, hN2, hF'⟩)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      refine DetBT.len_eq (s2.mono (fun _ h => h) (fun c _ hc' hq => ?_)
        (fun _ _ _ => le_rfl) (by omega)) rfl
      have ⟨hj1, _, _, _, hBl', hpC', hF', _⟩ := hc'
      obtain ⟨_, _, hW1, hT1, hSB1, hN1⟩ := rdStep c hc'
      obtain ⟨hW2, hr2⟩ := hq.1.2 m0 r0 acc _ j _ hW1 hT1
      set d2 := gP (execs (rdBitK w rN rSB) c)
      have hN2 : d2.data.regs rN = x + 1 := by
        rw [hr2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]; exact hN1
      have hSB2 : d2.data.regs rSB = bs.length - j := by
        rw [hr2 rSB (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]; exact hSB1
      have hxMem : d2.data.mem x = bs.length := by
        rw [hW2.mem, writeWords_below _ _ _ (by omega)]
        exact hBl'.1
      set d3 := execs blobLenK d2
      refine ⟨by omega, by simp [d3, blobLenK, exec, hSB2],
        by simp [d3, blobLenK, exec, hN2],
        by simp [d3, blobLenK, exec, RAMBinOp.eval, hN2, hxMem], hBl', hpC', hF', ?_⟩
      have hW3 := hW2.congr (c' := d3) h13 rfl
        (fun i _ _ h3' _ _ => by simp [d3, blobLenK, exec, h3'])
      refine hW3.new_eq ?_
      rw [take_snoc_getD bs (by omega : bs.length - (j + 1) < bs.length)]
      congr 1; omega
    have hL := detBT_loop_sum (spec := spec) (w := w) (M := M) (p := p) (o := o + 6) (lb := 32)
      (.eq rSB rD) (KBlobInvLocal w lenR m0 r0 acc bs hb hp x) B₀
      (gB := fun _ => gB) (tB := fun _ => 32) hbr hj
      (fun _ _ _ ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩ =>
        ⟨h1', h2', h3', h4', h5', h6', h7', h8'.congr h13 rfl (fun _ _ _ _ _ _ => rfl)⟩)
      (fun _ _ ⟨_, hSB, _, hD, _⟩ => by simp [condHolds, hSB, hD])
      (fun _ _ _ ⟨_, hSB, _, hD, _⟩ => by simp only [condHolds, hSB, hD]; simp; omega)
      hBody bs.length
    have htsum : ∀ K, loopTSum (fun _ => 32) K = 34 * K + 1 := by
      intro K; induction K with
      | zero => rfl
      | succ K ih => simp only [loopTSum, ih]; omega
    have hA := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
      ([RAMInstr.const rD 1, .bin .add rN rN rD, .const rSB 0] ++ blobLenK) o 6
      (Pre := fun c => c = c0) (B := fun _ => B₀) hpre
      (fun c ec => by
        subst c
        dsimp only [r0] at hN
        have h1' : Fits w 1 := fits_one hwp.wpos
        have h0' : Fits w 0 := fits_of_le_w (Nat.zero_le w)
        have hx1 : Fits w (x + 1) := fits_mono (by omega) hF
        have hx0 : Fits w x := fits_mono (by omega) hF
        simp [blobLenK, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, hN, h1', h0', hx1, hx0])
      (fun c ec => by
        subst c
        dsimp only [r0] at hN
        simp [blobLenK, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
          RAMBinOp.eval, hN, hB₀]
        omega) rfl
    have hAL := detBT_seq hA hL
      (fun c _ ec _ => by
        subst c
        dsimp only [r0, m0] at hN hBl
        refine ⟨le_rfl, by simp [blobLenK, exec, set_regs],
          by simp [blobLenK, exec, set_regs, RAMBinOp.eval, hN],
          by simp [blobLenK, exec, set_regs, RAMBinOp.eval, hN, hBl.1], hBl, hpC, hF, ?_⟩
        exact ((kWrInv_init hwp).new_eq (by simp)).congr h13 (by simp [blobLenK, exec])
          (fun i _ _ h3' h4' h5' => by simp [blobLenK, exec, set_regs, h3', h4', h5']))
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    exact ⟨_, DetBT.len_eq (hAL.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => le_rfl) (by rw [htsum]; omega)) (by omega)⟩
  obtain ⟨_, hP'⟩ := hP
  exact hP'.toBlockTouched

private theorem isSimpleAll_append_local {r : ℕ} :
    ∀ (xs ys : List (RAMInstr r)),
      isSimpleAll (xs ++ ys) = (isSimpleAll xs && isSimpleAll ys)
  | [], _ => by simp [isSimpleAll]
  | x :: xs, ys => by
      simp [isSimpleAll, isSimpleAll_append_local xs ys, Bool.and_assoc]

theorem navStepsK_isSimpleAll : ∀ π : List Bool, isSimpleAll (π.flatMap navStepK) = true
  | [] => rfl
  | b :: π => by
      simp only [List.flatMap_cons, isSimpleAll_append_local]
      rw [navStepsK_isSimpleAll π]
      cases b <;> rfl

theorem navCodeK_isSimpleAll (π : List Bool) : isSimpleAll (navCodeK π) = true := by
  simp [navCodeK, isSimple, navStepsK_isSimpleAll π]

theorem navStepsK_instrsTouchedBelow (H : ℕ) :
    ∀ (π : List Bool) (c : RAMCfg numRegs), NavIn c.data.mem H (c.data.regs rX) π →
      InstrsTouchedBelow H (π.flatMap navStepK) c
  | [], _, _ => trivial
  | false :: π, c, ⟨hlt, hrest⟩ => by
      simp only [List.flatMap_cons, navStepK, List.singleton_append]
      refine ⟨by simpa [InstrsTouchedBelow, InstrTouchedBelow] using hlt, ?_⟩
      exact navStepsK_instrsTouchedBelow H π (exec (.load rX rX) c) (by simpa [exec] using hrest)
  | true :: π, c, ⟨hlt, hrest⟩ => by
      simp only [List.flatMap_cons, navStepK, instrsTouchedBelow_append]
      refine ⟨?_, ?_⟩
      · simp +decide [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval]
        simpa using hlt
      · exact navStepsK_instrsTouchedBelow H π
          (execs [.const rD 1, .bin .add rX rX rD, .load rX rX] c)
          (by simpa [exec, RAMBinOp.eval] using hrest)

theorem navCodeK_instrsTouchedBelow {H B : ℕ} (π : List Bool) {c : RAMCfg numRegs}
    (hn : NavIn c.data.mem H (c.data.regs rR) π) (hHB : H ≤ B) :
    InstrsTouchedBelow B (navCodeK π) c := by
  refine InstrsTouchedBelow.mono (B := H) ?_ hHB
  exact ⟨trivial, navStepsK_instrsTouchedBelow H π (exec (.copy rX rR) c) (by simpa [exec] using hn)⟩

end KSerTouched

section KSerCombinatorsTouched

/-- Touched-address sidecar predicate for `KSerI lvl w enc lenR t π`: every newly touched word lies
strictly below `c.data.regs rC + wordsFor w (acc.length + (A.bits v).length)`. -/
@[expose] def KSerIT {S : Sig} {lvl w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (A : KSerI lvl w enc lenR t π) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : ℕ) (v : t.denote) (acc : List Bool),
    BlockAt p o (A.code o) →
    BlockTouched (spec := spec) w M p o A.len
      (KSerPre w enc lenR hb H R t v π acc (A.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v).length))

theorem KSerIT.detBT {S : Sig} {lvl w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {A : KSerI lvl w enc lenR t π} (hA : KSerIT A)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : ℕ) (v : t.denote) (acc : List Bool) (hc : BlockAt p o (A.code o)) :
    ∃ g, DetBT (spec := spec) w M p o A.len
      (KSerPre w enc lenR hb H R t v π acc (A.bits v).length) g
      (KWrPost lvl w lenR acc (A.bits v)) (A.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v).length)) := by
  obtain ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v acc hc
  exact ⟨g, DetBT.of_detB_blockTouched hg (hA M p o hb H R v acc hc)⟩

variable {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

theorem blockTouched_after_navK {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (h13 : 13 ≤ lenR.val) {hb H R : ℕ} {t : Ty S} {v : t.denote} {π acc : List Bool}
    {m o L : ℕ} (hnav : BlockAt p o (navCodeK π))
    (hrest : BlockExitsTouched (spec := spec) w M p (o + (navCodeK π).length) L
      (fun c => KSerPre w enc lenR hb H R t v π acc m c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m))) :
    BlockTouched (spec := spec) w M p o ((navCodeK π).length + L)
      (KSerPre w enc lenR hb H R t v π acc m)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m)) := by
  have hSA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCodeK π) o hnav).mono'
    (Pre' := KSerPre w enc lenR hb H R t v π acc m) (Q' := fun _ _ => True)
    (fun c hc => navCodeK_safe hc.wrPre.wpos hc.fitsH π c (hc.root ▸ hc.navIn))
    (fun _ _ _ q => q) le_rfl
  have hTA := simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) (navCodeK π)
    (Pre := KSerPre w enc lenR hb H R t v π acc m)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + m)) hnav
    (navCodeK_isSimpleAll π)
    (fun _ _ hc => navCodeK_instrsTouchedBelow π (hc.root ▸ hc.navIn)
      (le_trans hc.hpLeC (Nat.le_add_right _ _)))
  exact (blockExitsTouched_seq_of_left hSA hTA hrest
    (fun _ _ _ => le_rfl)
    (fun c _ _ hc _ ⟨e1, _⟩ => by
      subst e1
      obtain ⟨hm, hx, hr⟩ := navCodeK_facts π c
      have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
      have hLD : lenR ≠ rD := lenR_ne h13 (by decide)
      have hrC := hr rC (by decide) (by decide)
      have hrR := hr rR (by decide) (by decide)
      have hrL := hr lenR hLX hLD
      exact ⟨⟨⟨⟨hc.wrPre.wpos, hm ▸ hrC ▸ hc.wrPre.words, hrL.trans hc.wrPre.len,
        hrC ▸ hc.wrPre.fit⟩, hrR.trans hc.root, hrC ▸ hc.hpLeC, hm ▸ hc.navIn, hm ▸ hc.repr⟩,
        by rw [hx, hm, hc.root]⟩, by rw [hrC]⟩)).toBlockTouched

theorem KSerIT.liftLvl {l1 l2 : ℕ} (hl : l1 ≤ l2) {t : Ty S} {π : List Bool}
    {A : KSerI l1 w enc lenR t π} (hA : KSerIT A) :
    KSerIT (A.liftLvl hl) :=
  hA

theorem KSerIT.toNSerI_t {lvl : ℕ} (hl : lvl ≤ 2) {t : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val) {A : KSerI lvl w enc lenR t π} (hA : KSerIT A) :
    NSerIT (A.toNSerI hl h13) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hbA, hbR⟩ := blockAt_app hc (A.code_length o)
  obtain ⟨_, h1⟩ := hA.detBT (spec := spec) M p o hb H R v acc hbA
  have h1' := h1.mono
    (Pre' := NSerPre w enc lenR hb H R t v π acc (A.bits v).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v).length))
    (fun _ hc' => ⟨⟨hc'.wrPre.wpos, hc'.wrPre.words, hc'.wrPre.len, hc'.wrPre.fit⟩,
      hc'.root, hc'.hpLeC, hc'.navIn, hc'.repr⟩)
    (fun _ _ _ hq => kWrPost_lift hl hq)
    (fun _ _ _ => le_rfl) le_rfl
  have h2 := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [.const rONE 1, .const rZ 0, .const rWR w] (o + A.len)
    (Pre := fun _ => 0 < w)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v).length)) hbR
    (fun _ hw0' => by
      simp [SafeAll, Safe, fits_one hw0', fits_of_le_w (Nat.zero_le w), fits_of_le_w le_rfl])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 3)
  have h12 := detBT_seq h1' h2
    (fun _ _ hc' _ => hc'.wrPre.wpos)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by rw [hq1.2.2 rC (kKeep_rC h13)])
  exact h12.toBlockTouched

theorem kserPrefixed_t {lvl : ℕ} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) {A : KSerI lvl w enc lenR t π} (hA : KSerIT A) :
    KSerIT (kserPrefixed h13 pre A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstSeqK_length w lenR pre o)
  obtain ⟨_, h1⟩ := wrConstSeqK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 pre acc o
    hb1
  have h1' := h1.mono
    (Pre' := KSerPre w enc lenR hb H R t v π acc (pre ++ A.bits v).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (pre ++ A.bits v).length))
    (fun _ hc' => kWrPre_mono hc'.wrPre (by simp))
    (fun _ _ _ hq => kWrPost_lift (Nat.zero_le lvl) hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
  obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p (o + 20 * pre.length) hb H R v (acc ++ pre) hb2
  have h12 := detBT_seq h1' h2
    (fun _ _ hc' hq1 => by
      have hlen : (pre ++ A.bits v).length = pre.length + (A.bits v).length := List.length_append
      exact kSerPre_after_post h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC hc'.navIn hc'.repr hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by
      rw [hq1.2.2 rC (kKeep_rC h13)]
      exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
  exact h12.toBlockTouched

theorem kserUnit_t (π : List Bool) :
    KSerIT (kserUnit (S := S) (w := w) (enc := enc) (lenR := lenR) π) := by
  intro ι spec inst1 inst2 M p o _ _ _ _ _ hc
  let _ := inst1; let _ := inst2
  exact simple_blockTouched (spec := spec) [] hc rfl (fun _ _ _ => trivial)

theorem kserBool_t (h13 : 13 ≤ lenR.val) (π : List Bool) :
    KSerIT (kserBool (S := S) (w := w) (enc := enc) h13 π) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hc1, hc2⟩ := blockAt_app
    (show BlockAt p (o + (navCodeK π).length)
      ([RAMInstr.copy rT rX] ++ putBitK w lenR (o + (navCodeK π).length + 1)) from hrest) rfl
  rw [Nat.add_assoc] at hc2
  have hA := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.copy rT rX] _
    (Pre := fun c => KSerPre w enc lenR hb H R .bool v π acc 1 c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + 1)) hc1
    (fun _ _ => by simp [SafeAll, Safe])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
  obtain ⟨_, hB⟩ := putBitK_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 _ hc2
  have hLT : lenR ≠ rT := lenR_ne h13 (by decide)
  have hAB := detBT_seq hA hB
    (fun c _ ⟨hc', hX⟩ _ => by
      have hrep : navFrom c.data.mem R π = if v then 1 else 0 := hc'.repr
      exact ⟨c.data.mem, c.data.regs, acc, [], 0, v,
        (kWrInv_init hc'.wrPre).congr h13 (by simp [exec])
          (fun i _ h2 _ _ _ => by simp [exec, h2]),
        by simp [exec, hX, hrep]⟩)
    (fun _ _ _ => le_rfl)
    (fun _ _ ⟨hc', _⟩ _ => by simp [exec, hLT, hc'.wrPre.len])
  exact blockTouched_after_navK h13 hnav (DetBT.len_eq hAB (by decide)).toBlockExitsTouched

theorem kserNat_t (h13 : 13 ≤ lenR.val) (π : List Bool) :
    KSerIT (kserNat (S := S) (w := w) (enc := enc) h13 π) := by
  intro ι spec inst1 inst2 M p o hb H R v acc hc
  let _ := inst1; let _ := inst2
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hc1, hc2⟩ := blockAt_app
    (show BlockAt p (o + (navCodeK π).length)
      ([RAMInstr.copy rN rX] ++ wrNatK w lenR (o + (navCodeK π).length + 1)) from hrest) rfl
  rw [Nat.add_assoc] at hc2
  have hSA := (det_straight (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.copy rN rX] _
    hc1).mono'
    (Pre' := fun c => KSerPre w enc lenR hb H R .nat v π acc (BitCodec.encode (v : ℕ)).length c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q) le_rfl
  have hTA := simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.copy rN rX]
    (Pre := fun c => KSerPre w enc lenR hb H R .nat v π acc (BitCodec.encode (v : ℕ)).length c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + (BitCodec.encode (v : ℕ)).length))
    hc1 rfl (fun _ _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  have hTB : BlockExitsTouched (spec := spec) w M p (o + (navCodeK π).length + 1) 86
      (fun d => Fits w (v : ℕ) ∧ KWrPre w lenR acc (BitCodec.encode (v : ℕ)).length d ∧
        d.data.regs rN = v)
      (fun d => d.data.regs rC + wordsFor w (acc.length + (BitCodec.encode (v : ℕ)).length)) := by
    by_cases hfv : Fits w (v : ℕ)
    · obtain ⟨g2, hg2⟩ := wrNatK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 v acc _
        hfv hc2
      have hbt := wrNatK_blockTouched (spec := spec) (w := w) (M := M) (p := p) lenR h13 v acc _
        hfv hc2
      exact (DetBT.of_detB_blockTouched hg2 hbt).toBlockExitsTouched.mono
        (fun _ _ h => h.2) (fun _ _ _ => le_rfl)
    · exact fun _ _ _ _ h _ => absurd h.1 hfv
  have hAB := blockExitsTouched_seq_of_left hSA hTA hTB (fun _ _ _ => le_rfl)
    (fun c _ _ ⟨hc', hX⟩ _ ⟨e1, _⟩ => by
      subst e1
      obtain ⟨hval, hfitV⟩ : navFrom c.data.mem R π = v ∧ Fits w (v : ℕ) := hc'.repr
      have hneL : lenR ≠ rN := lenR_ne h13 (by decide)
      exact ⟨⟨hfitV, ⟨hc'.wrPre.wpos, by simpa [exec] using hc'.wrPre.words,
        by simp [exec, hneL, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
        by simp [exec, hX, hval]⟩, by simp [exec]⟩)
  exact blockTouched_after_navK h13 hnav hAB

theorem kserBase_t (h13 : 13 ≤ lenR.val) (b : S.Base) (π : List Bool) :
    KSerIT (kserBase (S := S) (w := w) (enc := enc) h13 b π) := by
  intro ι spec inst1 inst2 M p o hb H R v acc hc
  let _ := inst1; let _ := inst2
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hc1, hc2⟩ := blockAt_app
    (show BlockAt p (o + (navCodeK π).length)
      ([RAMInstr.copy rN rX] ++ wrBlobK w lenR (o + (navCodeK π).length + 1)) from hrest) rfl
  rw [Nat.add_assoc] at hc2
  have hSA := (det_straight (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.copy rN rX] _
    hc1).mono'
    (Pre' := fun c => KSerPre w enc lenR hb H R (.base b) v π acc (enc b v).length c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q) le_rfl
  have hTA := simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.copy rN rX]
    (Pre := fun c => KSerPre w enc lenR hb H R (.base b) v π acc (enc b v).length c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + (enc b v).length))
    hc1 rfl (fun _ _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  have hP2 : ∃ g2, DetBT (spec := spec) w M p (o + (navCodeK π).length + 1) 40
      (fun d => ∃ x, KWrPre w lenR acc (enc b v).length d ∧ d.data.regs rN = x ∧
        BlobAt w d.data.mem hb H x (enc b v) ∧ H ≤ d.data.regs rC ∧ Fits w (x + 1 + (enc b v).length))
      g2 (fun _ _ => True) (48 * (enc b v).length + 16)
      (fun d => d.data.regs rC + wordsFor w (acc.length + (enc b v).length)) := by
    refine detBT_point _ _ _ (fun d0 _ ⟨x, h1, h2, h3, h4, h5⟩ => ?_)
    obtain ⟨g, hg⟩ := wrBlobK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 hb H x
      (enc b v) acc _ hc2
    have hbt := wrBlobK_blockTouched (spec := spec) (w := w) (M := M) (p := p) lenR h13 hb H x
      (enc b v) acc _ hc2
    exact ⟨g, (DetBT.of_detB_blockTouched hg hbt).mono
      (fun _ ed => ed ▸ ⟨h1, h2, h3, h4, h5⟩)
      (fun _ _ _ _ _ => trivial)
      (fun _ _ ed => by rw [ed]) le_rfl⟩
  obtain ⟨_, hP2'⟩ := hP2
  have hAB := blockExitsTouched_seq_of_left hSA hTA hP2'.toBlockExitsTouched (fun _ _ _ => le_rfl)
    (fun c _ _ ⟨hc', hX⟩ _ ⟨e1, _⟩ => by
      subst e1
      let x := navFrom c.data.mem R π
      obtain ⟨_, _, hBl⟩ : 0 < x ∧ Fits w (enc b v).length ∧ BlobAt w c.data.mem hb H x (enc b v) :=
        hc'.repr
      have hneL : lenR ≠ rN := lenR_ne h13 (by decide)
      have hxH : x + 1 ≤ H := by have := hBl.2.2.1; omega
      have hHC := hc'.hpLeC
      exact ⟨⟨x, ⟨hc'.wrPre.wpos, by simpa [exec] using hc'.wrPre.words,
        by simp [exec, hneL, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
        by simp [exec, hX, x], by simpa [exec] using hBl, by simpa [exec] using hHC,
        fits_mono (by omega) hc'.wrPre.fit⟩, by simp [exec]⟩)
  exact blockTouched_after_navK h13 hnav hAB

theorem kserProd_t {lvl : ℕ} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : KSerI lvl w enc lenR t (π ++ [false])} {B : KSerI lvl w enc lenR u (π ++ [true])}
    (hA : KSerIT A) (hB : KSerIT B) :
    KSerIT (kserProd h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
  obtain ⟨_, h1⟩ := hA.detBT (spec := spec) M p o hb H R v.1 acc hb1
  have h1' := h1.mono
    (Pre' := KSerPre w enc lenR hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v.1 ++ B.bits v.2).length))
    (fun _ hc' => by
      obtain ⟨_, _, hxH, hr1, _⟩ := hc'.repr
      exact ⟨kWrPre_mono hc'.wrPre (by simp), hc'.root, hc'.hpLeC,
        navIn_append _ _ _ _ false hc'.navIn (by simp; omega),
        by rw [navFrom_append]; simpa using hr1⟩)
    (fun _ _ _ hq => hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
  obtain ⟨_, h2⟩ := hB.detBT (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
  have h12 := detBT_seq h1' h2
    (fun _ _ hc' hq1 => by
      obtain ⟨_, _, hxH, _, hr2⟩ := hc'.repr
      have hlen : (A.bits v.1 ++ B.bits v.2).length = (A.bits v.1).length + (B.bits v.2).length :=
        List.length_append
      exact kSerPre_after_post h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC
        (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
        (by rw [navFrom_append]; simpa using hr2) hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by
      rw [hq1.2.2 rC (kKeep_rC h13)]
      exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
  exact h12.toBlockTouched

theorem kserOpt_t {lvl : ℕ} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : KSerI lvl w enc lenR t (π ++ [false])} (hA : KSerIT A) :
    KSerIT (kserOpt h13 A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hZ0, hite⟩ := blockAt_app
    (show BlockAt p (o + (navCodeK π).length)
      ([RAMInstr.const rD 0] ++ iteC (.eq rX rD) (o + (navCodeK π).length + 1)
        (fun o' => wrConstK w lenR true o' ++ A.code (o' + 20))
        (fun o' => wrConstK w lenR false o')) from hrest) rfl
  rw [Nat.add_assoc] at hite
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hELen : (wrConstK w lenR true (o + (navCodeK π).length + 1 + 1) ++
      A.code (o + (navCodeK π).length + 1 + 1 + 20)).length = 20 + A.len := by
    simp [wrConstK_length, A.code_length]
  have hTLen : (wrConstK w lenR false
      (o + (navCodeK π).length + 1 +
        (wrConstK w lenR true (o + (navCodeK π).length + 1 + 1) ++
          A.code (o + (navCodeK π).length + 1 + 1 + 20)).length + 2)).length = 20 :=
    wrConstK_length _ _ _ _
  set mBits : ℕ := match v with | none => 1 | some a => 1 + (A.bits a).length
  have hSetZ := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.const rD 0] _
    (Pre := fun c => KSerPre w enc lenR hb H R (.opt t) v π acc mBits c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hZ0
    (fun _ _ => by simp [SafeAll, Safe, fits_of_le_w (Nat.zero_le w)])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
  have hSetPre : ∀ c, KSerPre w enc lenR hb H R (.opt t) v π acc mBits c →
      c.data.regs rX = navFrom c.data.mem R π →
      KSerPre w enc lenR hb H R (.opt t) v π acc mBits (execs [RAMInstr.const rD 0] c) ∧
      (execs [RAMInstr.const rD 0] c).data.regs rX = navFrom c.data.mem R π ∧
      (execs [RAMInstr.const rD 0] c).data.regs rD = 0 := by
    intro c hc' hX
    have hneL : lenR ≠ rD := lenR_ne h13 (by decide)
    exact ⟨⟨⟨hc'.wrPre.wpos, by simpa [exec] using hc'.wrPre.words,
      by simp [exec, hneL, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
      by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC,
      by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩,
      by simp [exec, hX], by simp [exec]⟩
  cases v with
  | none =>
      dsimp only [mBits] at *
      obtain ⟨_, h00⟩ := wrConstK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 false
        acc _ hT
      have h0 := DetBT.len_eq (DetBT.of_detB_blockTouched h00
        (wrConstK_blockTouched lenR h13 false acc _ hT)) hTLen.symm
      have hI := detBT_ite_true (.eq rX rD)
        (Pre := fun c => KSerPre w enc lenR hb H R (.opt t) none π acc 1 c ∧
          c.data.regs rX = navFrom c.data.mem R π ∧ c.data.regs rD = 0)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + 1))
        hbr hj h0
        (fun _ _ ⟨hc', hX, hD0⟩ => by
          have hrep : navFrom _ R π = 0 := hc'.repr
          simp [condHolds, hX, hD0, hrep])
        (fun _ _ ⟨hc', _⟩ => kWrPre_goto _ hc'.wrPre)
        (fun _ _ _ => le_rfl)
      have hZI := detBT_seq hSetZ hI (fun c _ ⟨hc', hX⟩ _ => hSetPre c hc' hX)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec])
      exact blockTouched_after_navK h13 hnav
        (DetBT.len_eq hZI (by simp [wrConstK_length, A.code_length])).toBlockExitsTouched
  | some a =>
      dsimp only [mBits] at *
      obtain ⟨hE1, hE2⟩ := blockAt_app hE (wrConstK_length w lenR true _)
      obtain ⟨_, h10⟩ := wrConstK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 true
        acc _ hE1
      have h1' := (DetBT.of_detB_blockTouched h10
        (wrConstK_blockTouched lenR h13 true acc _ hE1)).mono
        (Pre' := KSerPre w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length))
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        (fun _ hc' => kWrPre_mono hc'.wrPre (by omega))
        (fun _ _ _ hq => kWrPost_lift (Nat.zero_le lvl) hq)
        (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl
      obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p _ hb H R a (acc ++ [true]) hE2
      have h12 := DetBT.len_eq (detBT_seq h1' h2
        (fun _ _ hc' hq1 => by
          obtain ⟨_, _, hxH, hr⟩ := hc'.repr
          exact kSerPre_after_post h13
            (show KWrPre w lenR acc ([true].length + (A.bits a).length) _ from hc'.wrPre)
            hc'.root hc'.hpLeC (navIn_append _ _ _ _ false hc'.navIn (by simp; omega))
            (by rw [navFrom_append]; simpa using hr) hq1)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ hq1 => by
          rw [hq1.2.2 rC (kKeep_rC h13)]
          exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)) hELen.symm
      have hI := detBT_ite_false (.eq rX rD)
        (Pre := fun c => KSerPre w enc lenR hb H R (.opt t) (some a) π acc
            (1 + (A.bits a).length) c ∧
          c.data.regs rX = navFrom c.data.mem R π ∧ c.data.regs rD = 0)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        hbr hj h12
        (fun _ _ ⟨hc', hX, hD0⟩ => by
          have hpos : 0 < navFrom _ R π := hc'.repr.1
          simp only [condHolds, decide_eq_false_iff_not, hX, hD0]; omega)
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        (fun _ _ _ => le_rfl)
      have hZI := detBT_seq hSetZ hI (fun c _ ⟨hc', hX⟩ _ => hSetPre c hc' hX)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec])
      exact blockTouched_after_navK h13 hnav
        ((DetBT.len_eq hZI
          (by simp [wrConstK_length, A.code_length])).toBlockExitsTouched.mono
          (fun _ _ ⟨hc', hX⟩ => ⟨hc'.mono (by simp [kserOpt]; omega), hX⟩)
          (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp [kserOpt]; omega)) _))

theorem kserSum_t {lvl : ℕ} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : KSerI lvl w enc lenR t (π ++ [true])} {B : KSerI lvl w enc lenR u (π ++ [true])}
    (hA : KSerIT A) (hB : KSerIT B) :
    KSerIT (kserSum h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hL, hite⟩ := blockAt_app
    (show BlockAt p (o + (navCodeK π).length)
      ([RAMInstr.load rT rX, .const rD 0] ++
        iteC (.eq rT rD) (o + (navCodeK π).length + 2)
          (fun o' => wrConstK w lenR true o' ++ B.code (o' + 20))
          (fun o' => wrConstK w lenR false o' ++ A.code (o' + 20))) from hrest) rfl
  rw [Nat.add_assoc] at hite
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hELen : (wrConstK w lenR true (o + (navCodeK π).length + 2 + 1) ++
      B.code (o + (navCodeK π).length + 2 + 1 + 20)).length = 20 + B.len := by
    simp [wrConstK_length, B.code_length]
  have hTLen : (wrConstK w lenR false
      (o + (navCodeK π).length + 2 +
        (wrConstK w lenR true (o + (navCodeK π).length + 2 + 1) ++
          B.code (o + (navCodeK π).length + 2 + 1 + 20)).length + 2) ++
      A.code
        (o + (navCodeK π).length + 2 +
          (wrConstK w lenR true (o + (navCodeK π).length + 2 + 1) ++
            B.code (o + (navCodeK π).length + 2 + 1 + 20)).length + 2 + 20)).length =
      20 + A.len := by
    simp [wrConstK_length, A.code_length]
  set mBits : ℕ := match v with
    | .inl a => 1 + (A.bits a).length
    | .inr b => 1 + (B.bits b).length
  have hxlt : ∀ c, KSerPre w enc lenR hb H R (.sum t u) v π acc mBits c →
      navFrom c.data.mem R π < c.data.regs rC + wordsFor w (acc.length + mBits) := by
    intro c hc'
    have hH : navFrom c.data.mem R π < H := by
      cases v with
      | inl _ => have := hc'.repr.2.2.1; omega
      | inr _ => have := hc'.repr.2.2.1; omega
    have := hc'.hpLeC; omega
  have hLoad := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.load rT rX, .const rD 0] _
    (Pre := fun c => KSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hL
    (fun _ _ => by simp [SafeAll, Safe, fits_of_le_w (Nat.zero_le w)])
    (fun c ⟨hc', hX⟩ => by
      have := hxlt c hc'
      simp [InstrsTouchedBelow, InstrTouchedBelow, hX]; omega)) (rfl : _ = 2)
  have hLoadPre : ∀ c, KSerPre w enc lenR hb H R (.sum t u) v π acc mBits c →
      c.data.regs rX = navFrom c.data.mem R π →
      KSerPre w enc lenR hb H R (.sum t u) v π acc mBits
        (execs [RAMInstr.load rT rX, .const rD 0] c) ∧
      (execs [RAMInstr.load rT rX, .const rD 0] c).data.regs rT =
        c.data.mem (navFrom c.data.mem R π) ∧
      (execs [RAMInstr.load rT rX, .const rD 0] c).data.regs rD = 0 := by
    intro c hc' hX
    have hLT : lenR ≠ rT := lenR_ne h13 (by decide)
    have hLD : lenR ≠ rD := lenR_ne h13 (by decide)
    exact ⟨⟨⟨hc'.wrPre.wpos, by simpa [exec] using hc'.wrPre.words,
      by simp [exec, hLT, hLD, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
      by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC,
      by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩,
      by simp [exec, hX], by simp [exec]⟩
  cases v with
  | inl a =>
      dsimp only [mBits] at *
      obtain ⟨hT1, hT2⟩ := blockAt_app hT (wrConstK_length w lenR false _)
      obtain ⟨_, h10⟩ := wrConstK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 false
        acc _ hT1
      have h1' := (DetBT.of_detB_blockTouched h10
        (wrConstK_blockTouched lenR h13 false acc _ hT1)).mono
        (Pre' := KSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc (1 + (A.bits a).length))
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        (fun _ hc' => kWrPre_mono hc'.wrPre (by omega))
        (fun _ _ _ hq => kWrPost_lift (Nat.zero_le lvl) hq)
        (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl
      obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p _ hb H R a (acc ++ [false]) hT2
      have h12 := DetBT.len_eq (detBT_seq h1' h2
        (fun _ _ hc' hq1 => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
          exact kSerPre_after_post h13
            (show KWrPre w lenR acc ([false].length + (A.bits a).length) _ from hc'.wrPre)
            hc'.root hc'.hpLeC (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
            (by rw [navFrom_append]; simpa using hr) hq1)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ hq1 => by
          rw [hq1.2.2 rC (kKeep_rC h13)]
          exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)) hTLen.symm
      have hI := detBT_ite_true (.eq rT rD)
        (Pre := fun c => KSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc
            (1 + (A.bits a).length) c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π) ∧ c.data.regs rD = 0)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        hbr hj h12
        (fun _ _ ⟨hc', hT0, hD0⟩ => by
          have htag : _ = 0 := hc'.repr.2.2.2.1
          simp [condHolds, hT0, hD0, htag])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        (fun _ _ _ => le_rfl)
      have hLI := detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec])
      exact blockTouched_after_navK h13 hnav
        ((DetBT.len_eq hLI
          (by simp [wrConstK_length, A.code_length, B.code_length])).toBlockExitsTouched.mono
          (fun _ _ ⟨hc', hX⟩ => ⟨hc'.mono (by simp [kserSum]; omega), hX⟩)
          (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp [kserSum]; omega)) _))
  | inr b =>
      dsimp only [mBits] at *
      obtain ⟨hE1, hE2⟩ := blockAt_app hE (wrConstK_length w lenR true _)
      obtain ⟨_, h10⟩ := wrConstK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 true
        acc _ hE1
      have h1' := (DetBT.of_detB_blockTouched h10
        (wrConstK_blockTouched lenR h13 true acc _ hE1)).mono
        (Pre' := KSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc (1 + (B.bits b).length))
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (B.bits b).length)))
        (fun _ hc' => kWrPre_mono hc'.wrPre (by omega))
        (fun _ _ _ hq => kWrPost_lift (Nat.zero_le lvl) hq)
        (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl
      obtain ⟨_, h2⟩ := hB.detBT (spec := spec) M p _ hb H R b (acc ++ [true]) hE2
      have h12 := DetBT.len_eq (detBT_seq h1' h2
        (fun _ _ hc' hq1 => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
          exact kSerPre_after_post h13
            (show KWrPre w lenR acc ([true].length + (B.bits b).length) _ from hc'.wrPre)
            hc'.root hc'.hpLeC (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
            (by rw [navFrom_append]; simpa using hr) hq1)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ hq1 => by
          rw [hq1.2.2 rC (kKeep_rC h13)]
          exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)) hELen.symm
      have hI := detBT_ite_false (.eq rT rD)
        (Pre := fun c => KSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc
            (1 + (B.bits b).length) c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π) ∧ c.data.regs rD = 0)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (B.bits b).length)))
        hbr hj h12
        (fun _ _ ⟨hc', hT0, hD0⟩ => by
          have htag : _ = 1 := hc'.repr.2.2.2.1
          simp [condHolds, hT0, hD0, htag])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        (fun _ _ _ => le_rfl)
      have hLI := detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec])
      exact blockTouched_after_navK h13 hnav
        ((DetBT.len_eq hLI
          (by simp [wrConstK_length, A.code_length, B.code_length])).toBlockExitsTouched.mono
          (fun _ _ ⟨hc', hX⟩ => ⟨hc'.mono (by simp [kserSum]; omega), hX⟩)
          (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp [kserSum]; omega)) _))

private theorem cellPtr_step_local (mem : ℕ → ℕ) :
    ∀ (k p : ℕ), mem (cellPtr mem p k + 1) = cellPtr mem p (k + 1)
  | 0, _ => rfl
  | k + 1, p => cellPtr_step_local mem k (mem (p + 1))

theorem kserListGen_t {lvlIn lvlOut : ℕ} (hlvl : lvlIn ≤ lvlOut)
    (sR sRem : Fin numRegs) (h13 : 13 ≤ lenR.val)
    (hsR_keep : KKeep lvlIn lenR sR) (hsRem_keep : KKeep lvlIn lenR sRem)
    (hs_ne : sR ≠ sRem)
    (hsR_disj : sR ≠ rR ∧ sR ≠ rC ∧ sR ≠ rX ∧ sR ≠ rT ∧ sR ≠ rD ∧ sR ≠ rN ∧ sR ≠ rSB ∧ sR ≠ lenR)
    (hsRem_disj : sRem ≠ rR ∧ sRem ≠ rC ∧ sRem ≠ rX ∧ sRem ≠ rT ∧ sRem ≠ rD ∧ sRem ≠ rN ∧
      sRem ≠ rSB ∧ sRem ≠ lenR)
    (hOut : ∀ i, KKeep lvlOut lenR i → KKeep lvlIn lenR i ∧ i ≠ sR ∧ i ≠ sRem)
    {t : Ty S} {E : KSerI lvlIn w enc lenR t [false]} (hE : KSerIT E) (π : List Bool) :
    KSerIT (kserListGen hlvl sR sRem h13 hsR_keep hsRem_keep hs_ne hsR_disj hsRem_disj hOut E π) := by
  intro ι spec _ _ M p o hb H R l acc hc
  obtain ⟨hnav, hrest0⟩ := blockAt_app hc rfl
  set o1 := o + (navCodeK π).length
  obtain ⟨hsetup, hrest1⟩ := blockAt_app
    (show BlockAt p o1
      ([.copy sR rR, .load sRem rX, .const rD 1, .bin .add rX rX rD, .load rR rX, .const rSB 0] ++
        (loopC (.eq sRem rSB) (o1 + 6) (listBodyK w lenR sRem E) ++
          (wrConstK w lenR false (o1 + 6 + (E.len + 27)) ++ [.copy rR sR]))) from hrest0)
    (rfl : ([RAMInstr.copy sR rR, .load sRem rX, .const rD 1, .bin .add rX rX rD,
      .load rR rX, .const rSB 0]).length = 6)
  simp only [List.length_cons, List.length_nil] at hrest1
  obtain ⟨hloop, hepi⟩ := blockAt_app hrest1
    (by simp [listBodyK_length] :
      (loopC (.eq sRem rSB) (o1 + 6) (listBodyK w lenR sRem E)).length = E.len + 27)
  obtain ⟨hfalse, hrestR⟩ := blockAt_app hepi
    (wrConstK_length w lenR false (o1 + 6 + (E.len + 27)))
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop
  rw [listBodyK_length] at hbr hj
  have hAfter : ∃ gAfter, DetBT (spec := spec) w M p o1 (E.len + 54)
      (fun c => KSerPre w enc lenR hb H R (.list t) l π acc (kListBits E.bits l).length c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      gAfter (fun _ _ => True) (6 + kListLoopT E.time l + 21)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (kListBits E.bits l).length)) := by
    refine detBT_point _ _ _ (fun c0 _ ⟨hc0, hX⟩ => ?_)
    set m0 := c0.data.mem
    set r0 := c0.data.regs
    set B₀ := r0 rC + wordsFor w (acc.length + (kListBits E.bits l).length) with hB₀
    let x := navFrom m0 R π
    let doneBits : ℕ → List Bool := fun k => (l.take k).flatMap fun a => true :: E.bits a
    let remBits : ℕ → List Bool := fun k =>
      ((l.drop k).flatMap fun a => true :: E.bits a) ++ [false]
    have hBitsSplit : ∀ k ≤ l.length,
        doneBits k ++ remBits k = kListBits E.bits l := by
      intro k _
      rw [kListBits_eq_flatMap, ← List.append_assoc, ← List.flatMap_append, List.take_append_drop]
    let LInv : ℕ → RAMCfg numRegs → Prop := fun j c =>
      j ≤ l.length ∧
      0 < x ∧ hb ≤ x ∧ x + 2 ≤ H ∧ m0 x = l.length ∧ Fits w l.length ∧
      H ≤ r0 rC ∧ r0 rR = R ∧
      (∀ k (hk : k < l.length),
        hb ≤ cellPtr m0 (m0 (x + 1)) k ∧ cellPtr m0 (m0 (x + 1)) k + 2 ≤ H ∧
        Repr w enc hb H m0 t (l.get ⟨k, hk⟩) (m0 (cellPtr m0 (m0 (x + 1)) k))) ∧
      c.data.regs sR = R ∧
      c.data.regs sRem = j ∧
      c.data.regs rSB = 0 ∧
      c.data.regs rR = cellPtr m0 (m0 (x + 1)) (l.length - j) ∧
      KWrPre w lenR (acc ++ doneBits (l.length - j)) (remBits (l.length - j)).length c ∧
      c.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ doneBits (l.length - j))) ∧
      (∀ i, KKeep lvlOut lenR i → i ≠ rR → c.data.regs i = r0 i)
    set qb := o1 + 6 + 1
    obtain ⟨hbT, hbRest1⟩ := blockAt_app hbody (wrConstK_length w lenR true qb)
    obtain ⟨hbE, hbAdv⟩ := blockAt_app hbRest1 (E.code_length (qb + 20))
    have hBodyEx : ∀ j, ∃ gBj, ∃ tBj,
        (∀ (hj : j < l.length), tBj = E.time l[l.length - (j + 1)] + 25) ∧
        DetBT (spec := spec) w M p qb (E.len + 25)
          (LInv (j + 1)) gBj (fun _ c' => LInv j c') tBj (fun _ => B₀) := by
      intro j
      by_cases hjlt : j < l.length
      · have hklt : l.length - (j + 1) < l.length := by omega
        set k := l.length - (j + 1)
        let elem := l[k]
        obtain ⟨gT0, hT0⟩ := wrConstK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 true
          (acc ++ doneBits k) qb hbT
        have hT1 := DetBT.of_detB_blockTouched hT0
          (wrConstK_blockTouched lenR h13 true (acc ++ doneBits k) qb hbT)
        obtain ⟨gE, hE1⟩ := hE.detBT (spec := spec) M p (qb + 20) hb H
          (cellPtr m0 (m0 (x + 1)) k) elem ((acc ++ doneBits k) ++ [true]) hbE
        have hbAdv' : BlockAt p (qb + (20 + E.len))
            [.const rD 1, .bin .add rR rR rD, .load rR rR, .bin .sub sRem sRem rD, .const rSB 0] :=
          (show qb + 20 + E.len = qb + (20 + E.len) by omega) ▸ hbAdv
        have hRemSplit : remBits k = true :: (E.bits elem ++ remBits (k + 1)) := by
          have hd : l.drop k = elem :: l.drop (k + 1) := List.drop_eq_getElem_cons hklt
          simp [remBits, hd, List.flatMap_cons, List.append_assoc]
        have hDoneNext : doneBits (k + 1) = doneBits k ++ (true :: E.bits elem) := by
          dsimp only [doneBits, elem]
          rw [List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList, List.flatMap_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hTotK : (acc ++ doneBits k).length + (remBits k).length =
            acc.length + (kListBits E.bits l).length := by
          have hb := congrArg List.length (hBitsSplit k (by omega))
          simp only [List.length_append] at hb ⊢
          omega
        have s1 := detBT_seq (hT1.mono
          (Pre' := LInv (j + 1))
          (Q' := fun c c' => LInv (j + 1) c ∧ KWrPost 0 w lenR (acc ++ doneBits k) [true] c c')
          (B' := fun _ => B₀)
          (fun _ hI => kWrPre_mono hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hRemSplit]; simp))
          (fun c _ hI hq => ⟨hI, hq⟩)
          (fun c _ hI => by
            have hrC0 : c.data.regs rC = r0 rC :=
              hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rC (kKeep_rC h13) (by decide)
            rw [hrC0]; simp only [hB₀]
            exact Nat.add_le_add_left
              (wordsFor_mono (by rw [← hTotK, hRemSplit]; simp)) _)
          le_rfl) hE1
          (fun c _ _ ⟨hI, hqT⟩ => by
            obtain ⟨_, _, _, _, _, _, hHC0, _, hCells, _, _, _, hRcur, hWpre, hMcur, hFr⟩ := hI
            have hrC0 : c.data.regs rC = r0 rC := hFr rC (kKeep_rC h13) (by decide)
            have hrR1 : (gT0 c).data.regs rR = cellPtr m0 (m0 (x + 1)) k :=
              (hqT.2.2 rR (kKeep_rR h13)).trans hRcur
            have hrC1 : (gT0 c).data.regs rC = r0 rC :=
              (hqT.2.2 rC (kKeep_rC h13)).trans hrC0
            have hm1 : ∀ a < H, (gT0 c).data.mem a = m0 a := by
              intro a ha
              rw [hqT.2.1, hrC0, hMcur, writeWords_below _ _ _ (by omega),
                writeWords_below _ _ _ (by omega)]
            obtain ⟨_, hcur2, hrepK⟩ := hCells k hklt
            have hag : AgreeOn hb H m0 (gT0 c).data.mem := fun a _ ha => hm1 a ha
            refine ⟨kWrPre_after_post h13
                (kWrPre_mono hWpre (by
                  rw [hRemSplit]
                  simp only [List.length_cons, List.length_append, List.length_nil]
                  omega)) hqT,
              hrR1, hrC1 ▸ hHC0, ⟨by simp; omega, trivial⟩, ?_⟩
            change Repr w enc hb H (gT0 c).data.mem t elem
              ((gT0 c).data.mem (cellPtr m0 (m0 (x + 1)) k))
            rw [hm1 _ (by omega)]
            exact Repr_stable (w := w) (enc := enc) hag t elem _ (by simpa [elem] using hrepK))
          (fun _ _ _ => le_rfl)
          (fun c _ _ ⟨hI, hqT⟩ => by
            have hrC0 : c.data.regs rC = r0 rC :=
              hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rC (kKeep_rC h13) (by decide)
            have hrC1 : (gT0 c).data.regs rC = r0 rC :=
              (hqT.2.2 rC (kKeep_rC h13)).trans hrC0
            rw [hrC1]; simp only [hB₀]
            exact Nat.add_le_add_left
              (wordsFor_mono (by rw [← hTotK, hRemSplit]; simp; omega)) _)
        have hAdv := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
          [.const rD 1, .bin .add rR rR rD, .load rR rR, .bin .sub sRem sRem rD, .const rSB 0]
          (qb + (20 + E.len)) 5
          (Pre := fun d2 => 0 < w ∧ d2.data.regs rR = cellPtr m0 (m0 (x + 1)) k ∧
            d2.data.regs sRem = j + 1 ∧ cellPtr m0 (m0 (x + 1)) k + 2 ≤ H ∧ H ≤ r0 rC ∧
            Fits w (cellPtr m0 (m0 (x + 1)) k + 1) ∧ Fits w j)
          (B := fun _ => B₀) hbAdv'
          (fun d2 ⟨hw0', hrR2, hsRem2, _, _, hcur1, hjF⟩ => by
            have h1w : Fits w 1 := fits_one hw0'
            have h0w : Fits w 0 := fits_of_le_w (Nat.zero_le w)
            simp only [SafeAll, Safe, exec, set_regs, RAMBinOp.eval, Function.update_self,
              Function.update_of_ne hsRem_disj.1, Function.update_of_ne hsRem_disj.2.2.2.2.1,
              Function.update_of_ne (by decide : rR ≠ rD),
              Function.update_of_ne (by decide : rD ≠ rR), hrR2, hsRem2, Nat.add_sub_cancel,
              h1w, h0w, hcur1, hjF, and_self])
          (fun d2 ⟨_, hrR2, _, hcur2, hHC0, _, _⟩ => by
            simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
              hrR2, hB₀]
            omega) rfl
        have s2 := detBT_seq s1 hAdv
          (fun c _ _ ⟨⟨hI, hqT⟩, hqE⟩ => by
            obtain ⟨_, _, _, _, _, hfL, hHC0, _, hCells, _, hRem, _, hRcur, hWpre, _, hFr⟩ := hI
            obtain ⟨_, hcur2, _⟩ := hCells k hklt
            set d2 := gE (gT0 c)
            have hrR2 : d2.data.regs rR = cellPtr m0 (m0 (x + 1)) k :=
              (hqE.2.2 rR (kKeep_rR h13)).trans ((hqT.2.2 rR (kKeep_rR h13)).trans hRcur)
            have hsRem2 : d2.data.regs sRem = j + 1 :=
              (hqE.2.2 sRem hsRem_keep).trans
                ((hqT.2.2 sRem (kKeep_anti (Nat.zero_le lvlIn) hsRem_keep)).trans hRem)
            have hrC0 : c.data.regs rC = r0 rC := hFr rC (kKeep_rC h13) (by decide)
            exact ⟨hWpre.wpos, hrR2, hsRem2, hcur2, hHC0,
              fits_mono (by omega) hWpre.fit, fits_mono (by omega) hfL⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        refine ⟨_, E.time elem + 25, fun _ => rfl,
          DetBT.len_eq (s2.mono (fun _ h => h) (fun c _ _ ⟨⟨⟨hI, hqT⟩, hqE⟩, _⟩ => ?_)
            (fun _ _ _ => le_rfl) (by omega)) (by omega)⟩
        obtain ⟨_, hx0, hxhb, hxH, hm0x, hfL, hHC0, hr0R, hCells, hsR0, hsRem0, _, hRcur,
          hWpre, hMcur, hFr⟩ := hI
        obtain ⟨_, hcur2, _⟩ := hCells k hklt
        have hrC0 : c.data.regs rC = r0 rC := hFr rC (kKeep_rC h13) (by decide)
        set d1 := gT0 c
        set d2 := gE d1
        have hrC1 : d1.data.regs rC = r0 rC := (hqT.2.2 rC (kKeep_rC h13)).trans hrC0
        have hrC2 : d2.data.regs rC = r0 rC := (hqE.2.2 rC (kKeep_rC h13)).trans hrC1
        have hrR2 : d2.data.regs rR = cellPtr m0 (m0 (x + 1)) k :=
          (hqE.2.2 rR (kKeep_rR h13)).trans ((hqT.2.2 rR (kKeep_rR h13)).trans hRcur)
        have hsR2 : d2.data.regs sR = R :=
          (hqE.2.2 sR hsR_keep).trans
            ((hqT.2.2 sR (kKeep_anti (Nat.zero_le lvlIn) hsR_keep)).trans hsR0)
        have hsRem2 : d2.data.regs sRem = j + 1 :=
          (hqE.2.2 sRem hsRem_keep).trans
            ((hqT.2.2 sRem (kKeep_anti (Nat.zero_le lvlIn) hsRem_keep)).trans hsRem0)
        have hMem2 : d2.data.mem =
            writeWords m0 (r0 rC) (packBits w (acc ++ doneBits (k + 1))) := by
          rw [hqE.2.1, hrC1, hqT.2.1, hrC0, hMcur]
          dsimp only [k]
          have hSub1 : (acc ++ doneBits (l.length - (j + 1))).length ≤
              ((acc ++ doneBits (l.length - (j + 1))) ++ [true]).length := by simp
          have hSub2 : ((acc ++ doneBits (l.length - (j + 1))) ++ [true]).length ≤
              (((acc ++ doneBits (l.length - (j + 1))) ++ [true]) ++ E.bits elem).length := by simp
          rw [writeWords_writeWords_le _ _ (packBits_length_mono hWpre.wpos hSub2),
            writeWords_writeWords_le _ _ (packBits_length_mono hWpre.wpos (le_trans hSub1 hSub2))]
          have heqB : ((acc ++ doneBits k) ++ [true]) ++ E.bits elem =
              acc ++ doneBits (k + 1) := by
            rw [hDoneNext]; simp [List.append_assoc]
          exact congrArg (writeWords m0 (r0 rC) ∘ packBits w) heqB
        have hNextCell : d2.data.mem (cellPtr m0 (m0 (x + 1)) k + 1) =
            cellPtr m0 (m0 (x + 1)) (k + 1) := by
          rw [hMem2, writeWords_below _ _ _ (by omega)]
          exact cellPtr_step_local m0 k (m0 (x + 1))
        set d3 := execs [.const rD 1, .bin .add rR rR rD, .load rR rR,
          .bin .sub sRem sRem rD, .const rSB 0] d2
        have hk1 : l.length - j = k + 1 := by omega
        refine ⟨by omega, hx0, hxhb, hxH, hm0x, hfL, hHC0, hr0R, hCells, ?_, ?_, ?_, ?_,
          ?_, ?_, fun i hi hiR => ?_⟩
        · simp [d3, exec, set_regs, hsR_disj.2.2.2.2.1, hsR_disj.1, hs_ne,
            hsR_disj.2.2.2.2.2.2.1, hsR2]
        · simp [d3, exec, set_regs, RAMBinOp.eval, hsRem_disj.2.2.2.2.1, hsRem_disj.1,
            hsRem_disj.2.2.2.2.2.2.1, hsRem2]
        · simp [d3, exec, set_regs]
        · rw [hk1]
          simp [d3, exec, set_regs, RAMBinOp.eval, hsRem_disj.1.symm, hrR2, hNextCell]
        · rw [hk1]
          have hL3 : d3.data.regs lenR = (acc ++ doneBits (k + 1)).length := by
            have hLD : lenR ≠ rD := lenR_ne h13 (by decide)
            have hLR : lenR ≠ rR := lenR_ne h13 (by decide)
            have hLSB : lenR ≠ rSB := lenR_ne h13 (by decide)
            have hEq3 : d3.data.regs lenR = d2.data.regs lenR := by
              simp [d3, exec, set_regs, hLD, hLR, hsRem_disj.2.2.2.2.2.2.2.symm, hLSB]
            rw [hEq3, hqE.1, hDoneNext]; simp [List.append_assoc]
          have hC3 : d3.data.regs rC = r0 rC := by
            simp [d3, exec, set_regs, hsRem_disj.2.1.symm, hrC2]
          have hM3 : d3.data.mem =
              writeWords m0 (r0 rC) (packBits w (acc ++ doneBits (k + 1))) := by
            simpa [d3, exec] using hMem2
          refine ⟨hWpre.wpos, ?_, hL3, ?_⟩
          · rw [hM3, hC3]; exact wordsAt_writeWords _ _ _
          · rw [hC3]
            have hSum : (acc ++ doneBits (k + 1)).length + (remBits (k + 1)).length =
                (acc ++ doneBits (l.length - (j + 1))).length +
                  (remBits (l.length - (j + 1))).length := by
              change (acc ++ doneBits (k + 1)).length + (remBits (k + 1)).length =
                (acc ++ doneBits k).length + (remBits k).length
              rw [hDoneNext, hRemSplit]; simp [List.length_append]; omega
            rw [Nat.add_assoc, hSum, ← Nat.add_assoc, ← hrC0]; exact hWpre.fit
        · rw [hk1]; simpa [d3, exec] using hMem2
        · obtain ⟨hiIn, hiSR, hiSRem⟩ := hOut i hi
          have hiD : i ≠ rD := hi.2.2.1
          have hiSB : i ≠ rSB := hi.2.2.2.2.1
          have h32 : d3.data.regs i = d2.data.regs i := by
            simp [d3, exec, hiD, hiR, hiSRem, hiSB]
          rw [h32, hqE.2.2 i hiIn, hqT.2.2 i (kKeep_anti (Nat.zero_le lvlIn) hiIn),
            hFr i hi hiR]
      · refine ⟨id, 0, fun h => absurd h hjlt, ?_⟩
        exact (detBT_vac (spec := spec) (w := w) (M := M) (p := p) _ (E.len + 25) 0 id
          (fun _ c' => LInv j c') (fun _ => B₀)).mono
          (fun _ hI => absurd (Nat.lt_of_succ_le hI.1) hjlt)
          (fun _ _ hI _ => absurd (Nat.lt_of_succ_le hI.1) hjlt)
          (fun _ _ hI => absurd (Nat.lt_of_succ_le hI.1) hjlt) le_rfl
    choose gBj tBj htBj_lt hBj using hBodyEx
    have hLoop := detBT_loop_sum (spec := spec) (w := w) (M := M) (p := p)
      (o := o1 + 6) (lb := E.len + 25) (.eq sRem rSB) LInv B₀
      hbr hj
      (fun _ _ pc' hI => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13', h14, h15, h16⟩ := hI
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13',
          kWrPre_goto pc' h14, h15, h16⟩)
      (fun _ _ hI => by simp [condHolds, hI.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.1])
      (fun _ _ _ hI => by
        simp [condHolds, hI.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.1])
      hBj l.length
    have hLoopTime : loopTSum tBj l.length = kListLoopT E.time l := by
      have hdrop : ∀ j ≤ l.length,
          loopTSum tBj j = kListLoopT E.time (l.drop (l.length - j)) := by
        intro j hjle
        induction j with
        | zero => simp [loopTSum, kListLoopT]
        | succ j ih =>
            have hjlt : j < l.length := Nat.lt_of_succ_le hjle
            have hklt : l.length - (j + 1) < l.length := by omega
            have hd : l.drop (l.length - (j + 1)) =
                l[l.length - (j + 1)] :: l.drop (l.length - j) := by
              rw [show l.length - j = (l.length - (j + 1)) + 1 by omega]
              exact List.drop_eq_getElem_cons hklt
            rw [loopTSum, htBj_lt j hjlt, ih (by omega), hd, kListLoopT]
      simpa using hdrop l.length le_rfl
    have hSet := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
      [.copy sR rR, .load sRem rX, .const rD 1, .bin .add rX rX rD, .load rR rX, .const rSB 0]
      o1 6 (Pre := fun c => c = c0) (B := fun _ => B₀) hsetup
      (fun c ec => by
        subst c
        obtain ⟨_, _, hxH, _⟩ := hc0.repr
        have h1w : Fits w 1 := fits_one hc0.wrPre.wpos
        have h0w : Fits w 0 := fits_of_le_w (Nat.zero_le w)
        have hx1 : Fits w (navFrom c0.data.mem R π + 1) := fits_mono (by omega) hc0.fitsH
        dsimp only [r0, m0] at hX
        simp [SafeAll, Safe, exec, set_regs, RAMBinOp.eval, hsR_disj.2.2.1.symm,
          hsRem_disj.2.2.1.symm, hX, h1w, h0w, hx1])
      (fun c ec => by
        subst c
        obtain ⟨_, _, hxH, _⟩ := hc0.repr
        have hHC := hc0.hpLeC
        dsimp only [r0, m0] at hX
        simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
          hsR_disj.2.2.1.symm, hsRem_disj.2.2.1.symm, hX, hB₀, r0]
        omega) rfl
    have hSL := detBT_seq hSet hLoop
      (fun c _ ec _ => by
        subst c
        dsimp only [r0, m0] at hX
        obtain ⟨hx0, hxhb, hxH, hm0x, hfL, hCells⟩ := hc0.repr
        set cs := execs [.copy sR rR, .load sRem rX, .const rD 1, .bin .add rX rX rD,
          .load rR rX, .const rSB 0] c0
        have hLC : cs.data.regs lenR = acc.length := by
          have hLD : lenR ≠ rD := lenR_ne h13 (by decide)
          have hLX : lenR ≠ rX := lenR_ne h13 (by decide)
          have hLR : lenR ≠ rR := lenR_ne h13 (by decide)
          have hLSB : lenR ≠ rSB := lenR_ne h13 (by decide)
          simp [cs, exec, set_regs, hsR_disj.2.2.2.2.2.2.2.symm, hsRem_disj.2.2.2.2.2.2.2.symm,
            hLD, hLX, hLR, hLSB, hc0.wrPre.len]
        have hCC : cs.data.regs rC = c0.data.regs rC := by
          simp [cs, exec, set_regs, hsR_disj.2.1.symm, hsRem_disj.2.1.symm]
        refine ⟨le_rfl, hx0, hxhb, hxH, hm0x, hfL, hc0.hpLeC, hc0.root, hCells, ?_, ?_,
          by simp [cs, exec, set_regs], ?_, ?_, ?_, fun i hi hiR => ?_⟩
        · simp [cs, exec, set_regs, hs_ne, hsR_disj.2.2.2.2.1,
            hsR_disj.2.2.1, hsR_disj.1, hsR_disj.2.2.2.2.2.2.1, hc0.root]
        · simp [cs, exec, set_regs, hsRem_disj.2.2.2.2.1, hsRem_disj.2.2.1,
            hsRem_disj.1, hsRem_disj.2.2.2.2.2.2.1, hsR_disj.2.2.1.symm, hX, hm0x]
        · simp [cs, exec, set_regs, RAMBinOp.eval, hsR_disj.2.2.1.symm,
            hsRem_disj.2.2.1.symm, hX, cellPtr, x, m0]
        · simp only [Nat.sub_self, doneBits, List.take_zero, List.flatMap_nil, List.append_nil,
            remBits, List.drop_zero, ← kListBits_eq_flatMap]
          have hmCS : cs.data.mem = c0.data.mem := by simp [cs, exec]
          exact ⟨hc0.wrPre.wpos, by rw [hmCS, hCC]; exact hc0.wrPre.words, hLC,
            by rw [hCC]; exact hc0.wrPre.fit⟩
        · simp only [Nat.sub_self, doneBits, List.take_zero, List.flatMap_nil, List.append_nil]
          simpa [cs, exec] using (writeWords_self hc0.wrPre.words).symm
        · obtain ⟨_, hiSR, hiSRem⟩ := hOut i hi
          simp [cs, exec, set_regs, hiSR, hiSRem, hi.2.2.1, hi.1, hiR, hi.2.2.2.2.1, r0])
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hfalse' : BlockAt p (o1 + (6 + (E.len + 27)))
        (wrConstK w lenR false (o1 + (6 + (E.len + 27)))) := by
      simpa [Nat.add_assoc] using hfalse
    have hrestR' : BlockAt p (o1 + ((6 + (E.len + 27)) + 20)) [RAMInstr.copy rR sR] := by
      simpa [Nat.add_assoc] using hrestR
    obtain ⟨_, hF0⟩ := wrConstK_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 false
      (acc ++ doneBits l.length) (o1 + (6 + (E.len + 27))) hfalse'
    have hF := DetBT.of_detB_blockTouched hF0
      (wrConstK_blockTouched lenR h13 false (acc ++ doneBits l.length) _ hfalse')
    have hRestR := detBT_straightN (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.copy rR sR] (o1 + ((6 + (E.len + 27)) + 20)) 1
      (Pre := fun _ => True) (B := fun _ => B₀) hrestR'
      (fun _ _ => by simp [SafeAll, Safe])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow]) rfl
    have hSLF := detBT_seq (DetBT.len_eq hSL (by omega : 6 + (E.len + 25 + 2) = 6 + (E.len + 27)))
      hF
      (fun _ _ _ ⟨_, hI0⟩ =>
        kWrPre_mono (by simpa only [Nat.sub_zero] using hI0.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (by simp [remBits]))
      (fun _ _ _ => le_rfl)
      (fun _ _ _ ⟨_, hI0⟩ => by
        have hrC0 : _ = r0 rC :=
          hI0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rC (kKeep_rC h13) (by decide)
        rw [hrC0]; simp only [hB₀]
        have hBitsEq : (acc ++ doneBits l.length) ++ [false] = acc ++ kListBits E.bits l := by
          rw [List.append_assoc, kListBits_eq_flatMap]; simp [doneBits]
        exact Nat.add_le_add_left
          (wordsFor_mono (by
            have hb := congrArg List.length hBitsEq
            simp only [List.length_append, List.length_singleton] at hb ⊢
            omega)) _)
    have hSLFR := detBT_seq hSLF hRestR
      (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    exact ⟨_, DetBT.len_eq (hSLFR.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => le_rfl) (by rw [hLoopTime])) (by omega)⟩
  obtain ⟨_, hAfter'⟩ := hAfter
  exact blockTouched_after_navK h13 hnav hAfter'.toBlockExitsTouched

theorem kserListInner_t (h13 : 13 ≤ lenR.val) {t : Ty S}
    {E : KSerI 0 w enc lenR t [false]} (hE : KSerIT E) (π : List Bool) :
    KSerIT (kserListInner h13 E π) :=
  kserListGen_t (Nat.zero_le 1) rWR rI h13 (kKeep0_rWR h13) (kKeep0_rI h13) (by decide) _ _ _ hE π

theorem kserListOuter_t (h13 : 13 ≤ lenR.val) {t : Ty S}
    {E : KSerI 1 w enc lenR t [false]} (hE : KSerIT E) (π : List Bool) :
    KSerIT (kserListOuter h13 E π) :=
  kserListGen_t (by decide : 1 ≤ 2) rONE rZ h13 (kKeep1_rONE h13) (kKeep1_rZ h13) (by decide) _ _
    _ hE π

theorem kFlatSer_t (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool),
      KSerIT (kFlatSer (w := w) (enc := enc) h13 t h π)
  | .base b, _, π => kserBase_t h13 b π
  | .unit, _, π => kserUnit_t π
  | .bool, _, π => kserBool_t h13 π
  | .nat, _, π => kserNat_t h13 π
  | .opt t, h, π => kserOpt_t h13 (kFlatSer_t h13 t h (π ++ [false]))
  | .prod t u, h, π =>
      kserProd_t h13 (kFlatSer_t h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]))
        (kFlatSer_t h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .sum t u, h, π =>
      kserSum_t h13 (kFlatSer_t h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]))
        (kFlatSer_t h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .list _, h, _ | .tbl _, h, _ => Bool.noConfusion h

end KSerCombinatorsTouched

section RawHaltsUpgraders

/-- Per-query answer-bounded phase halting along `supportWhere (ShortAnsAt spec ansW)` **without**
the `c.touched.card ≤ S` clause (upgraded to `RAMPhaseHaltsAt` / `RAMPhaseHaltsStepAt` once
`∀ a ∈ c.touched, a < B` and `B ≤ S` are discharged). -/
@[expose] def RAMPhaseRawHaltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (T Q : ℕ)
    (ansW : spec.Domain → ℕ)
    (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∀ v ∈ supportWhere (ShortAnsAt spec ansW) (ramRunPhase (spec := spec) w M p T snap bs),
    ∃ out c, v = some (out, c) ∧ c.time ≤ T ∧ c.queries ≤ Q ∧ post out ⟨c.data, c.touched⟩

/-- Upgrade `RAMPhaseRawHaltsAt` + `∀ a ∈ c_end.touched, a < B` (`B ≤ bankSize`) to
`UnboundedAssembly.RAMPhaseHaltsAt`. -/
theorem ramPhaseRawHaltsAt_to_ramPhaseHaltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q B bankSize : ℕ} {M : RAMMacros} {ansW : spec.Domain → ℕ}
    {p : RAMProgram r} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hB : B ≤ bankSize)
    (hRaw : RAMPhaseRawHaltsAt spec w M p T Q ansW post snap bs)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere (ShortAnsAt spec ansW)
        (ramRunPhase (spec := spec) w M p T snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    RAMPhaseHaltsAt spec w M p T Q bankSize ansW post snap bs := by
  intro o ho
  rw [supportAnsAt_eq_supportWhere] at ho
  obtain ⟨out, c, rfl, ht, hq, hp⟩ := hRaw o ho
  exact ⟨out, c, rfl, ht, hq, touched_card_le_of_lt (hTch ho) hB, hp⟩

/-- Direct bridge from `RAMPhaseRawHaltsAt` + `supportWhere` touched `< B` (`B ≤ bankSize`) to
`_root_.MainSecurity.RAMPhaseHaltsStepAt`. -/
theorem ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q B bankSize : ℕ} {ansW : spec.Domain → ℕ}
    {p : RAMProgram r} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hw : 0 < w)
    (hNE : ShortAnsNonemptyAt spec ansW)
    (hB : B ≤ bankSize)
    (hRaw : RAMPhaseRawHaltsAt spec w RAMMacros.none p T Q ansW post snap bs)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere (ShortAnsAt spec ansW)
        (ramRunPhase (spec := spec) w RAMMacros.none p T snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    RAMPhaseHaltsStepAt spec w p T Q bankSize ansW
      (fun s => ∀ a ∈ s, a < bankSize)
      (fun out snap' => post out snap' ∧ ∀ a ∈ snap'.touched, a < B) snap bs :=
  ramPhaseHaltsAt_to_ramPhaseHaltsStepAt spec hw hNE hB
    (ramPhaseRawHaltsAt_to_ramPhaseHaltsAt spec hB hRaw hTch) hTch

/-- `RAMPhaseRawHaltsAt` transports forward along a `WireIso`. -/
theorem ramPhaseRawHaltsAt_wireIso {ιS ιS' : Type} {S₀ : OracleSpec ιS} {S' : OracleSpec ιS'}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]
    (e : WireIso S₀ S') {r w T Q : ℕ} {M : RAMMacros}
    {p : RAMProgram r} {ansW : S'.Domain → ℕ}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseRawHaltsAt S₀ w M p T Q (ansW ∘ e.toQ) post snap bs) :
    RAMPhaseRawHaltsAt S' w M p T Q ansW post snap bs := by
  intro o ho
  rw [ramRunPhase_transport e] at ho
  exact h o (supportWhere_wireIso_subset e
    (ShortAnsAt S₀ (ansW ∘ e.toQ)) (ShortAnsAt S' ansW)
    (fun q a ha => (shortAnsAt_wireIso_iff e ansW q a).mp ha) _ ho)

/-- One-shot `RAMPhaseRawHaltsAt` builder from query-conditioned `PhaseOKG` + `WireIso`
(requires NO touched bound!). -/
theorem ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso {S₀ : Sig} {O : Ops S₀} {ι ιW : Type}
    {T₀ : OracleSpec ι} {I : Iface S₀ T₀} {W : OracleSpec ιW}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W)
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel Q : ℕ) (ansW : W.Domain → ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hQfit : compQFit Ans Q_dom cm ρ)
    (hPA : ∀ g x y, Q_dom g x →
      ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hQ : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hPost : ∀ out (s : RAMSnapshot numRegs) v,
      v ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (wireEval cm ρ) →
      v ∈ gsupp I Ans (wireEval cm ρ) →
      Rel (out, s) (m v) → post out s) :
    RAMPhaseRawHaltsAt W w M p fuel Q ansW post snap bs := by
  refine ramPhaseRawHaltsAt_wireIso e fun o ho => ?_
  obtain ⟨out, c, hsome, htime, hq, v, hvW, hvg, hrel⟩ :=
    phaseOKG_q_where_halts_queries w M enc Ans Q_dom p fuel snap bs cm ρ m Rel hOK hQfit
      (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA o ho
  exact ⟨out, c, hsome, htime, hq.trans hQ, hPost out ⟨c.data, c.touched⟩ v hvW hvg hrel⟩

/-- One-shot `RAMPhaseRawHaltsAt` builder from `PhaseOKG` + `WireIso`. -/
theorem ramPhaseRawHaltsAt_of_phaseOKG_wireIso {S₀ : Sig} {O : Ops S₀} {ι ιW : Type}
    {T₀ : OracleSpec ι} {I : Iface S₀ T₀} {W : OracleSpec ιW}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W)
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (p : RAMProgram numRegs) (fuel Q : ℕ) (ansW : W.Domain → ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hQ : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hPost : ∀ out (s : RAMSnapshot numRegs) v,
      v ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (wireEval cm ρ) →
      v ∈ gsupp I Ans (wireEval cm ρ) →
      Rel (out, s) (m v) → post out s) :
    RAMPhaseRawHaltsAt W w M p fuel Q ansW post snap bs := by
  refine ramPhaseRawHaltsAt_wireIso e fun o ho => ?_
  obtain ⟨out, c, hsome, htime, hq, v, hvW, hvg, hrel⟩ :=
    phaseOKG_where_halts_queries w M enc Ans p fuel snap bs cm ρ m Rel hOK
      (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA o ho
  exact ⟨out, c, hsome, htime, hq.trans hQ, hPost out ⟨c.data, c.touched⟩ v hvW hvg hrel⟩

theorem nativeRC_phases_haltStep_of_raw_halts {ιW : Type} (W_chal : OracleSpec ιW)
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {w B bankSize qFuel : ℕ} {ansW : W_chal.Domain → ℕ}
    (hw : 0 < w) (hNE : ShortAnsNonemptyAt W_chal ansW) (hB : B ≤ bankSize)
    {pInit pHandle pFinish : RAMProgram numRegs}
    {tInit tHandle tFinish qInit qHandle qFinish : ℕ}
    {St : Type} {Inv : ℕ → RAMSnapshot numRegs → St → Prop}
    {PostInit : List Bool → St → Prop}
    {Q_in : List Bool → Prop}
    {PostStep : List Bool → List Bool → St → St → Prop}
    {InFin : List Bool → Prop}
    {PostFin : List Bool → St → List Bool → Prop}
    {bsInit : List Bool}
    (hInitH : RAMPhaseRawHaltsAt W_chal w RAMMacros.none pInit tInit qInit ansW
      (fun out snap => ∃ s, PostInit out s ∧ Inv qFuel snap s)
      (RAMSnapshot.empty numRegs) bsInit)
    (hInitT : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w RAMMacros.none pInit tInit
          (RAMSnapshot.empty numRegs) bsInit) →
      ∀ a ∈ c_end.touched, a < B)
    (hStepH : ∀ {n : ℕ} (_hn : n < qFuel) {snap : RAMSnapshot numRegs} {s : St}
        (_hinv : Inv (n + 1) snap s) {bs : List Bool} (_hq : Q_in bs),
      RAMPhaseRawHaltsAt W_chal w RAMMacros.none pHandle tHandle qHandle ansW
        (fun out snap' => ∃ s', PostStep bs out s s' ∧ Inv n snap' s') snap bs)
    (hStepT : ∀ {n : ℕ} (_hn : n < qFuel) {snap : RAMSnapshot numRegs} {s : St}
        (_hinv : Inv (n + 1) snap s) (_htch : ∀ a ∈ snap.touched, a < B)
        {bs : List Bool} (_hq : Q_in bs) {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w RAMMacros.none pHandle tHandle snap bs) →
      ∀ a ∈ c_end.touched, a < B)
    (hFinH : ∀ {n : ℕ} (_hn : n ≤ qFuel) {snap : RAMSnapshot numRegs} {s : St}
        (_hinv : Inv n snap s) {bs : List Bool} (_hb : InFin bs),
      RAMPhaseRawHaltsAt W_chal w RAMMacros.none pFinish tFinish qFinish ansW
        (fun out _ => PostFin bs s out) snap bs)
    (hFinT : ∀ {n : ℕ} (_hn : n ≤ qFuel) {snap : RAMSnapshot numRegs} {s : St}
        (_hinv : Inv n snap s) (_htch : ∀ a ∈ snap.touched, a < B)
        {bs : List Bool} (_hb : InFin bs) {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w RAMMacros.none pFinish tFinish snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    let InvT := fun n snap s => Inv n snap s ∧ ∀ a ∈ snap.touched, a < B
    RAMPhaseHaltsStepAt W_chal w pInit tInit qInit bankSize ansW
      (fun s => ∀ a ∈ s, a < bankSize)
      (fun out snap => ∃ s, PostInit out s ∧ InvT qFuel snap s)
      (RAMSnapshot.empty numRegs) bsInit ∧
    (∀ {n : ℕ} (_hn : n < qFuel) {snap : RAMSnapshot numRegs} {s : St}
        (_hinvT : InvT (n + 1) snap s) {bs : List Bool} (_hq : Q_in bs),
      RAMPhaseHaltsStepAt W_chal w pHandle tHandle qHandle bankSize ansW
        (fun s => ∀ a ∈ s, a < bankSize)
        (fun out snap' => ∃ s', PostStep bs out s s' ∧ InvT n snap' s') snap bs) ∧
    (∀ {n : ℕ} (_hn : n ≤ qFuel) {snap : RAMSnapshot numRegs} {s : St}
        (_hinvT : InvT n snap s) {bs : List Bool} (_hb : InFin bs),
      RAMPhaseHaltsStepAt W_chal w pFinish tFinish qFinish bankSize ansW
        (fun s => ∀ a ∈ s, a < bankSize)
        (fun out _ => PostFin bs s out) snap bs) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ramPhaseHaltsStepAt_mono_post_sess W_chal
      (fun _ _ ⟨⟨s, hp, hi⟩, ht⟩ => ⟨s, hp, hi, ht⟩)
      (ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt W_chal hw hNE hB hInitH hInitT)
  · intro n hn snap s ⟨hinv, htch⟩ bs hq
    exact ramPhaseHaltsStepAt_mono_post_sess W_chal
      (fun _ _ ⟨⟨s', hp, hi⟩, ht⟩ => ⟨s', hp, hi, ht⟩)
      (ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt W_chal hw hNE hB
        (hStepH hn hinv hq) (hStepT hn hinv htch hq))
  · intro n hn snap s ⟨hinv, htch⟩ bs hb
    exact ramPhaseHaltsStepAt_mono_post_sess W_chal
      (fun _ _ ⟨hp, _⟩ => hp)
      (ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt W_chal hw hNE hB
        (hFinH hn hinv hb) (hFinT hn hinv htch hb))

end RawHaltsUpgraders

end Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer
