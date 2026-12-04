/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFChalAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Templates.Tables
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.Bits
import Computational.Proofs.WordRAM.Native.BitsRd
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesList
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.Codec
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Words
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Touched.Phase
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.BitsWrAux
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.LeafSpec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps

/-!
# SessionTouchedSlices34Clamp — clamped/tight deserializers and shared Fig8/OuterDF query combinators

**Not trusted.** Split sub-module of `SessionTouchedSlices34` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Abstract (SessPrimBundle sessPrimAnsBudget sessionIOBound sessionTimeH
  sessionWireMin)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG SessG advWire gameOf
  sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMBinOp RAMCfg RAMCond
  RAMData RAMInstr RAMMacros RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt TransducerWireSpec ansBudgetSum natToBits packBits ramRunPhase wordBits
  wordsFor writeWords)
open _root_.MainSecurity.RAMBound (nativeWire)
open _root_.ReductionDsl (AtomicPureOp B BV256 Comp CostedReduction Env Expr FSAEADTag GameCodec
  GhostStT Iface Ops PK PlainT PtT SMTag SMTagDF Sig Ty atomicFig8Ops atomicPureOps
  atomicSessionOps atomicSig ckaStOfV ckaStT ckaTargetIface e2eSessionCodec emptyOps fig8CtOfV
  fig8CtT fig8SmCodec fig8SmCodecDF fig8SmIface fig8SmIfaceDF fig8StOfV fig8StT fsRecvStOfV
  fsRecvStT fsRrDec fsRrT fsSendStOfV fsSendStT fsaeadHeaderIface lctOfV lctT lpubOfV lpubT
  prngTargetIface recvResultDec recvResultT smQT smQenc smRT smRrDec smRrT)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG RedGenOK1 compileRedB)
open Computational.Proofs.WordRAM.Compile.Compose (ExprOK.mono_time FinPost seq_det)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK blockAt_cast compileExpr
  exprExtra exprLen exprReq foldrX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW Repr Slots ValFitsW
  cellPtr exprFitsW gsupp numRegs regFp regHp tblWord trieFind triePathBelow wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree det_ite_false det_ite_true det_of
  det_seq det_straight det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all desOptArmP
  desOptArmP_facts desProdP1 desProdP1_facts desProdP1_safe desProdP2 desProdP2_facts
  desProdP2_safe desRestoreR desRestoreR_facts desRestoreR_safe desSumArmP desSumArmP_facts)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (NavIn fits_mono navCode navCode_data
  navCode_safe navFrom navFrom_append navIn_append rC rD rI rN rONE rR rSB rT rWR rX rZ set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq det_param iteC iteC_parts sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app det_point)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK DesPre Hmax InOK InvN LayoutOK
  blockSpec_choose finLoadCode pairLoadCode pairLoadCode_exec ramLoad_eq regC regLen regOut
  regSt regT regX serPreCode serPreCode_exec serPreCode_safe stStoreCode)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_mono Repr_stable Repr_transfer
  Repr_update Safe SafeAll exec execs execs_pc loadSlot storeSlot straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (PrimOKC.mono_time TailPost TailPre envHead
  envHead_cons framePre_head qSeg1 qSeg1_exec qSeg1_length qSeg1_safe qSeg4_exec qSeg4_safe
  queryCfg_regs_ne queryCfg_regs_outLen regD regQ unpackWords_writeWords_packBits
  unpackWords_writeWords_take wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN DesFPreN codeQueryN codeQueryN_length
  qSeg3N qSeg3N_exec qSeg3N_safe)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK CompOKG)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (bind_keyC)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length)
open Computational.Proofs.WordRAM.Compile.Templates.Tables (trieFind_step triePathBelow_le
  triePathBelow_step)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8DFG_domain
  lawful_fig8G_domain lawful_fsG_domain lawful_primAdd_domain)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append bitsAt_of_packBits_append)
open Computational.Proofs.WordRAM.Native.BitsRd (rdFixOK)
open Computational.Proofs.WordRAM.Native.BitsWr (fits_of_le_w fits_one lenR_ne loopC_parts wrConstOK)
open Computational.Proofs.WordRAM.Native.Code (BitsAt loopC loopC_length rdFix rdFix_length rdNat
  rdNat_length wrConst wrConst_length)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag rdAll)
open Computational.Proofs.WordRAM.Native.DesComb (arm_core layEnc_opt_none layEnc_opt_some
  layEnc_prod layEnc_sum_inl layEnc_sum_inr ndesOpt ndesProd ndesSum prod_core tag_read)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono ndes_cost tagK
  wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.DesFOKN (NwRegs bitsAt_norm div_le_wordsFor div_split nwP
  nwP_facts nwP_length nwP_safe)
open Computational.Proofs.WordRAM.Native.DesI (NDesI NDesPost NDesPre NScratch bitsAt_frame
  fixBits_one_bool nscr_ne rdPre_of rdPre_prefix)
open Computational.Proofs.WordRAM.Native.DesList (encPre encPre_take_succ flag_read layEncList_head
  layEncList_split loopT_tBL nhp nhp_ge nhp_ge_idx nhp_le nhp_length nhp_succ nhp_zero nlAlloc nlB1
  nlB1_facts nlB1_safe nlB2 nlB2_facts nlB2_safe nlPre nlPre_facts nlPre_safe nprev nprev_bounds
  tBL)
open Computational.Proofs.WordRAM.Native.DesTag (NTagI TagLay.depth idx_inl idx_inr idx_le_depth
  tagPay_inl tagPay_inr tagPay_one)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay TagOK fixBits layEnc layEncList tagPay)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPost RdPre WrPost WrPre)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI NSerPre SerKeepN nserPre_after_nav
  nserPre_after_post nwSerCode nwSerCode_length nwSerPre nwSerPre_facts nwSerPre_length
  nwSerPre_safe nwSer_serFOK serKeepN_regFp_regQ serKeepN_regOut_regQ serKeepN_regSt_regQ
  wrPre_after_post wrPre_goto wrPre_mono)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl ckaCod_adm fsaeadHeaderCod_adm
  grpCod_adm grpCod_layEnc prngCod_adm sLay_ckaSt_layEnc sLay_fig8Ct_layEnc sLay_fsRecvSt_layEnc
  sLay_fsRr_layEnc sLay_fsSendSt_layEnc sLay_lct_layEnc sLay_lpub_layEnc sLay_opt_map_layEnc
  sLay_smRr_layEnc spqrCod_adm spqrCod_layEnc symCod_adm symCod_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt sLayPtDesCode
  sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc sLayPt_layEnc_eq_sLay sLayPt_layOK sLayPt_layW)
open Computational.Proofs.WordRAM.Native.SessQuerySer (ckaChalSer ckaChalSer_bits_inr curveOpDomSer
  curveOpDomSer_bits encode_boolToParty fig8SmChalSer fig8SmChalSer_bits_inr fig8SmDFChalSer
  fig8SmDFChalSer_bits_inr flatSer flatSer_bits flatSer_time_le flatTimeConst fsaeadHeaderChalSer
  fsaeadHeaderChalSer_bits_inr grpOpDomSer grpOpDomSer_bits lawful_wireBij_domCodec
  length_lt_layEncList mem_layEnc_le_layEncList prngChalSer prngChalSer_bits_inr ptDecDomSer
  ptDecDomSer_bits ptEncDomSer ptEncDomSer_bits regQ_ge13 sEnc_eq_aEnc samplePtDomSer
  samplePtDomSer_bits spqrFlatOpDomSer spqrFlatOpDomSer_bits spqrOpFlat symOpDomSer symOpDomSer_bits
  tyFlat tyFlat_noTbl)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data queryCfg queryIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched BlockTouched ExtOKOnT
  ExprOKT GenOKT InstrTouchedBelow InstrsTouchedBelow TouchedBelow blockExitsTouched_of_blockSpec
  blockExitsTouched_of_det blockExitsTouched_seq_of_left isSimpleAll simple_blockExitsTouched
  simple_blockTouched touchedBelow_of_blockSpec)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (concreteCompMapCfmCode_okHT)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (asmExtOKCHaltOn compileExpr_okT
  loopBase_extOKOnT)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesFOKT DesOKT DetBT
  DetBT.of_detB_blockTouched SerFOKT detBT_ite_false detBT_ite_true detBT_loopK detBT_param
  detBT_point detBT_seq detBT_straight navCode_instrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT NDesIT NSerIT NTagIT
  arm_coreQ_BT ndes_desFOKNT ndes_desFOKNT' ndes_t ntag_t nwSer_serFOKT rdFix_blockTouched
  rdNat_blockTouched tag_read_BT wrConst_detBT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (SerNatOKPT
  finishPCN_touched_where glue_suf_spec_touched handlePCN_touched_where initPCN_touched_where
  serNatOKPT_of_flatSer serNatOKPT_of_nwSerCode)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (AGuardTagHT ckaChalSer_t curveOpDomSer_t
  fig8SmChalSer_t fig8SmDFChalSer_t fsaeadHeaderChalSer_t grpOpDomSer_t lenGuardTagOK_HT
  prngChalSer_t ptDecDomSer_t ptEncDomSer_t queryAfterHead_exitsHT queryTailN_exitsHT
  sLayPt_desFOKNT_of_fits samplePtDomSer_t sessFlatSer_t spqrFlatOpDomSer_t symOpDomSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (BlockExitsHaltTouchedWhere
  BlockHaltTouchedWhere CompOKGHT ExtOKCHaltOn GenOKCHT PrimOKCHT QueryCodeOKOnHT
  blockExitsHaltTouchedWhere_of_det blockExitsHaltTouchedWhere_seq
  simple_blockExitsHaltTouchedWhere)
open Computational.Proofs.WordRAM.Session.DynIdBase (dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8Dst dynFig8FB dynFig8HB
  dynFig8SmCodecCode dynFig8SmDFCodecCode dynFig8XF dynFig8XI dynFig8XS)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (NDesCap clampCr clampCrRaw
  clampNat clampNat_eq_self clampRegCode codeQueryNPost
  crPostExpr emptyLoopBase_extOK encode_nat_length_eq fig8CapNat fig8Cod_adm_ne_cr fig8CrRawStT
  fig8CrRawT fig8CrRawT_adm fig8DFCod_adm_ne_cr fsCapNat
  layEnc_clampNat_length_le natLeavesLt_clampNat
  ndesListCap ndesNatCap ndesOptCap ndesProdCap ndesSumCap ofCrRaw ofCrRawSt sLayPtCap
  sLayPtDesCodeCap sLayPtDesCodeCap_length sLayPtDesLenCap sLayPt_desFOKN_clamp sLayPt_ndes_clamp_ok
  toCrRaw toCrRawSt valFitsW_clampNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (cka_primAdd_domain liftSessBaseRed
  prng_primAdd_domain reSampEC sessBaseIface sessBaseWireBij sessReSampFn sessReSampWireBij
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ChalTargetPrimOK ckaG_sigma_split
  fig8DFG_sigma_split fig8G_sigma_split fsG_sigma_split
  mkSessQueryCodeOfChal pqLenGuardBlk_sessWireAnsA_ok
  primAddAnsBits prngG_sigma_split reSampQC sessBaseExtCodeC sessFlatTag
  sessPureExtCode sessWireAnsA sessWire_pair_split)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch NSerPre4 TSer4 TSerI
  TWrPost4 assoc5Val_fig8SmQLOfQ assoc6Val_fig8SmDFQLOfQ assocSumVal encodeListBits fig8NativeRedCode
  fig8SerShiftPre fig8SerShiftPre_length fig8SmCodecCode fig8SmDFCodecCode fig8SmDFQDesCode
  fig8SmDFQDesLen fig8SmDFQL fig8SmDFQLOfQ fig8SmDFQL_adm fig8SmDFQL_layEnc fig8SmDesLen
  fig8SmQDesCode fig8SmQDesLen fig8SmQL fig8SmQLOfQ fig8SmQL_adm fig8SmQL_layEnc fig8SmRSerCode
  fig8SmRSerLen fig8SmRTSer fig8SmSer fig8SmSerLen fig8TailSetup fig8TailSetup_length
  fig8TblLoadIdx fig8TblStepPost listTimeSum loopGSum loopTSum natLeavesFit_fig8SmDFQLOfQ
  natLeavesFit_fig8SmQLOfQ nwTSer4Code nwTSer4Code_length ofNSerI ofTSerI optRecvSer phaseDesCode
  phaseDesCode_length phaseDesLen serNatOKP_of_nwTSer4Code tblEntryTimeSum tblLookupCode
  tblLookupCode_length tblLookupCode_ok tblLookupFin tblPrefixStep tblPrefixStep_length tblTrieStep
  tser4Opt tser4Prod tser4TblPrefixRest tser4UntaggedSum tserList tserListPre tserListStep tserOpt
  tserProd tserUntaggedSum valFitsW_of_natLeavesFit_and_len)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound fig8StepTD fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fig8SmDFQL_layConst65_le
  fig8SmQL_layConst65_le fig8SmRSerCode_serNatOKP_split fig8SmRTSerBound
  fig8SmRTSer_time_le_arm0 fig8SmRTSer_time_le_arm1 mkSessQueryCodeAll_cap
  mkSessQueryCodeOfChal_cap ndesTD65 ndesTD65_mono queryPrimOKN_clamp_cap sessTag_primOKC_at_cap
  tyNoList)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8AnsFwd fig8DFAnsFwd
  fig8DFToQ fig8SmDFWireBij fig8SmWireBij fig8ToQ fsHdrAnsFwd fsHdrToQ fsaeadHeaderWireBij
  prngWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fig8AnsCap fig8DFAnsCap fsAnsCap
  sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.clampN natFieldsFit natLeavesFit_clampN sat_lt)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (bPost bPost_ge_28 bPost_w_ok
  dfChalAnsA_at dfChalAnsA_at_prim dfChalQC_at dfChalQC_at_ok f8ChalQC_at
  fig8ChalAnsA_at fig8ChalAnsA_at_prim fsChalAnsA_at fsChalAnsA_at_prim queryPrimOKN_post_bPost)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (mkSessQueryCodeAll
  spqrChainAddEpochDomSer spqrChainAddEpochDomSer_bits)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (LeftTagPost boolPhaseDesCode
  boolPhaseDesLen boolPhaseDesOK boolPhaseSerCode boolPhaseSerLen boolPhaseSerNatOKP
  fig8DFQPhaseDesCode fig8DFQPhaseDesLen fig8DFQTagLay fig8DFQTagLay_depth fig8DFQTagLay_tagW
  fig8DFQ_phaseDesOK heapSumIdx heapSumIdxLen heapSumIdx_length heapSumIdx_ok leftTagBits
  leftTagPhaseDesCode leftTagPhaseDesCode_length leftTagPhaseDesLen leftTagPhaseDesOK leftTagTD
  ndesLeftTagCode ndesLeftTagCode_length ndesLeftTagLen ndesLeftTag_ok nw_desFOKN_bs rdLeftTag
  rdLeftTagLen rdLeftTagTime rdLeftTagTime_le rdLeftTag_length rdLeftTag_ok sessPhaseCodecCode
  smQTagLay smQTagLay_depth smQTagLay_tagOK smQTagLay_tagW smQTPhaseDesCode smQTPhaseDesLen
  smQT_natLeavesFit smQT_phaseDesOK smQ_bits_eq smQenc_layEnc_len_le smRTFitsTS smRTFlatConst
  smRTSerCode smRTSerLen smRT_arm0_encode smRT_arm1_encode smRT_arm2_encode smRT_decR
  smRT_encode_le_of_repr smRT_serNatOKP smRT_serNatOKP_of_hmax unitPhaseDesCode
  unitPhaseDesLen unitPhaseDesOK unitPhaseSerCode unitPhaseSerLen unitPhaseSerNatOKP)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFTD outerDFTS outerDFXF
  outerDFXI outerDFXS outerDst outerFB outerHB outerPrimCap outerSessTD outerSessTS outerSessXF
  outerSessXI outerSessXS)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaSessQueryCode_opCap
  dfChalAnsA_opCap dfSessQueryCodeAll_opCap dfSessQueryCode_opCap f8SessQueryCodeAll_opCap
  f8SessQueryCode_opCap fig8ChalAnsA_opCap fsChalAnsA_opCap fsSessQueryCode_opCap
  mkSessQueryCodeAll_opCap mkSessQueryCodeOfChal_opCap prngChalAnsA_opCap prngSessQueryCode_opCap
  sessAnsPred_opCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.PrependConstIds (dynIdsBitLen encode_idKeyPair_length
  encode_pair_length)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (InvSessT codeQueryN_haltTouched_cap compileComp_sessPureExtCode_ok35HT compileComp_sessSpqrExtCode_ok35HT compilePhase_compOKGHT_of_genOKCHT_sess nativeRC_finish_touched_lt nativeRC_handle_touched_lt nativeRC_init_touched_lt sessAtomicSampCodeR_ok35HT sessionBankSize spqrStateSplitInline97 touched_wireIso_sess)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (desFOKT_assocSum
  desFOKT_of_constZero_desFOKNT desOKT_of_desFOKT detBT_loop_sum spqrChainAddEpochDomSer_nserIT)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP SerNatPost SerNatPre
  blockAt_finN_des blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des
  blockAt_stepN_ser finishPCN handlePCN initPCN keep_regSt nativeRC reSampEC_sessBase_eq
  regLen_eq_regQ)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open _root_.MainSecurity (OracleRAMTransducer WireCodec ramLoad unpackWords)
open Computational.Proofs.WordRAM.Compile.Codec (DesFOK DesFPost DesFPre desPrologue)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_cons_right blockAt_whole)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Words (writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Compile.Phase (loadCfg pairLoadCode_safe writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt)
open Computational.Proofs.WordRAM.Compile.Templates.Tables (tblWord_fin)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (instrsTouchedBelow_append repr_prod_bounds)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (detBT_loop detBT_vac)
open Computational.Proofs.WordRAM.Compile.Touched.Native (blockTouched_after_navSer
  wrConst_blockTouched)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (desSerOKG_touched_where
  desStore_prefix_spec_touched)
open Computational.Proofs.WordRAM.Compile.Touched.Phase (pairLoadCode_instrsTouchedBelow
  pairLoadCode_isSimpleAll ramLoad_touched_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_mono)
open Computational.Proofs.WordRAM.Native.BitsWr (packBits_length_mono)
open Computational.Proofs.WordRAM.Native.BitsWrAux (writeWords_self writeWords_writeWords_le)
open Computational.Proofs.WordRAM.Native.DesCost (ntag_cost)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (regLen_ge13)
open Computational.Proofs.WordRAM.Native.SerI (wrPost_data wrPost_trans)
open Computational.Proofs.WordRAM.Session.Fig8Compile (SessRedParams compileFig8Adv
  compileRedB_reSampR compileSessAdv fig8ToSessOps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB mkSessRedParams
  reSamp_liftFig8_queriesIn_flat reSamp_liftFig8_redOps sessPureOpB)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch TWrPost assoc5Code
  assoc5Code_length assoc5Val assoc6Code assoc6Code_length assoc6Val assocSumCode
  assocSumCode_length fig8SmDFR_decR_eq_rdec fig8SmRSerCode_length fig8SmRTSer_time_le
  fig8SmR_decR_eq_rdec fig8StRestT fig8StSer fig8StTailSer fig8StTailT flatNSer flatSer_noWrite_rI
  fsRecvStTSer nativeWire_decodeOut_eq noWriteReg phaseDesAssoc5Code phaseDesAssoc5Len
  phaseDesAssoc6Code phaseDesAssoc6Len sumL5 sumL6 sumR5 sumR6 tblLookupPre)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (qfree_ndesLeftTagCode)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (pureOkOpB
  reSamp_liftSessBaseRed_redOps_spqrSplit sessOkOpB)
open Computational.Proofs.WordRAM.Session.SpkExtCode (desSerOKG_finishN desSerOKG_handleN
  desSerOK_initN sessLiftOpPred)

/-! ## §1. Clamped/Tight Deserializers & Shared `Fig8`/`OuterDF` Query Combinators -/

section ClampedAndTightQueries

/-- **`nwP ... ++ code (o + 8) ++ [load dstR rR]` meets `DesFOKNT`**, pairing
`OuterDFNativeKitPhase.nw_desFOKN_bs` with `BlockTouched` (`< c.data.regs regHp + tD bs.length`). -/
theorem nw_desFOKNT_bs {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (code : ℕ → List (RAMInstr numRegs)) (len : ℕ)
    (hLen : ∀ o, (code o).length = len) (hQf : ∀ o, QFree (code o))
    (alloc time : t.denote → ℕ) (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (tD : ℕ → ℕ) (In : List Bool → t.denote → Prop)
    (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hOk : ∀ bs v, In bs v → BlockAt p (o + 8) (code (o + 8)) →
      ∃ v₀ : t.denote,
        alloc v₀ + time v₀ + bs.length + w + 16 ≤ tD bs.length ∧
        (∃ g, DetB (spec := spec) w M p (o + 8) len
          (NDesPre w bs (alloc v₀)) g (NDesPost w enc t v bs (alloc v₀)) (time v₀)) ∧
        BlockTouched (spec := spec) w M p (o + 8) len
          (NDesPre w bs (alloc v₀)) (fun c => c.data.regs regHp + alloc v₀))
    (hc : BlockAt p o (nwP w inp off ++ (code (o + 8) ++ [.load dstR rR]))) :
    DesFOKNT (spec := spec) w M enc p o (8 + len + 1) hb inp off inLen dstR Keep t tD In := by
  -- Note: `nw_desFOKN_bs` expects `alloc v`, while clamped deserializers allocate `alloc y` (`v₀ = y`)!
  -- So let's prove both `.1` (`DesFOKN`) and `.2` (`BlockTouched`) directly from `hOk`!
  constructor
  · intro pre bs v hv
    obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwP_length w inp off)
    obtain ⟨hbD, hbL⟩ := blockAt_app hrest (hLen (o + 8))
    rw [show o + 8 + len = o + (8 + len) by omega] at hbL
    obtain ⟨v₀, hbd, ⟨gD, hD⟩, _⟩ := hOk bs v hv hbD
    have hplen : ∀ xs : List Bool, (packBits w xs).length = wordsFor w xs.length :=
      fun xs => packBits_length hw xs
    let Pre := DesFPreN w hb inp off inLen (tD bs.length) pre bs
    have hP : DetB (spec := spec) w M p o 8 Pre (execs (nwP w inp off)) (fun _ _ => True) 8 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) (nwP w inp off) o hbP).mono'
        (fun c h => by
          obtain ⟨hoff, -, -, hin, -, -, hfit⟩ := h
          rw [hplen, List.length_append] at hin
          have := div_le_wordsFor (w := w) (pre.length + bs.length)
          have := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bs.length)
          refine nwP_safe hw hr c (fits_mono hfit ?_) (fits_mono hfit (by omega))
          rw [hoff]; omega)
        (fun _ _ _ _ => trivial) le_rfl
    have hL : DetB (spec := spec) w M p (o + (8 + len)) 1 (fun _ => True)
        (execs [.load dstR rR]) (fun _ _ => True) 1 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) [.load dstR rR] _ hbL).mono'
        (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ _ => trivial) le_rfl
    have h1 := det_seq hP hD (fun c _ hpre _ => by
      obtain ⟨m1, rWR1, rONE1, rZ1, rC1, rSB1, rR1, rHp1, -⟩ := nwP_facts (w := w) hr c
      obtain ⟨hoff, -, hW, hin, -, -, hfit⟩ := hpre
      rw [hplen, List.length_append] at hin
      have := div_le_wordsFor (w := w) (pre.length + bs.length)
      have := div_split hw pre.length bs.length
      have := Nat.mod_lt pre.length hw
      have := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bs.length)
      rw [hoff] at rC1 rSB1
      refine ⟨hw, rONE1, rZ1, rWR1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [m1, rC1, rSB1]
        exact bitsAt_norm hw (bitsAt_of_packBits_append hw hW)
      · rw [rC1, rSB1, rR1]; omega
      · rw [rR1, rHp1]; omega
      · rw [rC1, rSB1]; exact fits_mono hfit (by omega)
      · rw [rHp1]; exact fits_mono hfit (by omega))
    have h2 := det_seq h1 hL (fun _ _ _ _ => trivial)
    have hQF : QFree (nwP w inp off ++ (code (o + 8) ++ [.load dstR rR])) :=
      (Computational.Proofs.WordRAM.Native.DesFOKN.qfree_nwP w inp off).append
        ((hQf (o + 8)).append (qfree_lit rfl))
    have hNQ := Computational.Proofs.WordRAM.Compile.MacroExtDet.noQ_of_block hc hQF
    have hBlkLen : (nwP w inp off ++ (code (o + 8) ++ [RAMInstr.load dstR rR])).length =
        8 + len + 1 := by simp [nwP, hLen]; omega
    rw [hBlkLen] at hNQ
    refine ⟨_, h2.mono (fun _ hc' => hc') (fun c c' hcc hh => ?_) (by omega)⟩
    obtain ⟨hpc, hpre⟩ := hcc
    have hHB := hpre.2.2.2.2.2.1
    obtain ⟨hpc', rfl, ⟨⟨-, hpost⟩, -⟩⟩ := hh
    refine ⟨hpc', ?_⟩
    have hq := DetB.queries h2 hNQ hpc hpre
    obtain ⟨m1, -, -, -, -, -, rR1, rHp1, r1o⟩ := nwP_facts (w := w) hr c
    obtain ⟨hHp, -, hRep, hMem, hRegs⟩ := hpost
    obtain ⟨mL, rLd, rLo⟩ :=
      Computational.Proofs.WordRAM.Native.DesFOKN.load_facts dstR (gD (execs (nwP w inp off) c))
    have hRR : (gD (execs (nwP w inp off) c)).data.regs rR = c.data.regs regHp + 1 := by
      rw [hRegs rR (by decide) (by decide), rR1]
    have hHp' : (execs [.load dstR rR] (gD (execs (nwP w inp off) c))).data.regs regHp =
        c.data.regs regHp + 2 + alloc v₀ := by
      rw [rLo regHp (Ne.symm hdH), hHp, rHp1]
    refine ⟨?_, ?_, ?_, ?_, hq, fun i hi => ?_⟩
    · rw [hHp', mL, rLd, hRR]
      have := hRep hb (by rw [rHp1]; omega)
      rwa [rHp1, rR1] at this
    · rw [hHp']; omega
    · rw [hHp']; omega
    · intro a ha
      rw [mL, hMem a (by rw [rR1]; omega) (Or.inl (by rw [rHp1]; omega)), m1]
    · obtain ⟨hs, hh, h1', hz, hwr, hcc, hrr, hd⟩ := hKeep i hi
      obtain ⟨-, ht, -, -, -, hsb⟩ := nscr_ne hs
      rw [rLo i hd, hRegs i hs hh, r1o i hwr ht hcc hsb h1' hz hrr hh]
  · intro pre bs v hv
    obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwP_length w inp off)
    obtain ⟨hbD, hbL⟩ := blockAt_app hrest (hLen (o + 8))
    rw [show o + 8 + len = o + (8 + len) by omega] at hbL
    obtain ⟨v₀, hbd, ⟨gD, hD⟩, hDT⟩ := hOk bs v hv hbD
    have hDd := DetBT.of_detB_blockTouched hD hDT
    have hplen : ∀ xs : List Bool, (packBits w xs).length = wordsFor w xs.length :=
      fun xs => packBits_length hw xs
    let Pre := DesFPreN w hb inp off inLen (tD bs.length) pre bs
    have hP : ∃ g, DetBT (spec := spec) w M p o (8 + len + 1) Pre g (fun _ _ => True)
        (tD bs.length) (fun c => c.data.regs regHp + tD bs.length) := by
      refine detBT_point _ _ _ (fun c0 _ hpre => ?_)
      set B₀ := c0.data.regs regHp + tD bs.length with hB₀
      have hD1 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nwP w inp off) o
        (Pre := fun c => c = c0) (B := fun _ => B₀) hbP
        (fun c ec => by
          subst c
          obtain ⟨hoff, -, -, hin, -, -, hfit⟩ := hpre
          rw [hplen, List.length_append] at hin
          have := div_le_wordsFor (w := w) (pre.length + bs.length)
          have := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bs.length)
          exact nwP_safe hw hr c0 (fits_mono hfit (by rw [hoff]; omega))
            (fits_mono hfit (by omega)))
        (fun _ _ => by simp [nwP, InstrsTouchedBelow, InstrTouchedBelow])
      obtain ⟨m1, rWR1, rONE1, rZ1, rC1, rSB1, rR1, rHp1, -⟩ := nwP_facts (w := w) hr c0
      have h1 := detBT_seq hD1 hDd
        (fun c _ ec _ => by
          subst c
          obtain ⟨hoff, -, hW, hin, -, -, hfit⟩ := hpre
          rw [hplen, List.length_append] at hin
          have := div_le_wordsFor (w := w) (pre.length + bs.length)
          have := div_split hw pre.length bs.length
          have := Nat.mod_lt pre.length hw
          have := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bs.length)
          rw [hoff] at rC1 rSB1
          exact ⟨hw, rONE1, rZ1, rWR1,
            by rw [m1, rC1, rSB1]
               exact bitsAt_norm hw (bitsAt_of_packBits_append hw hW),
            by rw [rC1, rSB1, rR1]; omega,
            by rw [rR1, rHp1]; omega,
            by rw [rC1, rSB1]; exact fits_mono hfit (by omega),
            by rw [rHp1]; exact fits_mono hfit (by omega)⟩)
        (fun _ _ _ => le_rfl)
        (fun c _ ec _ => by subst c; rw [rHp1]; simp only [hB₀]; omega)
      have hL := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.load dstR rR] _
        (Pre := fun d => d.data.regs rR = c0.data.regs regHp + 1) (B := fun _ => B₀) hbL
        (fun _ _ => by simp [SafeAll, Safe])
        (fun _ hR' => by simp [InstrsTouchedBelow, InstrTouchedBelow, hR', hB₀]; omega)
      have h2 := detBT_seq h1 hL
        (fun c _ ec ⟨_, _, _, _, _, regsD⟩ => by
          subst c; exact (regsD rR (by decide) (by decide)).trans rR1)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      exact ⟨_, DetBT.len_eq (h2.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
        (fun _ _ _ => le_rfl) (by simp [nwP]; omega)) (by simp [nwP])⟩
    obtain ⟨_, hP'⟩ := hP
    exact hP'.toBlockTouched

private theorem sLayPtCap_alloc_eq_local {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).alloc =
        (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h) (sLayPt_layW w t h)).alloc
  | .unit, _ => rfl
  | .bool, _ => rfl
  | .nat, _ => rfl
  | .base _, _ => rfl
  | .opt t, h => by
      funext o; cases o with
      | none => rfl
      | some a =>
          simp [sLayPtCap, ndesOptCap, sLayPt, ndes, ndesOpt,
            Computational.Proofs.WordRAM.Native.DesComb.ndesOptAlloc,
            sLayPtCap_alloc_eq_local hw t h]
  | .prod t u, h => by
      funext ⟨a, b⟩
      simp [sLayPtCap, ndesProdCap, sLayPt, ndes, ndesProd,
        sLayPtCap_alloc_eq_local hw t h.1, sLayPtCap_alloc_eq_local hw u h.2]
  | .sum t u, h => by
      funext s; cases s with
      | inl a =>
          simp [sLayPtCap, ndesSumCap, sLayPt, ndes, ndesSum,
            Computational.Proofs.WordRAM.Native.DesComb.ndesSumAlloc,
            sLayPtCap_alloc_eq_local hw t h.1]
      | inr b =>
          simp [sLayPtCap, ndesSumCap, sLayPt, ndes, ndesSum,
            Computational.Proofs.WordRAM.Native.DesComb.ndesSumAlloc,
            sLayPtCap_alloc_eq_local hw u h.2]
  | .list t, h => by
      funext l
      simp [sLayPtCap, ndesListCap, sLayPt, ndes,
        Computational.Proofs.WordRAM.Native.DesList.ndesList, nlAlloc,
        sLayPtCap_alloc_eq_local hw t h]
  | .tbl _, h => h.elim

/-- Lightweight pointer/register/frame invariant for `ndesListCap` (omitting element `Repr` since
`sLayPt_ndes_clamp_ok` already establishes `NDesPost`!). -/
private def nlInvJRaw {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {L : Lay t} (A : NDesI w enc L) (l : List t.denote) (H D S0 : ℕ)
    (R0 : Fin numRegs → ℕ) (m0 : ℕ → ℕ) (j : ℕ) (c : RAMCfg numRegs) : Prop :=
  j ≤ l.length ∧
  c.data.regs rN = (if j = l.length then 0 else 1) ∧
  c.data.regs rR = H ∧
  c.data.regs regHp = nhp A l H j ∧
  c.data.regs rSB = S0 + (encPre enc L (l.take j)).length + 1 ∧
  (∀ i, ¬ NScratch i → i ≠ regHp → i ≠ rR → c.data.regs i = R0 i) ∧
  c.data.mem D = H ∧
  c.data.mem H = j ∧
  c.data.mem (H + 1 + 1) = D ∧
  c.data.mem (H + 1 + 1 + 1) = nprev A l H j ∧
  (∀ a, a ≠ D → (a < H ∨ nhp A l H j ≤ a) → c.data.mem a = m0 a)

private def nlInvRaw {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {L : Lay t} (A : NDesI w enc L) (l : List t.denote) (H D S0 : ℕ)
    (R0 : Fin numRegs → ℕ) (m0 : ℕ → ℕ) (k : ℕ) (c : RAMCfg numRegs) : Prop :=
  k ≤ l.length ∧ nlInvJRaw A l H D S0 R0 m0 (l.length - k) c

private theorem nlInvRaw_step {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {L : Lay t} (A : NDesI w enc L) (f : t.denote → t.denote) (l : List t.denote)
    (H D S0 : ℕ) (R0 : Fin numRegs → ℕ) (m0 : ℕ → ℕ) (j : ℕ) (hj : j < l.length)
    (c c2 c4 : RAMCfg numRegs) (h1 : R0 rONE = 1) (hDH : D < H)
    (hinv : nlInvJRaw A l H D S0 R0 m0 j c)
    (hpostA : NDesPost w enc t (f l[j]) (layEnc enc L l[j]) (A.alloc l[j]) (execs nlB1 c) c2)
    (h4N : c4.data.regs rN = (if j + 1 = l.length then 0 else 1))
    (h4SB : c4.data.regs rSB = (execs nlB2 c2).data.regs rSB + 1)
    (h4M : c4.data.mem = (execs nlB2 c2).data.mem)
    (h4o : ∀ i, ¬ NScratch i → c4.data.regs i = (execs nlB2 c2).data.regs i) :
    nlInvJRaw A l H D S0 R0 m0 (j + 1) c4 := by
  obtain ⟨-, -, rRc, hpc, sbc, regc, mD, mH, mS, mP, memc⟩ := hinv
  have cONE : c.data.regs rONE = 1 := (regc rONE (by decide) (by decide) (by decide)).trans h1
  have hsucc := nhp_succ A l H j hj
  have hge := nhp_ge A l H j
  have hpb := nprev_bounds A l H j (by omega)
  have hP : c.data.mem (c.data.regs rR + 1 + 1 + 1) ≠ c.data.regs rR := by
    rw [rRc, mP]; omega
  obtain ⟨m1, r1R, r1Hp, r1o⟩ := nlB1_facts c cONE hP
  obtain ⟨c1, hc1⟩ : ∃ c1, execs nlB1 c = c1 := ⟨_, rfl⟩
  rw [hc1] at m1 r1R r1Hp r1o hpostA
  rw [rRc, mP, mH, hpc] at m1
  rw [hpc] at r1R r1Hp
  obtain ⟨hpA, sbA, _, memA, regsA⟩ := hpostA
  rw [r1Hp] at hpA memA
  rw [r1R] at memA
  have r2R : c2.data.regs rR = nhp A l H j := (regsA rR (by decide) (by decide)).trans r1R
  have r2o : ∀ i, ¬ NScratch i → i ≠ regHp → i ≠ rR → c2.data.regs i = R0 i :=
    fun i hi hh hR => by
      obtain ⟨_, hT, _, _, hN, _⟩ := nscr_ne hi
      rw [regsA i hi hh, r1o i hR hT hN hh, regc i hi hh hR]
  have c2ONE : c2.data.regs rONE = 1 := (r2o rONE (by decide) (by decide) (by decide)).trans h1
  obtain ⟨m3, r3R, r3o⟩ := nlB2_facts c2 c2ONE
  obtain ⟨c3, hc3⟩ : ∃ c3, execs nlB2 c2 = c3 := ⟨_, rfl⟩
  rw [hc3] at m3 r3R r3o h4SB h4M h4o
  rw [r2R, memA (nhp A l H j + 1 + 1) (by omega) (Or.inl (by omega)), m1,
    Function.update_self] at r3R
  have m4 : ∀ a, a ≠ nhp A l H j → a < nhp A l H j + 1 + 1 + 1 → c4.data.mem a =
      Function.update (Function.update (Function.update (Function.update c.data.mem
        (nprev A l H j) (nhp A l H j)) (H + 1 + 1 + 1) (nhp A l H j + 1)) H (j + 1))
        (nhp A l H j + 1 + 1) H a := fun a ha hlt => by
    rw [h4M, m3, memA a ha (Or.inl hlt), m1]
  refine ⟨by omega, h4N, by rw [h4o rR (by decide), r3R], ?_, ?_, fun i hi hh hR => ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [h4o regHp (by decide), r3o regHp (by decide) (by decide), hpA, hsucc]
  · rw [h4SB, r3o rSB (by decide) (by decide), sbA,
      r1o rSB (by decide) (by decide) (by decide) (by decide), sbc, encPre_take_succ l j hj]
    simp only [List.length_append, List.length_cons]; omega
  · obtain ⟨_, hT, _, _, _, _⟩ := nscr_ne hi
    rw [h4o i hi, r3o i hR hT, r2o i hi hh hR]
  · rw [m4 D (by omega) (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), mD]
  · rw [m4 H (by omega) (by omega), Function.update_of_ne (by omega), Function.update_self]
  · rw [m4 (H + 1 + 1) (by omega) (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), mS]
  · rw [m4 (H + 1 + 1 + 1) (by omega) (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
    rfl
  · intro a ha hout
    rw [h4M, m3, memA a (by omega) (by omega), m1, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), memc a ha (by omega)]

private theorem ndesList_map_blockTouched {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S} {L : Lay t}
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (A : NDesI w enc L) (A_cap : NDesCap w t) (hAlloc : A_cap.alloc = A.alloc)
    (f : t.denote → t.denote) (o : ℕ) (l : List t.denote)
    (hElem : ∀ (j : ℕ) (hj : j < l.length),
      BlockAt p (o + 9 + 16 + 1 + 15) (A_cap.code (o + 9 + 16 + 1 + 15)) →
      (∃ gA, DetB (spec := spec) w M p (o + 9 + 16 + 1 + 15) A_cap.len
        (NDesPre w (layEnc enc L l[j]) (A_cap.alloc l[j])) gA
        (NDesPost w enc t (f l[j]) (layEnc enc L l[j]) (A_cap.alloc l[j])) (A_cap.time l[j])) ∧
      BlockTouched (spec := spec) w M p (o + 9 + 16 + 1 + 15) A_cap.len
        (NDesPre w (layEnc enc L l[j]) (A_cap.alloc l[j]))
        (fun c => c.data.regs regHp + A_cap.alloc l[j]))
    (hc : BlockAt p o ((ndesListCap A_cap).code o)) :
    BlockTouched (spec := spec) w M p o (ndesListCap A_cap).len
      (NDesPre w (layEnc enc (Lay.list L) l) ((ndesListCap A_cap).alloc l))
      (fun c => c.data.regs regHp + (ndesListCap A_cap).alloc l) := by
  have hallL : (ndesListCap A_cap).alloc l = nlAlloc A l := by
    simp [ndesListCap, nlAlloc, hAlloc]
  rw [hallL]
  simp only [ndesListCap] at hc ⊢
  rw [Computational.Proofs.WordRAM.Native.DesList.layEnc_list]
  obtain ⟨hP, hR1⟩ := blockAt_app hc (by rfl : nlPre.length = 9)
  obtain ⟨hRd0, hR2⟩ := blockAt_app hR1 (rdFix_length 1 (o + 9))
  obtain ⟨hbrB, hR3⟩ := blockAt_app (b₁ := [_]) hR2 rfl
  rw [List.length_singleton] at hR3
  obtain ⟨hB1, hR4⟩ := blockAt_app hR3 (by rfl : nlB1.length = 15)
  obtain ⟨hAc, hR5⟩ := blockAt_app hR4 (A_cap.code_length _)
  obtain ⟨hB2, hR6⟩ := blockAt_app hR5 (by rfl : nlB2.length = 3)
  obtain ⟨hRd, hR7⟩ := blockAt_app hR6 (rdFix_length 1 _)
  obtain ⟨hJB, hE⟩ := blockAt_app (b₁ := [_]) hR7 rfl
  rw [List.length_singleton] at hE
  have hbr := hbrB.singleton
  have hj := hJB.singleton
  rw [show o + 9 + 16 + 1 + 15 + A_cap.len + 3 + 16 =
    o + 9 + 16 + 1 + (15 + (A_cap.len + (3 + 16))) by omega] at hj
  rw [show o + 9 + 16 + 1 + 15 + A_cap.len + 3 + 16 + 1 =
    o + 9 + 16 + (15 + (A_cap.len + (3 + 16)) + 2) by omega] at hE
  have hP_all : ∃ g, DetBT (spec := spec) w M p o
      (9 + (16 + ((15 + (A_cap.len + (3 + 16)) + 2) + 3)))
      (NDesPre w (layEncList enc L l) (nlAlloc A l)) g (fun _ _ => True)
      ((ndesListCap A_cap).time l)
      (fun c => c.data.regs regHp + nlAlloc A l) := by
    refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
    obtain ⟨hw, h1, hz, hwr, hbits, hsR, hDH, hfitS, hfitH⟩ := hpre
    set B₀ := c0.data.regs regHp + nlAlloc A l with hB₀
    have hBodyBT : ∀ k, ∃ g, DetBT (spec := spec) w M p (o + 9 + 16 + 1)
        (15 + (A_cap.len + (3 + 16)))
        (nlInvRaw A l (c0.data.regs regHp) (c0.data.regs rR) (c0.data.regs rSB) c0.data.regs
          c0.data.mem (k + 1)) g
        (fun _ c' => nlInvRaw A l (c0.data.regs regHp) (c0.data.regs rR) (c0.data.regs rSB)
          c0.data.regs c0.data.mem k c')
        (tBL A_cap.time l k) (fun _ => B₀) := by
      intro k
      by_cases hk : k + 1 ≤ l.length
      swap
      · exact ⟨id, (Computational.Proofs.WordRAM.Compile.Touched.MacroWord.detBT_vac
          (spec := spec) (w := w) (M := M) (p := p) (o + 9 + 16 + 1) _ _ id
          (fun _ c' => nlInvRaw A l (c0.data.regs regHp) (c0.data.regs rR) (c0.data.regs rSB)
            c0.data.regs c0.data.mem k c')
          (fun _ => B₀)).mono (fun c h => hk h.1) (fun _ _ _ h => h)
          (fun _ _ _ => le_rfl) le_rfl⟩
      refine detBT_point _ _ _ (fun c hpc_b hinv => ?_)
      obtain ⟨j, hjdef⟩ : ∃ j, l.length - (k + 1) = j := ⟨_, rfl⟩
      have hj_lt : j < l.length := by omega
      have hinvJ : nlInvJRaw A l (c0.data.regs regHp) (c0.data.regs rR) (c0.data.regs rSB)
          c0.data.regs c0.data.mem j c := by have := hinv.2; rwa [hjdef] at this
      have hinvJ' := hinvJ
      obtain ⟨-, -, rRc, hpc_, sbc, regc, -, mH, -, mP, memc⟩ := hinvJ
      have cONE : c.data.regs rONE = 1 :=
        (regc rONE (by decide) (by decide) (by decide)).trans h1
      have hsucc := nhp_succ A l (c0.data.regs regHp) j hj_lt
      have hge := nhp_ge A l (c0.data.regs regHp) j
      have hgei := nhp_ge_idx A l (c0.data.regs regHp) j (by omega)
      have hle1 := nhp_le A l (c0.data.regs regHp) (j + 1)
      have hpb := nprev_bounds A l (c0.data.regs regHp) j (by omega)
      have hsplit : layEncList enc L l = encPre enc L (l.take j) ++ ([true] ++ (layEnc enc L l[j] ++
          ([!(l.drop (j + 1)).isEmpty] ++ (layEncList enc L (l.drop (j + 1))).tail))) := by
        rw [layEncList_split (enc := enc) (L := L) l j, List.drop_eq_getElem_cons hj_lt,
          Computational.Proofs.WordRAM.Native.DesList.layEncList_cons]
        conv_lhs => rw [layEncList_head (enc := enc) (L := L) (l.drop (j + 1))]
        rfl
      have hlen := congrArg List.length hsplit
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have hb := hbits; rw [hsplit] at hb
      obtain ⟨-, hb⟩ := bitsAt_append.mp hb
      obtain ⟨-, hb⟩ := bitsAt_append.mp hb
      obtain ⟨hbA, hb⟩ := bitsAt_append.mp hb
      obtain ⟨hbF, -⟩ := bitsAt_append.mp hb
      simp only [List.length_singleton] at hbA hbF
      have hP_ne : c.data.mem (c.data.regs rR + 1 + 1 + 1) ≠ c.data.regs rR := by
        rw [rRc, mP]; omega
      obtain ⟨m1, r1R, r1Hp, r1o⟩ := nlB1_facts c cONE hP_ne
      have hsafe1 : SafeAll w nlB1 c := nlB1_safe c cONE hP_ne
        (by rw [hpc_]; exact fits_mono hfitH (by omega)) (by rw [rRc, hpc_]; omega)
        (by rw [rRc, mH, hpc_]; omega)
      have hD1 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) nlB1
        (o + 9 + 16 + 1) (Pre := fun c' => c' = c) (B := fun _ => B₀) hB1
        (fun c' ec => ec ▸ hsafe1)
        (fun c' ec => by
          subst c'
          simp +decide [nlB1, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, rRc, hpc_, mP, cONE]
          simp only [hB₀]; omega)
      set c1 := execs nlB1 c with hc1
      have hpc1 : c1.pc = o + 9 + 16 + 1 + 15 := by rw [hc1, execs_pc, hpc_b]; rfl
      rw [rRc, mP, mH, hpc_] at m1
      rw [hpc_] at r1R r1Hp
      have r1x : ∀ i, ¬ NScratch i → i ≠ regHp → i ≠ rR → c1.data.regs i = c0.data.regs i :=
        fun i hi hh hR' => by
          obtain ⟨_, hT, _, _, hN, _⟩ := nscr_ne hi
          rw [hc1, r1o i hR' hT hN hh, regc i hi hh hR']
      have r1C := r1x rC (by decide) (by decide) (by decide)
      have r1SB : c1.data.regs rSB = c0.data.regs rSB + (encPre enc L (l.take j)).length + 1 := by
        rw [hc1, r1o rSB (by decide) (by decide) (by decide) (by decide), sbc]
      have m1low : ∀ x, x < c0.data.regs rR → c1.data.mem x = c0.data.mem x := fun x hx => by
        rw [hc1, m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          memc x (by omega) (Or.inl (by omega))]
      have hdivA : (c0.data.regs rSB + (encPre enc L (l.take j)).length + 1 +
          (layEnc enc L l[j]).length) / w ≤
          (c0.data.regs rSB + (layEncList enc L l).length) / w :=
        Nat.div_le_div_right (by omega)
      have hpreA : NDesPre w (layEnc enc L l[j]) (A.alloc l[j]) c1 :=
        ⟨hw, (r1x rONE (by decide) (by decide) (by decide)).trans h1,
          (r1x rZ (by decide) (by decide) (by decide)).trans hz,
          (r1x rWR (by decide) (by decide) (by decide)).trans hwr,
          by rw [r1C, r1SB]; exact bitsAt_frame hw (fun x hx => m1low x (by omega)) hbA,
          by rw [r1C, r1SB, hc1, r1R]; omega,
          by rw [hc1, r1R, r1Hp]; omega,
          by rw [r1C, r1SB]; exact fits_mono hfitS (by omega),
          by rw [hc1, r1Hp]; exact fits_mono hfitH (by omega)⟩
      obtain ⟨⟨gA, hAdet0⟩, hAtch0⟩ := hElem j hj_lt hAc
      have hAdet : DetB (spec := spec) w M p (o + 9 + 16 + 1 + 15) A_cap.len
          (NDesPre w (layEnc enc L l[j]) (A.alloc l[j])) gA
          (NDesPost w enc t (f l[j]) (layEnc enc L l[j]) (A.alloc l[j])) (A_cap.time l[j]) := by
        simpa only [hAlloc] using hAdet0
      have hAtch : BlockTouched (spec := spec) w M p (o + 9 + 16 + 1 + 15) A_cap.len
          (NDesPre w (layEnc enc L l[j]) (A.alloc l[j]))
          (fun d => d.data.regs regHp + A.alloc l[j]) := by
        simpa only [hAlloc] using hAtch0
      have hAd := DetBT.of_detB_blockTouched hAdet hAtch
      have hA1 := hAd.mono (Pre' := fun c' => c' = c1) (B' := fun _ => B₀)
        (fun c' ec => ec ▸ hpreA) (fun _ _ _ hq => hq)
        (fun c' _ ec => by subst c'; rw [hc1, r1Hp]; simp only [hB₀]; omega) le_rfl
      set c2 := gA c1 with hc2
      obtain ⟨hpc2, hpostA, -⟩ := hAdet.facts hpc1 hpreA
      have hpostA0 := hpostA
      obtain ⟨hpA, sbA, _, memA, regsA⟩ := hpostA
      rw [r1Hp] at hpA memA
      rw [r1R] at memA
      have r2x : ∀ i, ¬ NScratch i → i ≠ regHp → i ≠ rR → c2.data.regs i = c0.data.regs i :=
        fun i hi hh hR' => by rw [hc2, regsA i hi hh, r1x i hi hh hR']
      have r2R : c2.data.regs rR = nhp A l (c0.data.regs regHp) j :=
        (regsA rR (by decide) (by decide)).trans r1R
      have c2ONE : c2.data.regs rONE = 1 :=
        (r2x rONE (by decide) (by decide) (by decide)).trans h1
      have m2low : ∀ x, x < c0.data.regs rR → c2.data.mem x = c0.data.mem x := fun x hx => by
        rw [hc2, memA x (by omega) (Or.inl (by omega)), m1low x hx]
      obtain ⟨m3, _, r3o⟩ := nlB2_facts c2 c2ONE
      have hD2 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) nlB2 _
        (Pre := fun c' => c' = c2) (B := fun _ => B₀) hB2
        (fun c' ec => ec ▸ nlB2_safe c2 c2ONE (by rw [r2R]; exact fits_mono hfitH (by omega)))
        (fun c' ec => by
          subst c'
          simp +decide [nlB2, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, r2R, c2ONE]
          simp only [hB₀]; omega)
      set c3 := execs nlB2 c2 with hc3
      have hpc3 : c3.pc = o + 9 + 16 + 1 + 15 + A_cap.len + 3 := by
        rw [hc3, execs_pc, hc2, hpc2]; rfl
      have hrd : RdPre w [!(l.drop (j + 1)).isEmpty] c3 := by
        refine ⟨hw, by rw [r3o rONE (by decide) (by decide)]; exact c2ONE,
          by rw [r3o rZ (by decide) (by decide),
            r2x rZ (by decide) (by decide) (by decide)]; exact hz,
          by rw [r3o rWR (by decide) (by decide),
            r2x rWR (by decide) (by decide) (by decide)]; exact hwr, ?_, ?_⟩
        · rw [r3o rC (by decide) (by decide), r2x rC (by decide) (by decide) (by decide),
            r3o rSB (by decide) (by decide), hc2, sbA, r1SB, m3]
          refine bitsAt_frame hw (fun x hx => m2low x ?_) hbF
          simp only [List.length_singleton] at hx
          have : (c0.data.regs rSB + (encPre enc L (l.take j)).length + 1 +
              (layEnc enc L l[j]).length + 1) / w ≤
              (c0.data.regs rSB + (layEncList enc L l).length) / w :=
            Nat.div_le_div_right (by omega)
          omega
        · rw [r3o rC (by decide) (by decide), r2x rC (by decide) (by decide) (by decide),
            r3o rSB (by decide) (by decide), hc2, sbA, r1SB]
          exact fits_mono hfitS (by simp only [List.length_singleton]; omega)
      obtain ⟨gF, hDF0, -, r4N, r4SB, m4, r4o⟩ :=
        flag_read (spec := spec) (M := M) (p := p) (rdAll w) _ _ c3 hpc3 hrd hRd
      have h4N : (gF c3).data.regs rN = (if j + 1 = l.length then 0 else 1) := by
        rw [r4N]
        by_cases hjn : j + 1 = l.length
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hjn), hjn, List.drop_length]; rfl
        · have hne : l.drop (j + 1) ≠ [] := by
            intro h; have := congrArg List.length h; simp at this; omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hjn)]
          cases hd : l.drop (j + 1) with
          | nil => exact absurd hd hne
          | cons _ _ => rfl
      have hInvK : nlInvJRaw A l (c0.data.regs regHp) (c0.data.regs rR) (c0.data.regs rSB)
          c0.data.regs c0.data.mem (j + 1) (gF c3) :=
        nlInvRaw_step A f l (c0.data.regs regHp) (c0.data.regs rR) (c0.data.regs rSB)
          c0.data.regs c0.data.mem j hj_lt c c2 (gF c3) h1 hDH hinvJ' (by rw [← hc1]; exact hpostA0)
          h4N (by rw [r4SB, hc3]) (by rw [m4, hc3]) (fun i hi => by rw [r4o i hi, hc3])
      have hTBF := rdFix_blockTouched (spec := spec) (w := w) (M := M) (p := p) 1
        (if !(l.drop (j + 1)).isEmpty then 1 else 0) _ hw
        (by cases (l.drop (j + 1)).isEmpty <;> decide) hRd
      rw [fixBits_one_bool, rdFix_length] at hTBF
      have hDF := DetBT.of_detB_blockTouched
        (hDF0.mono' (fun c' e => e)
          (fun c' _ e _ => (show c' = c3 → nlInvRaw A l (c0.data.regs regHp) (c0.data.regs rR)
              (c0.data.regs rSB) c0.data.regs c0.data.mem k (gF c') from fun ec => by
            subst c'
            exact ⟨by omega, by rw [show l.length - k = j + 1 by omega]; exact hInvK⟩) e)
          le_rfl)
        (hTBF.mono (Pre' := fun c' => c' = c3) (B' := fun _ => B₀)
          (fun c' _ ec => ec ▸ hrd)
          (fun c' _ ec => by
            subst c'
            have hC3 : c3.data.regs rC = c0.data.regs rC :=
              (r3o rC (by decide) (by decide)).trans
                (r2x rC (by decide) (by decide) (by decide))
            have hSB3 : c3.data.regs rSB = c0.data.regs rSB +
                (encPre enc L (l.take j)).length + 1 + (layEnc enc L l[j]).length := by
              rw [r3o rSB (by decide) (by decide), hc2, sbA, r1SB]
            have hdiv3 : (c3.data.regs rSB + 1) / w ≤
                (c0.data.regs rSB + (layEncList enc L l).length) / w := by
              rw [hSB3]; exact Nat.div_le_div_right (by omega)
            rw [hC3, List.length_singleton]; simp only [hB₀]; omega))
      have h34 := detBT_seq hD2 hDF (fun _ _ ec _ => by rw [ec])
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have h24 := detBT_seq hA1 h34 (fun _ _ ec _ => by rw [ec])
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have h14 := detBT_seq hD1 h24 (fun _ _ ec _ => by rw [ec])
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      refine ⟨_, h14.mono (fun _ e => e)
        (fun _ _ _ ⟨_, _, _, hfin⟩ _ => hfin)
        (fun _ _ _ => le_rfl) ?_⟩
      unfold tBL
      rw [List.getElem?_reverse (by omega), show l.length - 1 - k = j by omega,
        List.getElem?_eq_getElem hj_lt]
      simp [nlB1, nlB2]
    have hbs1 : 1 ≤ (layEncList enc L l).length := by
      rw [layEncList_head (enc := enc) (L := L) l]; simp
    obtain ⟨mP, rPR, rPHp, rPo⟩ := nlPre_facts c0 h1 hz
    have hD0 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) nlPre o
      (Pre := fun c => c = c0) (B := fun _ => B₀) hP
      (fun c ec => ec ▸ nlPre_safe c0 h1 (fits_mono hfitH (by simp only [hB₀, nlAlloc]; omega)))
      (fun c ec => by
        subst c
        simp +decide [nlPre, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
          h1]
        simp only [hB₀, nlAlloc]; omega)
    set cP := execs nlPre c0 with hcP
    have hpcP : cP.pc = o + 9 := by rw [hcP, execs_pc, hpc]; rfl
    have mPlow : ∀ x, x < c0.data.regs rR → cP.data.mem x = c0.data.mem x := fun x hx => by
      rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have rPx : ∀ i, ¬ NScratch i → i ≠ regHp → i ≠ rR → cP.data.regs i = c0.data.regs i :=
      fun i hi hh hR' => by
        obtain ⟨hX, hT, _, _, hN, _⟩ := nscr_ne hi
        exact rPo i hR' hX hT hN hh
    have hb0 := hbits; rw [layEncList_head (enc := enc) (L := L) l] at hb0
    obtain ⟨hbF0, -⟩ := (bitsAt_append (xs := [!l.isEmpty]) (ys := _)).mp hb0
    have hrd0 : RdPre w [!l.isEmpty] cP := by
      refine ⟨hw, (rPx rONE (by decide) (by decide) (by decide)).trans h1,
        (rPx rZ (by decide) (by decide) (by decide)).trans hz,
        (rPx rWR (by decide) (by decide) (by decide)).trans hwr, ?_, ?_⟩
      · rw [rPx rC (by decide) (by decide) (by decide),
          rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]
        refine bitsAt_frame hw (fun x hx => mPlow x ?_) hbF0
        simp only [List.length_singleton] at hx
        have : (c0.data.regs rSB + 1) / w ≤
            (c0.data.regs rSB + (layEncList enc L l).length) / w :=
          Nat.div_le_div_right (by omega)
        omega
      · rw [rPx rC (by decide) (by decide) (by decide),
          rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact fits_mono hfitS (by simp only [List.length_singleton]; omega)
    obtain ⟨gF0, hDF0_det, _, rFN, rFSB, mF, rFo⟩ :=
      flag_read (spec := spec) (M := M) (p := p) (rdAll w) _ _ cP hpcP hrd0 hRd0
    have hTBF0 := rdFix_blockTouched (spec := spec) (w := w) (M := M) (p := p) 1
      (if !l.isEmpty then 1 else 0) (o + 9) hw (by cases l.isEmpty <;> decide) hRd0
    rw [fixBits_one_bool, rdFix_length] at hTBF0
    have hDF0 := DetBT.of_detB_blockTouched hDF0_det
      (hTBF0.mono (Pre' := fun c => c = cP) (B' := fun _ => B₀)
        (fun c _ ec => ec ▸ hrd0)
        (fun c _ ec => by
          subst c
          have hCP : cP.data.regs rC = c0.data.regs rC :=
            rPx rC (by decide) (by decide) (by decide)
          have hSBP : cP.data.regs rSB = c0.data.regs rSB :=
            rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)
          have hdiv0 : (c0.data.regs rSB + 1) / w ≤
              (c0.data.regs rSB + (layEncList enc L l).length) / w :=
            Nat.div_le_div_right (by omega)
          rw [hCP, hSBP, List.length_singleton]; simp only [hB₀]; omega))
    set c1 := gF0 cP with hc1
    have hInv0 : nlInvRaw A l (c0.data.regs regHp) (c0.data.regs rR) (c0.data.regs rSB)
        c0.data.regs c0.data.mem l.length c1 := by
      refine ⟨le_rfl, ?_⟩
      rw [Nat.sub_self]
      refine ⟨Nat.zero_le _, ?_, ?_, ?_, ?_, fun i hi hh hR' => ?_, ?_, ?_, ?_, ?_,
        fun a ha hout => ?_⟩
      · rw [rFN]; cases l <;> rfl
      · rw [rFo rR (by decide), rPR]
      · rw [rFo regHp (by decide), rPHp, nhp_zero]
      · rw [rFSB, rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [encPre]
      · rw [rFo i hi, rPx i hi hh hR']
      · rw [mF, mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]
      · rw [mF, mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · rw [mF, mP, Function.update_of_ne (by omega), Function.update_self]
      · rw [mF, mP, Function.update_self]; rfl
      · rw [nhp_zero] at hout
        rw [mF, mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne ha]
    obtain ⟨_, hL⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p) (o := o + 9 + 16)
      (lb := 15 + (A_cap.len + (3 + 16))) (tBL A_cap.time l) (.eq rN rZ)
      (nlInvRaw A l (c0.data.regs regHp) (c0.data.regs rR) (c0.data.regs rSB) c0.data.regs
        c0.data.mem)
      (fun c => l.length - c.data.mem (c0.data.regs regHp)) B₀ hbr hj (fun _ _ _ h => h)
      (fun _ _ ⟨_, _, hN, _, _, _, hregs, _⟩ => by
        simp [condHolds, hN, (hregs rZ (by decide) (by decide) (by decide)).trans hz])
      (fun k _ _ ⟨hk, _, hN, _, _, _, hregs, _⟩ => by
        have hne : l.length - (k + 1) ≠ l.length := by omega
        simp [condHolds, hN, hne, (hregs rZ (by decide) (by decide) (by decide)).trans hz])
      (fun _ _ ⟨hk, _, _, _, _, _, _, _, hH, _⟩ => by simp only [hH]; omega)
      hBodyBT l.length
    have hEp := detBT_straight (spec := spec) (w := w) (M := M) (p := p) nlB2 _
      (Pre := nlInvRaw A l (c0.data.regs regHp) (c0.data.regs rR) (c0.data.regs rSB) c0.data.regs
        c0.data.mem 0)
      (B := fun _ => B₀) hE
      (fun c ⟨_, _, _, hRr, _, _, hregs, _⟩ =>
        nlB2_safe c ((hregs rONE (by decide) (by decide) (by decide)).trans h1)
          (by rw [hRr]; exact fits_mono hfitH (by omega)))
      (fun c ⟨_, _, _, hRr, _, _, hregs, _⟩ => by
        have cONE : c.data.regs rONE = 1 :=
          (hregs rONE (by decide) (by decide) (by decide)).trans h1
        simp +decide [nlB2, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
          RAMBinOp.eval, hRr, cONE]
        simp only [hB₀, nlAlloc]; omega)
    have hLE := detBT_seq hL hEp (fun _ _ _ h => h)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hFLE := detBT_seq hDF0 hLE (fun _ _ ec _ => by rw [ec, ← hc1]; exact hInv0)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hAll := detBT_seq hD0 hFLE (fun _ _ ec _ => by rw [ec])
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    exact ⟨_, hAll.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => le_rfl)
      (by rw [loopT_tBL]; dsimp only [ndesListCap]
          simp only [nlPre, nlB2, List.length_cons, List.length_nil]; omega)⟩
  obtain ⟨_, hP'⟩ := hP_all
  exact hP'.toBlockTouched

/-- **Saturating `sLayPtCap` touched bound:** every execution of `sLayPtCap` touches strictly
`< c.data.regs regHp + alloc v`. -/
theorem sLayPtCap_blockTouched {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hcapNat : Fits w capNat) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), adm ℓ Pt t = true →
      ∀ (o : ℕ) (v : t.denote),
        Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length →
        BlockAt p o ((sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).code o) →
        BlockTouched (spec := spec) w M p o
          (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).len
          (NDesPre w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v)
            ((sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).alloc v))
          (fun c => c.data.regs regHp +
            (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).alloc v)
  | .unit, h, ha, o, v, _, hc =>
      ndes_t w (aEnc ℓ Pt) hw (sLayPt ℓ Pt .unit h) (sLayPt_layW w .unit h) (spec := spec) M p o v
        (sLayPt_layOK hPt .unit h ha v) trivial hc
  | .bool, h, ha, o, v, _, hc =>
      ndes_t w (aEnc ℓ Pt) hw (sLayPt ℓ Pt .bool h) (sLayPt_layW w .bool h) (spec := spec) M p o v
        (sLayPt_layOK hPt .bool h ha v) trivial hc
  | .base b, h, ha, o, v, hfit, hc =>
      ndes_t w (aEnc ℓ Pt) hw (sLayPt ℓ Pt (.base b) h) (sLayPt_layW w (.base b) h) (spec := spec)
        M p o v (sLayPt_layOK hPt (.base b) h ha v)
        (by simpa only [sLayPt, layEnc, ValFitsW] using hfit) hc
  | .nat, _, _, o, v, _, hc => by
      simp only [sLayPtCap, ndesNatCap, sLayPt] at hc ⊢
      rw [Computational.Proofs.WordRAM.Native.DesI.layEnc_nat]
      change BlockTouched (spec := spec) w M p o 52
        (NDesPre w (BitCodec.encode v) 0) (fun c => c.data.regs regHp + 0)
      have hb51 : (rdNat o ++ clampRegCode capNat).length = 51 := by
        simp [rdNat_length, clampRegCode]
      obtain ⟨hbRC, hbSt⟩ := blockAt_app hc hb51
      obtain ⟨hbR, hbC⟩ := blockAt_app hbRC (rdNat_length o)
      obtain ⟨gR, hgR⟩ := (rdAll w spec M p).1 o v hbR
      rw [rdNat_length] at hgR
      have hRT := rdNat_blockTouched (spec := spec) (w := w) (M := M) (p := p) v o hbR
      rw [rdNat_length] at hRT
      have hR_bt := DetBT.of_detB_blockTouched hgR hRT
      have hP : ∃ g, DetBT (spec := spec) w M p o 52
          (NDesPre w (BitCodec.encode v) 0) g (fun _ _ => True)
          (Computational.Proofs.WordRAM.Native.LeafSpec.rdNatT v + 3 + 1)
          (fun c => c.data.regs regHp + 0) := by
        refine detBT_point _ _ _ (fun c0 _ hpre => ?_)
        set B₀ := c0.data.regs regHp + 0 with hB₀
        have hsR := hpre.sR; have hRhp := hpre.Rhp
        have hR1 := hR_bt.mono (Pre' := fun c => c = c0) (B' := fun _ => B₀)
          (fun c ec => ec ▸ rdPre_of hpre) (fun _ _ _ hq => hq)
          (fun c _ ec => by subst c; simp only [hB₀]; omega) le_rfl
        have hC := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
          (clampRegCode capNat) (o + 48)
          (Pre := fun _ => True) (B := fun _ => B₀) hbC
          (fun d _ => by
            have h1 : Fits w (capNat - d.data.regs rN) := fits_mono hcapNat (Nat.sub_le _ _)
            have h2 : Fits w (capNat - (capNat - d.data.regs rN)) :=
              fits_mono hcapNat (Nat.sub_le _ _)
            simp +decide [clampRegCode, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, hcapNat, h1, h2])
          (fun _ _ => by simp [clampRegCode, InstrsTouchedBelow, InstrTouchedBelow])
        have hRC := detBT_seq hR1 hC (fun _ _ _ _ => trivial)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        have hSt := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
          [.store rR rN] (o + (48 + 3))
          (Pre := fun d => d.data.regs rR = c0.data.regs rR) (B := fun _ => B₀) hbSt
          (fun _ _ => by simp [SafeAll, Safe])
          (fun d hd => by simp [InstrsTouchedBelow, InstrTouchedBelow, hd, hB₀]; omega)
        have hAll := detBT_seq hRC hSt
          (fun c _ ec hpost => by
            subst c
            obtain ⟨⟨_, _, _, hRg⟩, _⟩ := hpost
            have hRgc : (execs (clampRegCode capNat) (gR c0)).data.regs rR = (gR c0).data.regs rR := by
              simp +decide [clampRegCode, exec, set_regs]
            rw [hRgc, hRg rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        exact ⟨_, DetBT.len_eq (hAll.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
          (fun _ _ _ => le_rfl) (by simp [clampRegCode])) (by simp [clampRegCode])⟩
      obtain ⟨_, hP'⟩ := hP
      exact hP'.toBlockTouched
  | .prod t u, h, ha, o, (v1, v2), hfit, hc => by
      obtain ⟨ha1, ha2⟩ := Bool.and_eq_true_iff.1 ha
      have hfit1 : Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h.1) v1).length :=
        fits_mono hfit (by simp [sLayPt, layEnc])
      have hfit2 : Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt u h.2) v2).length :=
        fits_mono hfit (by simp [sLayPt, layEnc])
      let A := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h.1
      let B := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat u h.2
      simp only [sLayPtCap, ndesProdCap, sLayPt] at hc ⊢
      rw [layEnc_prod]
      obtain ⟨hP1, hrest⟩ := blockAt_app hc (by rfl : desProdP1.length = 6)
      obtain ⟨hAc, hrest⟩ := blockAt_app hrest (A.code_length _)
      obtain ⟨hP2, hrest⟩ := blockAt_app hrest (by rfl : desProdP2.length = 1)
      obtain ⟨hBc, hP3⟩ := blockAt_app hrest (B.code_length _)
      obtain ⟨gA, hA0⟩ := sLayPt_ndes_clamp_ok hw hcapNat hPt (spec := spec) M p t h.1 ha1 (o + 6)
        v1 hfit1 hAc
      have hAT := sLayPtCap_blockTouched hw hcapNat hPt (spec := spec) M p t h.1 ha1 (o + 6)
        v1 hfit1 hAc
      have hAd := DetBT.of_detB_blockTouched hA0 hAT
      obtain ⟨gB, hB0⟩ := sLayPt_ndes_clamp_ok hw hcapNat hPt (spec := spec) M p u h.2 ha2
        (o + 6 + A.len + 1) v2 hfit2 hBc
      have hBT := sLayPtCap_blockTouched hw hcapNat hPt (spec := spec) M p u h.2 ha2
        (o + 6 + A.len + 1) v2 hfit2 hBc
      have hBd := DetBT.of_detB_blockTouched hB0 hBT
      set bs1 := layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h.1) v1
      set bs2 := layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt u h.2) v2
      set n1 := A.alloc v1
      set n2 := B.alloc v2
      have hP : ∃ g, DetBT (spec := spec) w M p o (6 + (A.len + (1 + (B.len + 2))))
          (NDesPre w (bs1 ++ bs2) (3 + n1 + n2)) g (fun _ _ => True)
          (9 + A.time v1 + B.time v2) (fun c => c.data.regs regHp + (3 + n1 + n2)) := by
        refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
        set B₀ := c0.data.regs regHp + (3 + n1 + n2) with hB₀
        obtain ⟨hw', h1, h0, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre
        obtain ⟨hb1, hb2⟩ := (bitsAt_append (xs := bs1) (ys := bs2)).mp hbits
        simp only [List.length_append] at hsR hfitS hfitH
        obtain ⟨m1, r1R, r1Hp, r1o⟩ := desProdP1_facts c0 h1
        have hD1 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) desProdP1 o
          (Pre := fun c => c = c0) (B := fun _ => B₀) hP1
          (fun c ec => ec ▸ desProdP1_safe c0 h1 (fits_mono hfitH (by omega)))
          (fun c ec => by
            subst c
            simp +decide [desProdP1, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
              RAMBinOp.eval, h1]
            simp only [hB₀]; omega)
        set c1 := execs desProdP1 c0 with hc1
        have hpc1 : c1.pc = o + 6 := by rw [hc1, execs_pc, hpc]; rfl
        have r1o' : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c1.data.regs i = c0.data.regs i :=
          fun i hi hR hh => r1o i hR (nscr_ne hi).2.1 hh
        have r1C := r1o' rC (by decide) (by decide) (by decide)
        have r1SB : c1.data.regs rSB = c0.data.regs rSB := r1o rSB (by decide) (by decide) (by decide)
        have hm1 : ∀ x, x ≠ c0.data.regs rR → x ≠ c0.data.regs regHp + 1 + 1 →
            c1.data.mem x = c0.data.mem x := fun x hx1 hx2 => by
          rw [hc1, m1, Function.update_of_ne hx2, Function.update_of_ne hx1]
        have hdiv1 : (c0.data.regs rSB + bs1.length) / w ≤
            (c0.data.regs rSB + (bs1.length + bs2.length)) / w :=
          Nat.div_le_div_right (by omega)
        have hpreA : NDesPre w bs1 n1 c1 :=
          ⟨hw', (r1o' rONE (by decide) (by decide) (by decide)).trans h1,
            (r1o' rZ (by decide) (by decide) (by decide)).trans h0,
            (r1o' rWR (by decide) (by decide) (by decide)).trans hwr,
            by rw [r1C, r1SB]; exact bitsAt_frame hw' (fun x hx => hm1 x (by omega) (by omega)) hb1,
            by rw [r1C, r1SB, hc1, r1R]; omega, by rw [hc1, r1R, r1Hp]; omega,
            by rw [r1C, r1SB]; exact fits_mono hfitS (by omega),
            by rw [hc1, r1Hp]; exact fits_mono hfitH (by omega)⟩
        have hA1 := hAd.mono (Pre' := fun c => c = c1) (B' := fun _ => B₀)
          (fun c ec => ec ▸ hpreA) (fun _ _ _ hq => hq)
          (fun c _ ec => by subst c; rw [hc1, r1Hp]; simp only [hB₀]; omega) le_rfl
        set c2 := gA c1 with hc2
        obtain ⟨hpc2, ⟨⟨hpA, sbA, _, memA, regsA⟩, _⟩, -⟩ := hAd.facts hpc1 hpreA
        rw [r1Hp] at hpA memA; rw [r1R] at memA; rw [r1SB] at sbA
        have r2o : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c2.data.regs i = c0.data.regs i :=
          fun i hi hR hh => by rw [hc2, regsA i hi hh, r1o' i hi hR hh]
        have r2R : c2.data.regs rR = c0.data.regs regHp := by
          rw [hc2, regsA rR (by decide) (by decide), r1R]
        have c2ONE : c2.data.regs rONE = 1 :=
          (r2o rONE (by decide) (by decide) (by decide)).trans h1
        set c3 := execs desProdP2 c2 with hc3
        obtain ⟨m3, r3R, r3o⟩ := desProdP2_facts c2
        rw [r2R, c2ONE] at r3R
        have hD2 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) desProdP2 (o + 6 + A.len)
          (Pre := fun c => c = c2) (B := fun _ => B₀) hP2
          (fun c ec => ec ▸ desProdP2_safe c2 c2ONE (by rw [r2R]; exact fits_mono hfitH (by omega)))
          (fun _ _ => by simp [desProdP2, InstrsTouchedBelow, InstrTouchedBelow])
        have hpc3 : c3.pc = o + 6 + A.len + 1 := by rw [hc3, execs_pc, hc2, hpc2]; rfl
        have r3o' : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c3.data.regs i = c0.data.regs i :=
          fun i hi hR hh => by rw [r3o i hR, r2o i hi hR hh]
        have r3Hp : c3.data.regs regHp = c0.data.regs regHp + 1 + 1 + 1 + n1 := by
          rw [r3o regHp (by decide), hc2, hpA]
        have r3SB : c3.data.regs rSB = c0.data.regs rSB + bs1.length := by
          rw [r3o rSB (by decide), hc2, sbA]
        have r3C := r3o' rC (by decide) (by decide) (by decide)
        have hm3 : ∀ x, x < c0.data.regs regHp → x ≠ c0.data.regs rR → c3.data.mem x = c0.data.mem x :=
          fun x hx1 hx2 => by
            rw [m3, hc2, memA x (by omega) (Or.inl (by omega)), hm1 x hx2 (by omega)]
        have hdiv2 : (c0.data.regs rSB + bs1.length + bs2.length) / w =
            (c0.data.regs rSB + (bs1.length + bs2.length)) / w := by rw [Nat.add_assoc]
        have hpreB : NDesPre w bs2 n2 c3 :=
          ⟨hw', (r3o' rONE (by decide) (by decide) (by decide)).trans h1,
            (r3o' rZ (by decide) (by decide) (by decide)).trans h0,
            (r3o' rWR (by decide) (by decide) (by decide)).trans hwr,
            by rw [r3C, r3SB]; exact bitsAt_frame hw' (fun x hx => hm3 x (by omega) (by omega)) hb2,
            by rw [r3C, r3SB, r3R]; omega, by rw [r3R, r3Hp]; omega,
            by rw [r3C, r3SB]; exact fits_mono hfitS (by omega),
            by rw [r3Hp]; exact fits_mono hfitH (by omega)⟩
        have hB3 := hBd.mono (Pre' := fun c => c = c3) (B' := fun _ => B₀)
          (fun c ec => ec ▸ hpreB) (fun _ _ _ hq => hq)
          (fun c _ ec => by subst c; rw [r3Hp]; simp only [hB₀]; omega) le_rfl
        set c4 := gB c3 with hc4
        obtain ⟨_, ⟨⟨_, _, _, _, regsB⟩, _⟩, -⟩ := hBd.facts hpc3 hpreB
        have r4R : c4.data.regs rR = c0.data.regs regHp + 1 := by
          rw [hc4, regsB rR (by decide) (by decide), r3R]
        have c4ONE : c4.data.regs rONE = 1 := by
          rw [hc4, regsB rONE (by decide) (by decide),
            r3o' rONE (by decide) (by decide) (by decide), h1]
        have hD3 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) desRestoreR _
          (Pre := fun c => c = c4) (B := fun _ => B₀) hP3
          (fun c ec => ec ▸ desRestoreR_safe c4 c4ONE (by rw [r4R]; exact fits_mono hfitH (by omega)))
          (fun c ec => by
            subst c
            simp +decide [desRestoreR, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
              RAMBinOp.eval, r4R, c4ONE]
            simp only [hB₀]; omega)
        have h34 := detBT_seq hB3 hD3 (fun _ _ ec _ => by rw [ec])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        have h24 := detBT_seq hD2 h34 (fun _ _ ec _ => by rw [ec])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        have h14 := detBT_seq hA1 h24 (fun _ _ ec _ => by rw [ec])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        have h04 := detBT_seq hD1 h14 (fun _ _ ec _ => by rw [ec])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        exact ⟨_, h04.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
          (fun _ _ _ => le_rfl)
          (by simp only [desProdP1, desProdP2, desRestoreR, List.length_cons, List.length_nil]
              dsimp only [A, B]; omega)⟩
      obtain ⟨_, hP'⟩ := hP
      exact hP'.toBlockTouched
  | .opt t, h, _, o, none, _, hc => by
      let A := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h
      change BlockAt p o ((ndesOptCap A).code o) at hc
      simp only [sLayPtCap, ndesOptCap, sLayPt] at hc ⊢
      rw [layEnc_opt_none]
      obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
      obtain ⟨hbr, hj, _, hT⟩ := iteC_parts (p := p) hI
      have hEl : (desOptArmP ++ (A.code (o + 16 + 1 + 5) ++ desRestoreR)).length =
          5 + (A.len + 2) := by simp [desOptArmP, desRestoreR, A.code_length]; omega
      simp only [hEl, List.length_singleton] at hbr hj hT
      have hP : ∃ g, DetBT (spec := spec) w M p o (16 + ((5 + (A.len + 2)) + 2 + 1))
          (NDesPre w [false] 0) g (fun _ _ => True) 27
          (fun c => c.data.regs regHp + 0) := by
        refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
        obtain ⟨g, hD0, _, r1N, _, _, r1o⟩ :=
          tag_read_BT (spec := spec) (M := M) (p := p) false [] 0 o c0 hpc hpre hRd
        set c1 := g c0
        have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
        have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
        have hTN := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.store rR rZ] _
          (Pre := fun c => c = goto c1 (o + 16 + (5 + (A.len + 2)) + 2))
          (B := fun _ => c0.data.regs regHp + 0) hT
          (fun _ _ => by simp [SafeAll, Safe])
          (fun c ec => by
            subst c; have := hpre.Rhp
            simp [InstrsTouchedBelow, InstrTouchedBelow, goto_data, r1R]; omega)
        have hI2 := detBT_ite_true (.eq rN rZ) (Pre := fun c => c = c1)
          (B := fun _ => c0.data.regs regHp + 0) hbr hj hTN
          (fun c _ ec => by subst c; simp [condHolds, r1N, h1Z])
          (fun _ _ ec => by rw [ec]) (fun _ _ _ => le_rfl)
        have h01 := detBT_seq hD0 hI2 (fun _ _ ec _ => by rw [ec])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        exact ⟨_, h01.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
          (fun _ _ _ => le_rfl) le_rfl⟩
      obtain ⟨_, hP'⟩ := hP
      exact hP'.toBlockTouched
  | .opt t, h, ha, o, some a, hfit, hc => by
      have hfita : Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) a).length :=
        fits_mono hfit (by simp [sLayPt, layEnc])
      let A := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h
      change BlockAt p o ((ndesOptCap A).code o) at hc
      simp only [sLayPtCap, ndesOptCap, sLayPt] at hc ⊢
      rw [layEnc_opt_some]
      obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
      have hEl : (desOptArmP ++ (A.code (o + 16 + 1 + 5) ++ desRestoreR)).length =
          5 + (A.len + 2) := by simp [desOptArmP, desRestoreR, A.code_length]; omega
      simp only [hEl, List.length_singleton] at hbr hj hT
      obtain ⟨hPb, hrest⟩ := blockAt_app hE (by rfl : desOptArmP.length = 5)
      obtain ⟨hAc, hRb⟩ := blockAt_app hrest (A.code_length _)
      obtain ⟨gA, hA0⟩ := sLayPt_ndes_clamp_ok hw hcapNat hPt (spec := spec) M p t h ha
        (o + 16 + 1 + 5) a hfita hAc
      have hAT := sLayPtCap_blockTouched hw hcapNat hPt (spec := spec) M p t h ha
        (o + 16 + 1 + 5) a hfita hAc
      have hAd := DetBT.of_detB_blockTouched hA0 hAT
      have hP : ∃ g, DetBT (spec := spec) w M p o (16 + ((5 + (A.len + 2)) + 2 + 1))
          (NDesPre w (true :: layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) a) (2 + A.alloc a)) g
          (fun _ _ => True) (33 + A.time a)
          (fun c => c.data.regs regHp + (2 + A.alloc a)) := by
        refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
        have hpre0 : NDesPre w ([true] ++ layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) a)
            (0 + 2 + A.alloc a) c0 := by
          rw [show 0 + 2 + A.alloc a = 2 + A.alloc a by omega]; exact hpre
        have hRhp := hpre.Rhp
        have hfitH := hpre.fitH
        simp only [List.length_cons] at hfitH
        obtain ⟨g, hD0, _, r1N, r1SB, m1, r1o⟩ :=
          tag_read_BT (spec := spec) (M := M) (p := p) true _ (2 + A.alloc a) o c0 hpc hpre hRd
        set c1 := g c0
        have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
        have h1ONE : c1.data.regs rONE = 1 := (r1o rONE (by decide)).trans hpre.one
        have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
        have r1Hp : c1.data.regs regHp = c0.data.regs regHp := r1o regHp (by decide)
        obtain ⟨mP, rPR, rPHp, rPo⟩ := desOptArmP_facts (goto c1 (o + 16 + 1)) h1ONE
        simp only [goto_data, m1, r1R, r1Hp] at mP rPR rPHp rPo
        have hsafeP : SafeAll w desOptArmP (goto c1 (o + 16 + 1)) := by
          simp +decide [desOptArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval,
            h1ONE, r1Hp]
          exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩
        have htchP : InstrsTouchedBelow (c0.data.regs regHp + (0 + 2 + A.alloc a))
            desOptArmP (goto c1 (o + 16 + 1)) := by
          simp +decide [desOptArmP, goto, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, h1ONE, r1R, r1Hp]
          omega
        obtain ⟨_, hE2⟩ := arm_coreQ_BT (spec := spec) (M := M) (p := p) (enc := aEnc ℓ Pt)
          (Q := fun _ => True) (clampNat capNat t h a) [true] _ _ _ _ gA desOptArmP 5 0
          (o + 16 + 1) c0 (goto c1 (o + 16 + 1)) rfl hPb
          (hAd.mono (fun _ h' => h'.1) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl)
          hRb hpre0 hsafeP htchP (by omega) (by omega)
          (by rw [rPo rSB (by decide) (by decide) (by decide)]; exact r1SB)
          (fun i hi hR' hh => by rw [rPo i hR' (nscr_ne hi).2.1 hh]; exact r1o i hi)
          (fun x hx hout => by
            rw [mP, Function.update_of_ne (by rcases hout with h' | h' <;> omega),
              Function.update_of_ne hx])
          trivial
        have hI2 := detBT_ite_false (.eq rN rZ) (Pre := fun c => c = c1)
          (B := fun _ => c0.data.regs regHp + (2 + A.alloc a)) hbr hj
          (by simpa [Nat.zero_add] using hE2)
          (fun c _ ec => by subst c; simp [condHolds, r1N, h1Z])
          (fun _ _ ec => by rw [ec]) (fun _ _ _ => le_rfl)
        have h01 := detBT_seq hD0 hI2 (fun _ _ ec _ => by rw [ec])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        exact ⟨_, h01.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
          (fun _ _ _ => le_rfl) (by dsimp only [A]; omega)⟩
      obtain ⟨_, hP'⟩ := hP
      exact hP'.toBlockTouched
  | .sum t u, h, ha, o, .inl a, hfit, hc => by
      obtain ⟨ha1, _⟩ := Bool.and_eq_true_iff.1 ha
      have hfita : Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h.1) a).length :=
        fits_mono hfit (by simp [sLayPt, layEnc])
      let A := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h.1
      let B := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat u h.2
      change BlockAt p o ((ndesSumCap A B).code o) at hc
      simp only [sLayPtCap, ndesSumCap, sLayPt] at hc ⊢
      rw [layEnc_sum_inl]
      obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
      obtain ⟨hbr, hj, _, hT⟩ := iteC_parts (p := p) hI
      have hEl : (desSumArmP rONE ++ (B.code (o + 16 + 1 + 7) ++ desRestoreR)).length =
          7 + (B.len + 2) := by simp [desSumArmP, desRestoreR, B.code_length]; omega
      simp only [hEl] at hbr hj hT
      have hTl :
          (desSumArmP rZ ++ (A.code (o + 16 + (7 + (B.len + 2)) + 2 + 7) ++ desRestoreR)).length =
            7 + (A.len + 2) := by simp [desSumArmP, desRestoreR, A.code_length]; omega
      simp only [hTl] at hj
      obtain ⟨hPb, hrest⟩ := blockAt_app hT (by rfl : (desSumArmP rZ).length = 7)
      obtain ⟨hAc, hRb⟩ := blockAt_app hrest (A.code_length _)
      obtain ⟨gA, hA0⟩ := sLayPt_ndes_clamp_ok hw hcapNat hPt (spec := spec) M p t h.1 ha1 _ a hfita
        hAc
      have hAT := sLayPtCap_blockTouched hw hcapNat hPt (spec := spec) M p t h.1 ha1 _ a hfita hAc
      have hAd := DetBT.of_detB_blockTouched hA0 hAT
      have hP : ∃ g, DetBT (spec := spec) w M p o (16 + ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2))))
          (NDesPre w (false :: layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h.1) a) (3 + A.alloc a)) g
          (fun _ _ => True) (35 + A.time a)
          (fun c => c.data.regs regHp + (3 + A.alloc a)) := by
        refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
        have hpre0 : NDesPre w ([false] ++ layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h.1) a)
            (1 + 2 + A.alloc a) c0 := by
          rw [show 1 + 2 + A.alloc a = 3 + A.alloc a by omega]; exact hpre
        have hRhp := hpre.Rhp
        have hfitH := hpre.fitH
        simp only [List.length_cons] at hfitH
        obtain ⟨g, hD0, _, r1N, r1SB, m1, r1o⟩ :=
          tag_read_BT (spec := spec) (M := M) (p := p) false _ (3 + A.alloc a) o c0 hpc hpre hRd
        set c1 := g c0
        have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
        have h1ONE : c1.data.regs rONE = 1 := (r1o rONE (by decide)).trans hpre.one
        have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
        have r1Hp : c1.data.regs regHp = c0.data.regs regHp := r1o regHp (by decide)
        obtain ⟨mP, rPR, rPHp, rPo⟩ :=
          desSumArmP_facts rZ (Or.inl rfl) (goto c1 (o + 16 + (7 + (B.len + 2)) + 2)) h1ONE
        simp only [goto_data, m1, r1R, r1Hp, h1Z] at mP rPR rPHp rPo
        have hsafeP : SafeAll w (desSumArmP rZ) (goto c1 (o + 16 + (7 + (B.len + 2)) + 2)) := by
          simp +decide [desSumArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval,
            h1ONE, r1Hp]
          exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩
        have htchP : InstrsTouchedBelow (c0.data.regs regHp + (1 + 2 + A.alloc a))
            (desSumArmP rZ) (goto c1 (o + 16 + (7 + (B.len + 2)) + 2)) := by
          simp +decide [desSumArmP, goto, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, h1ONE, r1R, r1Hp]
          omega
        obtain ⟨_, hE2⟩ := arm_coreQ_BT (spec := spec) (M := M) (p := p) (enc := aEnc ℓ Pt)
          (Q := fun _ => True) (clampNat capNat t h.1 a) [false] _ _ _ _ gA (desSumArmP rZ) 7 1
          (o + 16 + (7 + (B.len + 2)) + 2) c0 (goto c1 (o + 16 + (7 + (B.len + 2)) + 2)) rfl hPb
          (hAd.mono (fun _ h' => h'.1) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl)
          hRb hpre0 hsafeP htchP (by omega) (by omega)
          (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide)]; exact r1SB)
          (fun i hi hR' hh => by
            rw [rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh]; exact r1o i hi)
          (fun x hx hout => by
            rw [mP, Function.update_of_ne (by rcases hout with h' | h' <;> omega),
              Function.update_of_ne (by rcases hout with h' | h' <;> omega),
              Function.update_of_ne hx])
          trivial
        have hI2 := detBT_ite_true (.eq rN rZ) (Pre := fun c => c = c1)
          (B := fun _ => c0.data.regs regHp + (3 + A.alloc a)) hbr hj
          (by rw [show 1 + 2 + A.alloc a = 3 + A.alloc a by omega] at hE2; exact hE2)
          (fun c _ ec => by subst c; simp [condHolds, r1N, h1Z])
          (fun _ _ ec => by rw [ec]) (fun _ _ _ => le_rfl)
        have h01 := detBT_seq hD0 hI2 (fun _ _ ec _ => by rw [ec])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        exact ⟨_, h01.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
          (fun _ _ _ => le_rfl) (by dsimp only [A, B]; omega)⟩
      obtain ⟨_, hP'⟩ := hP
      exact hP'.toBlockTouched
  | .sum t u, h, ha, o, .inr bv, hfit, hc => by
      obtain ⟨_, ha2⟩ := Bool.and_eq_true_iff.1 ha
      have hfitb : Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt u h.2) bv).length :=
        fits_mono hfit (by simp [sLayPt, layEnc])
      let A := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h.1
      let B := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat u h.2
      change BlockAt p o ((ndesSumCap A B).code o) at hc
      simp only [sLayPtCap, ndesSumCap, sLayPt] at hc ⊢
      rw [layEnc_sum_inr]
      obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
      have hEl : (desSumArmP rONE ++ (B.code (o + 16 + 1 + 7) ++ desRestoreR)).length =
          7 + (B.len + 2) := by simp [desSumArmP, desRestoreR, B.code_length]; omega
      simp only [hEl] at hbr hj hT
      have hTl :
          (desSumArmP rZ ++ (A.code (o + 16 + (7 + (B.len + 2)) + 2 + 7) ++ desRestoreR)).length =
            7 + (A.len + 2) := by simp [desSumArmP, desRestoreR, A.code_length]; omega
      simp only [hTl] at hj
      obtain ⟨hPb, hrest⟩ := blockAt_app hE (by rfl : (desSumArmP rONE).length = 7)
      obtain ⟨hAc, hRb⟩ := blockAt_app hrest (B.code_length _)
      obtain ⟨gB, hB0⟩ := sLayPt_ndes_clamp_ok hw hcapNat hPt (spec := spec) M p u h.2 ha2 _ bv
        hfitb hAc
      have hBT := sLayPtCap_blockTouched hw hcapNat hPt (spec := spec) M p u h.2 ha2 _ bv hfitb hAc
      have hBd := DetBT.of_detB_blockTouched hB0 hBT
      have hP : ∃ g, DetBT (spec := spec) w M p o (16 + ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2))))
          (NDesPre w (true :: layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt u h.2) bv) (3 + B.alloc bv)) g
          (fun _ _ => True) (35 + B.time bv)
          (fun c => c.data.regs regHp + (3 + B.alloc bv)) := by
        refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
        have hpre0 : NDesPre w ([true] ++ layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt u h.2) bv)
            (1 + 2 + B.alloc bv) c0 := by
          rw [show 1 + 2 + B.alloc bv = 3 + B.alloc bv by omega]; exact hpre
        have hRhp := hpre.Rhp
        have hfitH := hpre.fitH
        simp only [List.length_cons] at hfitH
        obtain ⟨g, hD0, _, r1N, r1SB, m1, r1o⟩ :=
          tag_read_BT (spec := spec) (M := M) (p := p) true _ (3 + B.alloc bv) o c0 hpc hpre hRd
        set c1 := g c0
        have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
        have h1ONE : c1.data.regs rONE = 1 := (r1o rONE (by decide)).trans hpre.one
        have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
        have r1Hp : c1.data.regs regHp = c0.data.regs regHp := r1o regHp (by decide)
        obtain ⟨mP, rPR, rPHp, rPo⟩ :=
          desSumArmP_facts rONE (Or.inr rfl) (goto c1 (o + 16 + 1)) h1ONE
        simp only [goto_data, m1, r1R, r1Hp, h1ONE] at mP rPR rPHp rPo
        have hsafeP : SafeAll w (desSumArmP rONE) (goto c1 (o + 16 + 1)) := by
          simp +decide [desSumArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval,
            h1ONE, r1Hp]
          exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩
        have htchP : InstrsTouchedBelow (c0.data.regs regHp + (1 + 2 + B.alloc bv))
            (desSumArmP rONE) (goto c1 (o + 16 + 1)) := by
          simp +decide [desSumArmP, goto, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, h1ONE, r1R, r1Hp]
          omega
        obtain ⟨_, hE2⟩ := arm_coreQ_BT (spec := spec) (M := M) (p := p) (enc := aEnc ℓ Pt)
          (Q := fun _ => True) (clampNat capNat u h.2 bv) [true] _ _ _ _ gB (desSumArmP rONE) 7 1
          (o + 16 + 1) c0 (goto c1 (o + 16 + 1)) rfl hPb
          (hBd.mono (fun _ h' => h'.1) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl)
          hRb hpre0 hsafeP htchP (by omega) (by omega)
          (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide)]; exact r1SB)
          (fun i hi hR' hh => by
            rw [rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh]; exact r1o i hi)
          (fun x hx hout => by
            rw [mP, Function.update_of_ne (by rcases hout with h' | h' <;> omega),
              Function.update_of_ne (by rcases hout with h' | h' <;> omega),
              Function.update_of_ne hx])
          trivial
        have hI2 := detBT_ite_false (.eq rN rZ) (Pre := fun c => c = c1)
          (B := fun _ => c0.data.regs regHp + (3 + B.alloc bv)) hbr hj
          (by rw [show 1 + 2 + B.alloc bv = 3 + B.alloc bv by omega] at hE2; exact hE2)
          (fun c _ ec => by subst c; simp [condHolds, r1N, h1Z])
          (fun _ _ ec => by rw [ec]) (fun _ _ _ => le_rfl)
        have h01 := detBT_seq hD0 hI2 (fun _ _ ec _ => by rw [ec])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        exact ⟨_, h01.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
          (fun _ _ _ => le_rfl) (by dsimp only [A, B]; omega)⟩
      obtain ⟨_, hP'⟩ := hP
      exact hP'.toBlockTouched
  | .list t, h, ha, o, l, hfit, hc => by
      simp only [sLayPt, layEnc] at hfit
      exact ndesList_map_blockTouched (spec := spec) M p
        (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t h) (sLayPt_layW w (.list t) h))
        (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h)
        (sLayPtCap_alloc_eq_local hw t h)
        (clampNat capNat t h) o l
        (fun j hj hAc =>
          have hfj : Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) l[j]).length :=
            fits_mono hfit (mem_layEnc_le_layEncList (sLayPt ℓ Pt t h) l l[j]
              (List.getElem_mem hj))
          ⟨sLayPt_ndes_clamp_ok hw hcapNat hPt (spec := spec) M p t h ha _ l[j] hfj hAc,
           sLayPtCap_blockTouched hw hcapNat hPt (spec := spec) M p t h ha _ l[j] hfj hAc⟩)
        hc
  | .tbl _, h, _, _, _, _, _ => h.elim

private theorem list_cost_cap_local {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (L : Lay t) (A : NDesCap w t) (K : ℕ)
    (hA : ∀ a, A.alloc a + A.time a ≤ K * ((layEnc enc L a).length + 1)) :
    ∀ l : List t.denote,
      (ndesListCap A).alloc l + (ndesListCap A).time l ≤
        (K + 47) * ((layEncList enc L l).length + 1)
  | [] => by simp [ndesListCap, layEncList]; omega
  | a :: l => by
      have ih := list_cost_cap_local L A K hA l
      have ha := hA a
      simp only [ndesListCap, List.map_cons, List.sum_cons, layEncList, List.length_cons,
        List.length_append] at ih ⊢
      nlinarith [ih, ha]

private theorem sLayPtCap_cost_local {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (v : t.denote),
      (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).alloc v +
        (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).time v ≤
      layK (sLayPt ℓ Pt t h) * ((layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length + 1)
  | .unit, h, v => ndes_cost hw (sLayPt ℓ Pt .unit h) (sLayPt_layW w .unit h) v
  | .bool, h, v => ndes_cost hw (sLayPt ℓ Pt .bool h) (sLayPt_layW w .bool h) v
  | .base b, h, v => ndes_cost hw (sLayPt ℓ Pt (.base b) h) (sLayPt_layW w (.base b) h) v
  | .nat, _, v => by
      have hge : 2 ≤ (BitCodec.encode v).length := by rw [encode_nat_length_eq]; omega
      simp only [sLayPtCap, ndesNatCap, sLayPt, layK, layEnc,
        Computational.Proofs.WordRAM.Native.LeafSpec.rdNatT]
      omega
  | .prod t u, h, v => by
      have ih1 := sLayPtCap_cost_local (capNat := capNat) hw t h.1 v.1
      have ih2 := sLayPtCap_cost_local (capNat := capNat) hw u h.2 v.2
      simp only [sLayPtCap, ndesProdCap, sLayPt, layK, layEnc, List.length_append] at ih1 ih2 ⊢
      nlinarith [ih1, ih2]
  | .opt _, _, none => by simp [sLayPtCap, ndesOptCap, sLayPt, layK, layEnc]; omega
  | .opt t, h, some a => by
      have ih := sLayPtCap_cost_local (capNat := capNat) hw t h a
      simp only [sLayPtCap, ndesOptCap, sLayPt, layK, layEnc, List.length_cons] at ih ⊢
      nlinarith [ih]
  | .sum t _, h, .inl a => by
      have ih := sLayPtCap_cost_local (capNat := capNat) hw t h.1 a
      simp only [sLayPtCap, ndesSumCap, sLayPt, layK, layEnc, List.length_cons] at ih ⊢
      nlinarith [ih]
  | .sum _ u, h, .inr b => by
      have ih := sLayPtCap_cost_local (capNat := capNat) hw u h.2 b
      simp only [sLayPtCap, ndesSumCap, sLayPt, layK, layEnc, List.length_cons] at ih ⊢
      nlinarith [ih]
  | .list t, h, l => by
      have := list_cost_cap_local (enc := aEnc ℓ Pt) (sLayPt ℓ Pt t h)
        (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h) (layK (sLayPt ℓ Pt t h))
        (fun a => sLayPtCap_cost_local (capNat := capNat) hw t h a) l
      simpa only [sLayPtCap, sLayPt, layK, layEnc] using this
  | .tbl _, h, _ => h.elim

private theorem sLayPtCap_cost65_local {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), tyNoList t = true → ∀ (v : t.denote),
      (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).alloc v +
        (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).time v ≤
      65 * (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length +
        Computational.Proofs.WordRAM.Session.Fig8TightCodecs.layConst65 (sLayPt ℓ Pt t h) :=
  Computational.Proofs.WordRAM.Session.Fig8TightCodecs.sLayPtCap_cost_65 hw

/-- **`sLayPtDesCodeCap` meets `DesFOKNT` (`ndesTD`)** on any `adm` type `t`. -/
theorem sLayPt_desFOKNT_clamp {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hcapNat : Fits w capNat) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ)
    (hc : BlockAt p o (sLayPtDesCodeCap (ℓ := ℓ) (Pt := Pt) w hw capNat t (adm_noTbl t ha) o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p o
      (sLayPtDesLenCap (ℓ := ℓ) (Pt := Pt) w hw capNat t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t
      (ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => ∃ y,
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y ∧
        Fits w bs.length ∧
        v = clampNat capNat t (adm_noTbl t ha) y) := by
  let hnt := adm_noTbl t ha
  let D := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t hnt
  refine nw_desFOKNT_bs D.code D.len D.code_length D.qfree D.alloc D.time hw M p o hb
    regC regQ regT regX (· = regFp) (ndesTD (sLayPt ℓ Pt t hnt) w) _
    nwRegs_regC_regQ regX_ne_regHp
    Computational.Proofs.WordRAM.Native.PqAnsBridge.keep_regFp
    (fun bs v ⟨y, hbs, hfit, hv⟩ hbD => ?_) hc
  subst hbs; subst hv
  refine ⟨y, ?_,
    sLayPt_ndes_clamp_ok hw hcapNat hPt (spec := spec) M p t hnt ha (o + 8) y hfit hbD,
    sLayPtCap_blockTouched hw hcapNat hPt (spec := spec) M p t hnt ha (o + 8) y hfit hbD⟩
  have hcst := sLayPtCap_cost_local (capNat := capNat) hw t hnt y
  dsimp only [D, ndesTD] at hcst ⊢
  nlinarith [hcst]

/-- **Tight `67`-slope (`ndesTD65`) `DesFOKNT` for `sLayPtDesCodeCap`** on any list-free `adm`
type (`tyNoList t = true`). -/
theorem sLayPt_desFOKNT_clamp65 {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (hcapNat : Fits w capNat)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (hnl : tyNoList t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ)
    (hc : BlockAt p o (sLayPtDesCodeCap (ℓ := ℓ) (Pt := Pt) w hw capNat t (adm_noTbl t ha) o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p o
      (sLayPtDesLenCap (ℓ := ℓ) (Pt := Pt) w hw capNat t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t
      (ndesTD65 (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => ∃ y,
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y ∧
        Fits w bs.length ∧
        v = clampNat capNat t (adm_noTbl t ha) y) := by
  let hnt := adm_noTbl t ha
  let D := sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t hnt
  refine nw_desFOKNT_bs D.code D.len D.code_length D.qfree D.alloc D.time hw M p o hb
    regC regQ regT regX (· = regFp) (ndesTD65 (sLayPt ℓ Pt t hnt) w) _
    nwRegs_regC_regQ regX_ne_regHp
    Computational.Proofs.WordRAM.Native.PqAnsBridge.keep_regFp
    (fun bs v ⟨y, hbs, hfit, hv⟩ hbD => ?_) hc
  subst hbs; subst hv
  refine ⟨y, ?_,
    sLayPt_ndes_clamp_ok hw hcapNat hPt (spec := spec) M p t hnt ha (o + 8) y hfit hbD,
    sLayPtCap_blockTouched hw hcapNat hPt (spec := spec) M p t hnt ha (o + 8) y hfit hbD⟩
  have hcst := sLayPtCap_cost65_local (capNat := capNat) hw t hnt hnl y
  dsimp only [D, ndesTD65] at hcst ⊢
  omega

/-- **Tight `67`-slope (`ndesTD65`) `DesFOKNT` for `sLayPtDesCode`** preserving `{regFp, regSt}`
on any list-free `adm` type (`tyNoList t = true`). -/
theorem sLayPt_desFOKNT_fpSt65 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (hnl : tyNoList t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ)
    (hc : BlockAt p o (sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (fun i => i = regFp ∨ i = regSt) t
      (ndesTD65 (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v =>
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
        ValFitsW w (aEnc ℓ Pt) t v) := by
  let hnt := adm_noTbl t ha
  exact ndes_desFOKNT (sLayPt ℓ Pt t hnt) (sLayPt_layW w t hnt) hw M p o hb regC regQ regT regX
    (fun i => i = regFp ∨ i = regSt) (ndesTD65 (sLayPt ℓ Pt t hnt) w) _
    nwRegs_regC_regQ regX_ne_regHp
    (fun i hi => by
      rcases hi with rfl | rfl
      · exact Computational.Proofs.WordRAM.Native.PqAnsBridge.keep_regFp regFp rfl
      · exact keep_regSt regSt rfl)
    (fun bs v ⟨hbs, hvf⟩ => by
      have hno : Computational.Proofs.WordRAM.Native.DesSlope.NoListLay
          (sLayPt ℓ Pt t hnt) = true :=
        (Computational.Proofs.WordRAM.Session.Fig8TightCodecs.noListLay_sLayPt_eq t hnt).trans hnl
      have hcst := Computational.Proofs.WordRAM.Session.Fig8TightCodecs.ndes_cost_65
        (enc := aEnc ℓ Pt) hw (sLayPt ℓ Pt t hnt) (sLayPt_layW w t hnt) hno v
      refine ⟨hbs, sLayPt_layOK hPt t hnt ha v, hvf, ?_⟩
      rw [hbs]
      dsimp only [ndesTD65]
      omega)
    hc

private theorem queryTailN_clamp {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A₀ : AnsPred I} {p : RAMProgram numRegs} {oG lG lD hb dst : ℕ} {tG tD : ℕ → ℕ}
    {rawT : Ty S}
    (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote) (a : (I.cod g).denote) (v : rawT.denote)
    (hA₀ : A₀ g x a)
    (hG : AGuardOK w M A₀ p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → rawT.denote → Prop}
    (hD : DesFOKN (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep
      rawT tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst))
    (eP eQ bs : List Bool) (hIn : In bs v)
    (heP : eP = BitCodec.encode
      (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q))
    (heQ : eQ = BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    (hsplit : eP = eQ ++ bs) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG (lG + 4 + lD + 3)
        (TailPre w eP eQ hb dst (tD bs.length))
        (fun c c' => c' = gK c ∧ TailPost w enc rawT v eP hb dst (tD bs.length) c c')
        (tG eP.length + 4 + tD bs.length + 3) (fun c => pure (some (gK c))) := by
  have hlen : eP.length = eQ.length + bs.length := by rw [hsplit, List.length_append]
  have hPk : (packBits w eP).length ≤ eP.length := packBits_length_le hw eP
  obtain ⟨gG, hGB⟩ := hG g x a (spec := wireSpec I)
  rw [← heP, ← heQ] at hGB
  have hG1 := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c)))
      (fun _ _ => by simp [hA₀]))
    (Pre' := TailPre w eP eQ hb dst (tD bs.length))
    (Post' := fun c c' => (c' = gG c ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
      c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
      c'.data.regs regQ = c.data.regs regQ) ∧ TailPre w eP eQ hb dst (tD bs.length) c)
    (fun c _ hc => ⟨hc.1, hc.2.1⟩) (fun _ _ _ hc _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
  have h3 := straight_spec (spec := wireSpec I) w M p qSeg3N (oG + lG) hS3
  have h12 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq hG1 h3
    (fun _ _ _ _ h => by
      obtain ⟨⟨-, _, _, hhp, hC, hT, _⟩, ⟨hTl, _, _⟩, _, hC0, _, _, _, hFit⟩ := h
      exact qSeg3N_safe _ (by omega)
        (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hFit))
  obtain ⟨gD, hDB⟩ := hD eQ bs v hIn
  have h123 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h12 hDB
    (fun c _ _ _ h => by
      obtain ⟨⟨⟨-, hm, _, hhp, hC, hT, hQ⟩, ⟨hTl, hW, _⟩, hQ0, _, hb0, _, _, hFit⟩, -, -⟩ := h
      obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
      refine ⟨?_, ?_, ?_, ?_, hb0, ?_, ?_⟩
      · rw [hQ3, hQ, hQ0]
      · rw [hT3, hT, hQ, hQ0, hTl]; omega
      · rw [hM3, hC3, hm, hC, ← hsplit]; exact hW
      · rw [hC3, hHp3, hC, hT, hTl, ← hsplit]; omega
      · rw [hHp3, hC, hT]; omega
      · rw [hHp3, hC, hT, hTl]; exact hFit)
  have h4 := straight_spec (spec := wireSpec I) w M p (storeSlot regX regD dst) _ hS4
  have h1234 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h123 h4
    (fun c _ _ _ h => by
      obtain ⟨⟨⟨⟨-, _, hfp, _, _, _, _⟩, _, _, _, _, _, _, hFit⟩, -, -⟩,
        -, _, _, _, _, _, hK⟩ := h
      obtain ⟨-, -, -, -, hFp3, -⟩ := qSeg3N_exec (gG c)
      refine qSeg4_safe dst _ ?_
      rw [hK _ hKfp, hFp3, hfp]
      exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hFit)
  refine ⟨_, block_mono h1234 (fun _ _ h => h) ?_ (by simp [qSeg3N, storeSlot])⟩
  rintro c c' - ⟨⟨hTl, _, _⟩, _, _, _, _, _, _⟩ -
    ⟨⟨⟨⟨⟨-, hm, hfp, _, hC, hT, _⟩, -⟩, -, -⟩, -, hR, hle, hle', hbelow, -, hK⟩, rfl, -⟩
  obtain ⟨hHp3, hC3, hT3, -, hFp3, hM3⟩ := qSeg3N_exec (gG c)
  obtain ⟨hFp4, hHp4, hM4⟩ := qSeg4_exec dst (gD (execs qSeg3N (gG c)))
  have hfp3 : (gD (execs qSeg3N (gG c))).data.regs regFp = c.data.regs regFp := by
    rw [hK _ hKfp, hFp3, hfp]
  refine ⟨rfl, by rw [hFp4, hfp3], ?_, ?_, ?_, ?_⟩
  · rw [hHp4]; rw [hHp3, hC, hT] at hle; omega
  · rw [hHp4]; rw [hHp3, hC, hT, hTl] at hle'; omega
  · rw [hHp4, hM4, hfp3, Function.update_self]
    exact Repr_update w enc (Or.inl (by omega)) _ _ _ hR
  · intro i hi hne
    rw [hM4, hfp3, Function.update_of_ne hne, hbelow i (by rw [hHp3, hC, hT]; omega), hM3, hm]

/-- Clamped `query` tail (`BlockExitsHaltTouchedWhere`) for any `rawT` and `v : rawT.denote`
under `A₀ g x a` and `P ⟨g, x⟩ a` (shared by `codeQueryN` with `sLayPtDesCodeCap` and
`codeQueryNPost` with `crPostExpr`). -/
private theorem queryTailN_clamp_exitsHT {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A₀ : AnsPred I} {p : RAMProgram numRegs} {oG lG lD hb dst : ℕ} {tG tD : ℕ → ℕ}
    {rawT : Ty S} (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote)
    (a : (I.cod g).denote) (v : rawT.denote)
    (hP : P ⟨g, x⟩ a) (hA₀ : A₀ g x a)
    (hG : AGuardTagHT P w M A₀ g p oG lG regQ regC regT tG)
    (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → rawT.denote → Prop}
    (hD : DesFOKNT (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep
      rawT tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst))
    (bs : List Bool) (hIn : In bs v)
    (hsplit : Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a =
      Computational.Proofs.WordRAM.Compile.QueryG.qEnc I g x ++ bs) :
    BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p oG (lG + 4 + lD + 3)
      (TailPre w (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a)
        (Computational.Proofs.WordRAM.Compile.QueryG.qEnc I g x) hb dst (tD bs.length))
      (fun qc => qc.data.regs regC +
        (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a).length + tD bs.length) := by
  set qE := Computational.Proofs.WordRAM.Compile.QueryG.qEnc I g x
  set aE := Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a
  have hlen : aE.length = qE.length + bs.length := by rw [hsplit, List.length_append]
  have hPk : (packBits w aE).length ≤ aE.length := packBits_length_le hw _
  obtain ⟨gG, hGB⟩ := hG.1 x a (spec := wireSpec I)
  have hGS := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c)))
      (fun _ _ => by simp [hA₀]))
    (Pre' := TailPre w aE qE hb dst (tD bs.length))
    (Post' := fun c c' => (c' = gG c ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
      c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
      c'.data.regs regQ = c.data.regs regQ) ∧
      TailPre w aE qE hb dst (tD bs.length) c)
    (fun c _ hc => ⟨hc.1, hc.2.1⟩) (fun _ _ _ hc _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
  have hGT : BlockHaltTouchedWhere (spec := wireSpec I) P w M p oG lG
      (TailPre w aE qE hb dst (tD bs.length)) (fun _ => 0) :=
    (((hG.2 x a hP).1 hA₀).mono (fun _ _ hc => ⟨hc.1, hc.2.1⟩)
      (fun _ _ _ => le_rfl)).toBlockHaltTouchedWhere
  have hS3_spec := straight_spec (spec := wireSpec I) w M p qSeg3N (oG + lG) hS3
  have hS3_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) qSeg3N (Pre := fun _ => True) (B := fun _ => 0) hS3 rfl
    (fun _ _ _ => by simp [qSeg3N, InstrsTouchedBelow, InstrTouchedBelow])
  have h12_spec := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq hGS hS3_spec
    (fun _ _ _ _ h => by
      obtain ⟨⟨-, _, _, hhp, hC, hT, _⟩, ⟨hTl, _, _⟩, _, hC0, _, _, _, hFit⟩ := h
      exact qSeg3N_safe _ (by omega) (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hFit))
  have h12_tch := blockExitsHaltTouchedWhere_seq hGS hGT hS3_tch
    (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ _ _ => ⟨trivial, le_rfl⟩)
  obtain ⟨gD, hDB⟩ := hD.1 qE bs v hIn
  have hDT := blockExitsHaltTouchedWhere_of_det (P := P) hDB (hD.2 qE bs v hIn)
    (fun _ _ hc => hc)
  have h123_spec := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h12_spec hDB
    (fun c _ _ _ h => by
      obtain ⟨⟨⟨-, hm, _, hhp, hC, hT, hQ⟩, ⟨hTl, hW, _⟩, hQ0, _, hb0, _, _, hFit⟩, -, -⟩ := h
      obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
      refine ⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT, hQ, hQ0, hTl]; omega,
        by rw [hM3, hC3, hm, hC, ← hsplit]; exact hW,
        by rw [hC3, hHp3, hC, hT, hTl, ← hsplit]; omega, hb0,
        by rw [hHp3, hC, hT]; omega, by rw [hHp3, hC, hT, hTl]; exact hFit⟩)
  have h123_tch := blockExitsHaltTouchedWhere_seq h12_spec h12_tch.toBlockHaltTouchedWhere hDT
    (fun _ _ h => h) (fun _ _ _ => Nat.zero_le _)
    (fun c c₂ _ _ _ _ h => by
      obtain ⟨⟨⟨-, hm, _, hhp, hC, hT, hQ⟩, ⟨hTl, hW, _⟩, hQ0, _, hb0, _, _, hFit⟩, rfl, -⟩ := h
      obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
      exact ⟨⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT, hQ, hQ0, hTl]; omega,
        by rw [hM3, hC3, hm, hC, ← hsplit]; exact hW,
        by rw [hC3, hHp3, hC, hT, hTl, ← hsplit]; omega, hb0,
        by rw [hHp3, hC, hT]; omega, by rw [hHp3, hC, hT, hTl]; exact hFit⟩,
        by rw [hHp3, hC, hT, hTl]⟩)
  have hS4_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) (storeSlot regX regD dst)
    (Pre := fun c₃ => c₃.data.regs regFp + dst < c₃.data.regs regHp)
    (B := fun c₃ => c₃.data.regs regHp) hS4 rfl
    (fun _ _ hlt => by
      simp [storeSlot, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, RAMBinOp.eval,
        Function.update, regD, regFp, regHp] at hlt ⊢; omega)
  have h1234 := blockExitsHaltTouchedWhere_seq h123_spec h123_tch.toBlockHaltTouchedWhere hS4_tch
    (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c c₃ _ _ _ _ h => by
      obtain ⟨⟨⟨⟨-, _, hfp, _, hC, hT, _⟩, ⟨hTl, _, _⟩, _, _, _, hbhp, hfd, _⟩, _, -⟩,
        rfl, _, hle, hle', _, _, hK⟩ := h
      obtain ⟨hHp3, -, -, -, hFp3, -⟩ := qSeg3N_exec (gG c)
      have hfp3 : (gD (execs qSeg3N (gG c))).data.regs regFp = c.data.regs regFp := by
        rw [hK _ hKfp, hFp3, hfp]
      exact ⟨by rw [hfp3]; rw [hHp3, hC, hT] at hle; omega,
        by rw [hHp3, hC, hT, hTl] at hle'; exact hle'⟩)
  simpa [qSeg3N, storeSlot, Nat.add_assoc] using h1234

open Classical in
/-- Clamped-answer `codeQueryN` touched bound: guards `A₀` (`sessWireAnsA`) while deserializing
`clamp y` under `A₀ g x y` (`compFitsW` remains against `A`). -/
private theorem codeQueryN_clamp_haltTouched_cap {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w cap : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A A₀ : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (clamp : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    {p : RAMProgram numRegs} {offs : Slots} {dst room o hb : ℕ} (hroom : 1 ≤ room)
    (hblk : BlockAt p o (codeQueryN serC guardC desC lS lG offs dst o))
    {Δ : List (Ty S)} (x : (I.dom g).denote) (ρ' : Env Δ) (Y : ℕ)
    (hSer : SerFOKT (spec := wireSpec I) w M enc p (o + 4) lS hb regX regC regQ KeepS
      (I.dom g) tS OutS)
    (hOutX : ∀ n ws, OutS n ws x →
      ws.length = (packBits w (Computational.Proofs.WordRAM.Compile.QueryG.qEnc I g x)).length ∧
      n = (Computational.Proofs.WordRAM.Compile.QueryG.qEnc I g x).length ∧
      ∃ rest, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : AGuardTagHT P w M A₀ g p (o + (4 + lS) + 1) lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOKNT (spec := wireSpec I) w M enc p (o + (4 + lS) + 1 + (lG + 4)) lD hb
      regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ y, A₀ g x y → ∃ bs, In bs (clamp x y) ∧ bs.length ≤ cap ∧
      Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x y =
        Computational.Proofs.WordRAM.Compile.QueryG.qEnc I g x ++ bs)
    (hL : ∀ y, A₀ g x y →
      (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x y).length ≤ L x)
    (hmD : Monotone tD)
    (hY : 2 * tS x + L x + tG (L x) + tD cap + 12 ≤ Y) :
    BlockHaltTouchedWhere (spec := wireSpec I) P w M p o (lS + lG + lD + 12)
      (fun c => FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
        compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ'))
      (fun c => c.data.regs regHp + Y) := by
  let qE := Computational.Proofs.WordRAM.Compile.QueryG.qEnc I g x
  let aE := Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x
  have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
  simp only [codeQueryN] at hblk
  rw [hoG] at hblk
  have hB1 : BlockAt p o (qSeg1 (offs.headD 0)) := hblk.left.left.left.left.left.left
  have hBQ : BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
    hblk.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hB3 : BlockAt p (o + (4 + lS) + 1 + lG) qSeg3N := blockAt_cast _
    hblk.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega)
  have hB4 : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) :=
    blockAt_cast _ hblk.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
  have hIQ : p[o + (4 + lS)]? = some (.query regHp regQ regC regT) := by
    simpa using hBQ 0 (by simp)
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A₀ g x a →
      In bs (clamp x a) ∧ bs.length ≤ cap ∧ aE a = qE ++ bs := fun a =>
    if ha : A₀ g x a then let ⟨bs, h⟩ := hsplitN a ha; ⟨bs, fun _ => h⟩
    else ⟨[], fun h => absurd h ha⟩
  choose bsf hbsf using key
  have hH1 := straight_spec (spec := wireSpec I) w M p (qSeg1 (offs.headD 0)) o hB1
  rw [qSeg1_length] at hH1
  obtain ⟨gS, hSB⟩ := hSer.1 x
  have hH_spec := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq (block_mono hH1
      (Pre' := FramePre w enc (.cons x ρ') offs hb dst room Y)
      (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
        FramePre w enc (.cons x ρ') offs hb dst room Y c)
      (fun c _ hc => by
        obtain ⟨-, _⟩ := framePre_head hc
        obtain ⟨-, -, -, _, _, hfit, -⟩ := hc
        exact qSeg1_safe _ c (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfit))
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl) hSB
    (fun c _ hc _ _ => by
      obtain ⟨hR, -⟩ := framePre_head hc
      obtain ⟨-, -, -, -, -, hfit, -⟩ := hc
      obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
      exact ⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp],
        by rw [hC]; exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfit⟩)
  have hB1_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) (qSeg1 (offs.headD 0))
    (Pre := FramePre w enc (.cons x ρ') offs hb dst room Y)
    (B := fun c => c.data.regs regHp + Y) hB1 rfl
    (fun c _ hc => by
      obtain ⟨-, hk⟩ := framePre_head hc
      obtain ⟨-, -, _, hwin, hbhp, _, -⟩ := hc
      dsimp only [List.headD] at hk ⊢
      simp [qSeg1, loadSlot, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
        RAMBinOp.eval, Function.update, regD, regFp, regHp] at hk hwin hbhp ⊢; omega)
  have hBS_tch := blockExitsHaltTouchedWhere_of_det (P := P) hSB (hSer.2 x) (fun _ _ h => h)
  have hH_tch := blockExitsHaltTouchedWhere_seq
    (block_mono hH1
      (Pre' := FramePre w enc (.cons x ρ') offs hb dst room Y)
      (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
        FramePre w enc (.cons x ρ') offs hb dst room Y c)
      (fun c _ hc => by
        obtain ⟨-, _⟩ := framePre_head hc
        obtain ⟨-, -, -, _, _, hfit, -⟩ := hc
        exact qSeg1_safe _ c (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfit))
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl)
    hB1_tch.toBlockHaltTouchedWhere hBS_tch
    (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c c₁ _ hc _ _ ⟨e1, _⟩ => by
      subst c₁
      obtain ⟨hR, -⟩ := framePre_head hc
      obtain ⟨-, -, -, -, -, hfit, -⟩ := hc
      obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
      exact ⟨⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp],
        by rw [hC]; exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfit⟩,
        by rw [hC]; omega⟩)
  let PreQ : RAMCfg numRegs → Prop := fun c =>
    (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧
      c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
    c.data.regs regQ = qE.length ∧
    c.data.regs regC = c.data.regs regHp + (packBits w qE).length ∧
    (packBits w qE).length ≤ tS x ∧
    0 < hb ∧ hb ≤ c.data.regs regHp ∧
    c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y)
  have hTail : ∀ a, P ⟨g, x⟩ a → A₀ g x a →
      BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + (4 + lS) + 1)
        (lG + 4 + lD + 3)
        (TailPre w (aE a) qE hb dst (tD (bsf a).length))
        (fun qc => qc.data.regs regC + (aE a).length + tD (bsf a).length) :=
    fun a hPa ha0 => queryTailN_clamp_exitsHT hw g x a (clamp x a) hPa ha0 hG hB3 hKD hD hB4
      (bsf a) (hbsf a ha0).1 (hbsf a ha0).2.2
  have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
  have hQH := queryAfterHead_exitsHT (A := A₀) (PreQ := PreQ)
    (B := fun c => c.data.regs regHp + Y) x
    (by omega) hIQ
    (fun c ⟨_, hQ, _, hle, _, _, _, hF⟩ => by
      rw [hQ, ← packBits_length hw]
      exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hF)
    (fun c ⟨⟨_, ws, hO, hm⟩, hQ, _⟩ => by
      obtain ⟨hwsl, _, rest, hdec⟩ := hOutX _ _ hO
      have hwf : wordsFor w (c.data.regs regQ) = ws.length := by
        rw [hQ, ← packBits_length hw, hwsl]
      refine ⟨rest, ?_⟩
      unfold queryIn; rw [hm, unpackWords_writeWords_take _ _ _ hwf]; exact hdec)
    (fun _ hc => hc.2.1)
    hG hTail
    (fun c a _ ⟨_, hQ, hC, hle, _⟩ _ ha0 => by
      have h1 := hL a ha0
      have h2 := packBits_length_le hw (aE a)
      dsimp only [aE, qE] at h1 h2 hQ hC ⊢
      rw [hQ, ← packBits_length hw, hC]
      exact ⟨by omega, by omega⟩)
    (fun c a _ ⟨_, hQ, hC, hle, h0, hbhp, hfd, hF⟩ _ ha0 => by
      have h1 := hL a ha0
      have h2 := packBits_length_le hw (aE a)
      have h3 := hmD (hbsf a ha0).2.1
      dsimp only [aE, qE] at h1 h2 hQ hC hle ⊢
      refine ⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
      · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
      · rw [hne c a regC (by decide)]
        exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono
          (show c.data.regs regC + (packBits w (aE a)).length ≤ _ by dsimp only [aE, qE]; omega) hF
      · rw [hne c a regQ (by decide)]; exact hQ
      · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
      · rw [hne c a regHp (by decide)]; exact hbhp
      · rw [hne c a regFp (by decide)]; exact hfd
      · rw [hne c a regC (by decide)]
        exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono
          (show c.data.regs regC + (aE a).length + tD (bsf a).length ≤ _ by
            dsimp only [aE, qE]; omega) hF
      · rw [hne c a regC (by decide)]; omega)
  let PreAll : RAMCfg numRegs → Prop := fun c =>
    FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
      compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ')
  have hAll := blockExitsHaltTouchedWhere_seq
    (PreA := PreAll)
    hH_spec
    (hH_tch.toBlockHaltTouchedWhere.mono (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl))
    hQH
    (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl)
    (fun c c₂ _ ⟨hFP, _⟩ _ _ ⟨⟨_, _⟩, e2, ws, hO, hwsl, hm, hcur, hhp, _, hKp⟩ => by
      subst c₂
      obtain ⟨-, hk⟩ := framePre_head hFP
      obtain ⟨-, -, h0, hwin, hbhp, hfit, -⟩ := hFP
      obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
      obtain ⟨hwslen, hn, -⟩ := hOutX _ _ hO
      have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
        rw [hKp _ hKS2, hFp1]
      have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by
        rw [hhp, hHp1]
      exact ⟨⟨⟨c.data.mem, ws, hO, by rw [hm, hC1, hM1, hhp']⟩, hn,
        by rw [hcur, hC1, hhp', hwslen], by rw [← hwslen]; exact hwsl, h0,
        by rw [hhp']; exact hbhp, by rw [hfp]; omega, by rw [hhp']; exact hfit⟩,
        by rw [hhp']⟩)
  rw [show lS + lG + lD + 12 = (4 + lS) + (1 + (lG + 4 + lD + 3)) by omega]
  exact hAll.toBlockHaltTouchedWhere

/-- **Halt-aware `PrimOKCHT` upgrade of `Fig8TightCodecs.sessTag_primOKC_at_cap`.** -/
theorem sessTag_primOKC_at_cap_HT {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hcap : Fits w cap)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (M : RAMMacros)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (P : ∀ q : (wireSpec (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hAg : ∀ x y, A g x y ↔ sessWireAnsA hI cap g x y)
    (hPA : ∀ x y, P ⟨g, x⟩ y → sessWireAnsA hI cap g x y)
    (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true)
    (hno : Computational.Proofs.WordRAM.Native.SessQuerySer.layNoNatTag
      (sLayPt ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g)
        (adm_noTbl _ ha)) = true)
    (S0 : NSerI w (aEnc ℓ Pt) regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hS0 : NSerIT S0)
    (hbits : ∀ x, S0.bits x =
      BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x))
    (hlay : ∀ x y,
      primAddAnsBits
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd g x y) =
        layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt
            ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) y) :
    let J_base := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let J_re := reSampI J_base (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    PrimOKCHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
      w M (aEnc ℓ Pt) A
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCode w hw0 (J_base.cod g) (adm_noTbl _ ha)) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 (J_base.cod g) (adm_noTbl _ ha) + 12) 1
      (d := J_re.dom g) (u := J_re.cod g)
      (fun _ => Comp.query (I := J_re) g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (B.toQ g x)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w cap + 12) := by
  intro J_base B J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  let hnt := adm_noTbl (J_base.cod g) ha
  have hdec : ∀ x : (J_re.dom g).denote,
      BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
        (BitCodec.encode (⟨(g : J_re.Tag), x⟩ : Σ g' : J_re.Tag, (J_re.dom g').denote)) =
      some (⟨(g : J_re.Tag), x⟩, []) :=
    fun x => by simpa using lawful_wireBij_domCodec BR hLawful ⟨(g : J_re.Tag), x⟩ []
  refine PrimOKCHT.of_primOKC
    (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 hcap hPt hLawful hSplitW hI M g hAg ha
      ((Computational.Proofs.WordRAM.Native.SessLayPt.layNoNatTag_sLayPt (J_base.cod g) hnt).symm.trans hno)
      S0 hbits hlay)
    (fun Δ => ⟨fun ρ =>
      let Lx := (BitCodec.encode (B.toQ g (envHead ρ))).length + cap
      2 * (5 + S0.time (envHead ρ) + 5) + Lx + 4 +
        ndesTD (sLayPt ℓ Pt (J_base.cod g) hnt) w cap + 12,
      fun _ _ => le_rfl, ?_⟩)
  intro p offs dst room o hroom hblk ρ hb
  cases ρ with
  | cons x ρ' =>
    dsimp only
    have hBS : BlockAt p (o + 4) (nwSerCode S0 regX (o + 4)) := blockAt_cast _
      hblk.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
    have hBG : BlockAt p (o + (4 + (5 + S0.len + 5)) + 1)
        (pqLenGuardBlk cap (o + (4 + (5 + S0.len + 5)) + 1)) := by
      have hoG : o + 4 + (5 + S0.len + 5) + 1 = o + (4 + (5 + S0.len + 5)) + 1 := by omega
      have hb' := hblk; simp only [codeQueryN] at hb'; rw [hoG] at hb'
      exact blockAt_cast _ hb'.left.left.left.right
        (by simp [qSeg1, loadSlot, nwSerCode_length]; omega)
    have hBD : BlockAt p (o + (4 + (5 + S0.len + 5)) + 1 + (5 + 4))
        (sLayPtDesCode w hw0 (J_base.cod g) hnt
          (o + (4 + (5 + S0.len + 5)) + 1 + 5 + 4)) := by
      have hoG : o + 4 + (5 + S0.len + 5) + 1 = o + (4 + (5 + S0.len + 5)) + 1 := by omega
      have hb' := hblk; simp only [codeQueryN] at hb'; rw [hoG] at hb'
      exact blockAt_cast _ hb'.left.right
        (by simp [qSeg1, qSeg3N, loadSlot, nwSerCode_length, pqLenGuardBlk_length]; omega)
    rw [show o + (4 + (5 + S0.len + 5)) + 1 + 5 + 4 =
      o + (4 + (5 + S0.len + 5)) + 1 + (5 + 4) by omega] at hBD
    have hGuard₀ : AGuardTagHT P w M (sessWireAnsA hI cap) (g : J_re.Tag) p
        (o + (4 + (5 + S0.len + 5)) + 1) 5 regQ regC regT (fun _ => 4) :=
      lenGuardTagOK_HT (I := J_re) P
        (fun g' x' y' => (primAddAnsBits (B.toQ g' x') (B.ansFwd g' x' y')).length)
        (fun _ _ _ => Iff.rfl)
        (fun g' x' y' => by
          have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) hSplitW hI g' x' y'
          change (BR.pairCodec.encode ⟨⟨g', x'⟩, y'⟩).length =
            (BR.domCodec.encode ⟨g', x'⟩).length + _
          rw [show BR.pairCodec.encode ⟨⟨g', x'⟩, y'⟩ = B.pairCodec.encode ⟨⟨g', x'⟩, y'⟩ from rfl,
            show BR.domCodec.encode ⟨g', x'⟩ = B.domCodec.encode ⟨g', x'⟩ from rfl,
            hsp, List.length_append])
        hcap hBG (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hPA
    exact codeQueryN_clamp_haltTouched_cap (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := J_re) (A := A) (A₀ := sessWireAnsA hI cap) (cap := cap) (KeepD := (· = regFp))
      (L := fun z => (BitCodec.encode (B.toQ g z)).length + cap) (tG := fun _ => 4)
      P hw0 (g : J_re.Tag) (fun _ y => y)
      (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
      (sLayPtDesCode_length w hw0 (J_base.cod g) hnt)
      serKeepN_regFp_regQ rfl hroom hblk x ρ' _
      (nwSer_serFOKT hw0 regQ_ge13 S0 hS0 M p (o + 4) hb regX hBS)
      (fun n ws ⟨hws, hn⟩ => by
        change ws = packBits w (S0.bits x) at hws
        change n = (S0.bits x).length at hn
        rw [hbits x] at hws hn
        obtain ⟨_, -, he⟩ := packBits_spec hw0
          (Computational.Proofs.WordRAM.Compile.QueryG.qEnc J_re (g : J_re.Tag) x)
        refine ⟨congrArg List.length hws, hn, [], ?_⟩
        rw [hws, hn]
        change BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
            (((packBits w (Computational.Proofs.WordRAM.Compile.QueryG.qEnc J_re (g : J_re.Tag) x)).flatMap
              (wordBits w)).take
              (Computational.Proofs.WordRAM.Compile.QueryG.qEnc J_re (g : J_re.Tag) x).length) = _
        rw [he]
        simpa using hdec x)
      hGuard₀
      (sLayPt_desFOKNT_of_fits hw0 hPt (J_base.cod g) ha hno M p _ hb hBD)
      (fun y hy0 =>
        ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
         ⟨(hlay x y).trans (sLayPt_layEnc_eq_sLay (J_base.cod g) hnt y).symm,
          fits_mono hcap hy0⟩,
         hy0,
         sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
           (decT := decT) (lam := lam) hSplitW hI g x y⟩)
      (fun y hy0 => by
        have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hSplitW hI g x y
        change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤
          (BitCodec.encode (B.toQ g x)).length + cap
        rw [hsp, List.length_append]
        exact Nat.add_le_add_left hy0 _)
      (ndesTD_mono (sLayPt ℓ Pt (J_base.cod g) hnt) w)
      le_rfl

/-- **Halt-aware `PrimOKCHT` on `sLayPtDesCodeCap` (`ndesTD65` on list-free tags, `ndesTD` otherwise).** -/
theorem sessTag_primOKC_capNat65_HT {ℓ w cap capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hcap : Fits w cap)
    (hcapNat : Fits w capNat) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (M : RAMMacros)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (P : ∀ q : (wireSpec (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true)
    (hAg : ∀ x y, A g x y ↔
      sessWireAnsA hI cap g x y ∧
        ValFitsW w (aEnc ℓ Pt) ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) y ∧
        NatLeavesLt (capNat + 1) ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) y)
    (hPA : ∀ x y, P ⟨g, x⟩ y → sessWireAnsA hI cap g x y)
    (S0 : NSerI w (aEnc ℓ Pt) regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hS0 : NSerIT S0)
    (hbits : ∀ x, S0.bits x =
      BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x))
    (hlay : ∀ x y,
      primAddAnsBits
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd g x y) =
        layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt
            ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) y) :
    let J_base := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let J_re := reSampI J_base (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    let tDes := if tyNoList (J_base.cod g) = true then
        ndesTD65 (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w cap
      else
        ndesTD (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w cap
    PrimOKCHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
      w M (aEnc ℓ Pt) A
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCodeCap w hw0 capNat (J_base.cod g) (adm_noTbl _ ha)) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat (J_base.cod g) (adm_noTbl _ ha) + 12) 1
      (d := J_re.dom g) (u := J_re.cod g)
      (fun _ => Comp.query (I := J_re) g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (B.toQ g x)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 + tDes + 12) := by
  intro J_base B J_re BR tDes
  let _ := BR.domCodec
  let _ := BR.pairCodec
  let hnt := adm_noTbl (J_base.cod g) ha
  have hlayPt : ∀ x y,
      primAddAnsBits (B.toQ g x) (B.ansFwd g x y) =
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y :=
    fun x y => (hlay x y).trans (sLayPt_layEnc_eq_sLay (J_base.cod g) hnt y).symm
  have hdec : ∀ x : (J_re.dom g).denote,
      BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
        (BitCodec.encode (⟨(g : J_re.Tag), x⟩ : Σ g' : J_re.Tag, (J_re.dom g').denote)) =
      some (⟨(g : J_re.Tag), x⟩, []) :=
    fun x => by simpa using lawful_wireBij_domCodec BR hLawful ⟨(g : J_re.Tag), x⟩ []
  have hPrim : PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) A
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCodeCap w hw0 capNat (J_base.cod g) hnt) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat (J_base.cod g) hnt + 12) 1
      (d := J_re.dom g) (u := J_re.cod g)
      (fun _ => Comp.query (I := J_re) g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (B.toQ g x)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 + tDes + 12) := by
    by_cases hnl : tyNoList (J_base.cod g) = true
    · dsimp only [tDes]; simp only [hnl, ↓reduceIte]
      exact queryPrimOKN_clamp_cap
        (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        (A := A) (A₀ := sessWireAnsA hI cap) (capAns := fun _ => cap)
        (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
        (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
        (In := fun bs v => ∃ y,
          bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y ∧
          Fits w bs.length ∧ v = clampNat capNat (J_base.cod g) hnt y)
        hw0 (g : J_re.Tag) (fun _ y => clampNat capNat (J_base.cod g) hnt y)
        (fun x y hy =>
          let ⟨hy0, _, hnl'⟩ := (hAg x y).mp hy
          ⟨hy0, clampNat_eq_self (J_base.cod g) hnt y hnl'⟩)
        (fun x y hy0 => by
          refine (hAg x (clampNat capNat (J_base.cod g) hnt y)).mpr ⟨?_, ?_, ?_⟩
          · dsimp only [sessWireAnsA] at hy0 ⊢
            rw [hlayPt x (clampNat capNat (J_base.cod g) hnt y)]
            rw [hlayPt x y] at hy0
            exact le_trans (layEnc_clampNat_length_le (J_base.cod g) hnt y) hy0
          · have hfit : Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y).length := by
              dsimp only [sessWireAnsA] at hy0; rw [hlayPt x y] at hy0; exact fits_mono hcap hy0
            exact valFitsW_clampNat hcapNat (J_base.cod g) hnt y hfit
          · exact natLeavesLt_clampNat capNat (J_base.cod g) hnt y)
        (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
        (sLayPtDesCodeCap_length w hw0 capNat (J_base.cod g) hnt)
        serKeepN_regFp_regQ rfl
        (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 M p o hb regX hblk)
        (fun n ws x ⟨hws, hn⟩ => by
          change ws = packBits w (BitCodec.encode (B.toQ g x)) ∧
            n = (BitCodec.encode (B.toQ g x)).length
          rw [← hbits x]; exact ⟨hws, hn⟩)
        hdec
        (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcap hSplitW hI M p o hblk)
        (fun p o hb hblk =>
          (sLayPt_desFOKNT_clamp65 (spec := wireSpec J_re) hw0 hcapNat hPt (J_base.cod g) ha hnl
            M p o hb hblk).1)
        (fun x y hy0 =>
          ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
            ⟨y, hlayPt x y, fits_mono hcap hy0, rfl⟩, hy0, sessWire_pair_split hSplitW hI g x y⟩)
        (fun x y hy0 => by
          have hsp := sessWire_pair_split hSplitW hI g x y
          change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤
            (BitCodec.encode (B.toQ g x)).length + cap
          rw [hsp, List.length_append]; exact Nat.add_le_add_left hy0 _)
        (fun _ _ _ => le_rfl)
        (ndesTD65_mono (sLayPt ℓ Pt (J_base.cod g) hnt) w)
    · dsimp only [tDes]; simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      exact queryPrimOKN_clamp_cap
        (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        (A := A) (A₀ := sessWireAnsA hI cap) (capAns := fun _ => cap)
        (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
        (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
        (In := fun bs v => ∃ y,
          bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y ∧
          Fits w bs.length ∧ v = clampNat capNat (J_base.cod g) hnt y)
        hw0 (g : J_re.Tag) (fun _ y => clampNat capNat (J_base.cod g) hnt y)
        (fun x y hy =>
          let ⟨hy0, _, hnl'⟩ := (hAg x y).mp hy
          ⟨hy0, clampNat_eq_self (J_base.cod g) hnt y hnl'⟩)
        (fun x y hy0 => by
          refine (hAg x (clampNat capNat (J_base.cod g) hnt y)).mpr ⟨?_, ?_, ?_⟩
          · dsimp only [sessWireAnsA] at hy0 ⊢
            rw [hlayPt x (clampNat capNat (J_base.cod g) hnt y)]
            rw [hlayPt x y] at hy0
            exact le_trans (layEnc_clampNat_length_le (J_base.cod g) hnt y) hy0
          · have hfit : Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y).length := by
              dsimp only [sessWireAnsA] at hy0; rw [hlayPt x y] at hy0; exact fits_mono hcap hy0
            exact valFitsW_clampNat hcapNat (J_base.cod g) hnt y hfit
          · exact natLeavesLt_clampNat capNat (J_base.cod g) hnt y)
        (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
        (sLayPtDesCodeCap_length w hw0 capNat (J_base.cod g) hnt)
        serKeepN_regFp_regQ rfl
        (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 M p o hb regX hblk)
        (fun n ws x ⟨hws, hn⟩ => by
          change ws = packBits w (BitCodec.encode (B.toQ g x)) ∧
            n = (BitCodec.encode (B.toQ g x)).length
          rw [← hbits x]; exact ⟨hws, hn⟩)
        hdec
        (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcap hSplitW hI M p o hblk)
        (fun p o hb hblk =>
          (sLayPt_desFOKNT_clamp (spec := wireSpec J_re) hw0 hcapNat hPt (J_base.cod g) ha
            M p o hb hblk).1)
        (fun x y hy0 =>
          ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
            ⟨y, hlayPt x y, fits_mono hcap hy0, rfl⟩, hy0, sessWire_pair_split hSplitW hI g x y⟩)
        (fun x y hy0 => by
          have hsp := sessWire_pair_split hSplitW hI g x y
          change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤
            (BitCodec.encode (B.toQ g x)).length + cap
          rw [hsp, List.length_append]; exact Nat.add_le_add_left hy0 _)
        (fun _ _ _ => le_rfl)
        (ndesTD_mono (sLayPt ℓ Pt (J_base.cod g) hnt) w)
  refine PrimOKCHT.of_primOKC hPrim
    (fun Δ => ⟨fun ρ =>
      let Lx := (BitCodec.encode (B.toQ g (envHead ρ))).length + cap
      2 * (5 + S0.time (envHead ρ) + 5) + Lx + 4 + tDes + 12,
      fun _ _ => le_rfl, ?_⟩)
  intro p offs dst room o hroom hblk ρ hb
  cases ρ with
  | cons x ρ' =>
    dsimp only
    have hBS : BlockAt p (o + 4) (nwSerCode S0 regX (o + 4)) := blockAt_cast _
      hblk.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
    have hBG : BlockAt p (o + (4 + (5 + S0.len + 5)) + 1)
        (pqLenGuardBlk cap (o + (4 + (5 + S0.len + 5)) + 1)) := by
      have hoG : o + 4 + (5 + S0.len + 5) + 1 = o + (4 + (5 + S0.len + 5)) + 1 := by omega
      have hb' := hblk; simp only [codeQueryN] at hb'; rw [hoG] at hb'
      exact blockAt_cast _ hb'.left.left.left.right
        (by simp [qSeg1, loadSlot, nwSerCode_length]; omega)
    have hBD : BlockAt p (o + (4 + (5 + S0.len + 5)) + 1 + (5 + 4))
        (sLayPtDesCodeCap w hw0 capNat (J_base.cod g) hnt
          (o + (4 + (5 + S0.len + 5)) + 1 + 5 + 4)) := by
      have hoG : o + 4 + (5 + S0.len + 5) + 1 = o + (4 + (5 + S0.len + 5)) + 1 := by omega
      have hb' := hblk; simp only [codeQueryN] at hb'; rw [hoG] at hb'
      exact blockAt_cast _ hb'.left.right
        (by simp [qSeg1, qSeg3N, loadSlot, nwSerCode_length, pqLenGuardBlk_length]; omega)
    rw [show o + (4 + (5 + S0.len + 5)) + 1 + 5 + 4 =
      o + (4 + (5 + S0.len + 5)) + 1 + (5 + 4) by omega] at hBD
    have hGuard₀ : AGuardTagHT P w M (sessWireAnsA hI cap) (g : J_re.Tag) p
        (o + (4 + (5 + S0.len + 5)) + 1) 5 regQ regC regT (fun _ => 4) :=
      lenGuardTagOK_HT (I := J_re) P
        (fun g' x' y' => (primAddAnsBits (B.toQ g' x') (B.ansFwd g' x' y')).length)
        (fun _ _ _ => Iff.rfl)
        (fun g' x' y' => by
          have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) hSplitW hI g' x' y'
          change (BR.pairCodec.encode ⟨⟨g', x'⟩, y'⟩).length =
            (BR.domCodec.encode ⟨g', x'⟩).length + _
          rw [show BR.pairCodec.encode ⟨⟨g', x'⟩, y'⟩ = B.pairCodec.encode ⟨⟨g', x'⟩, y'⟩ from rfl,
            show BR.domCodec.encode ⟨g', x'⟩ = B.domCodec.encode ⟨g', x'⟩ from rfl,
            hsp, List.length_append])
        hcap hBG (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hPA
    by_cases hnl : tyNoList (J_base.cod g) = true
    · dsimp only [tDes]
      simp only [hnl, ↓reduceIte]
      exact codeQueryN_clamp_haltTouched_cap (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (I := J_re) (A := A) (A₀ := sessWireAnsA hI cap) (cap := cap) (KeepD := (· = regFp))
        (L := fun z => (BitCodec.encode (B.toQ g z)).length + cap) (tG := fun _ => 4)
        P hw0 (g : J_re.Tag) (fun _ y => clampNat capNat (J_base.cod g) hnt y)
        (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
        (sLayPtDesCodeCap_length w hw0 capNat (J_base.cod g) hnt)
        serKeepN_regFp_regQ rfl hroom hblk x ρ' _
        (nwSer_serFOKT hw0 regQ_ge13 S0 hS0 M p (o + 4) hb regX hBS)
        (fun n ws ⟨hws, hn⟩ => by
          change ws = packBits w (S0.bits x) at hws
          change n = (S0.bits x).length at hn
          rw [hbits x] at hws hn
          obtain ⟨_, -, he⟩ := packBits_spec hw0
            (Computational.Proofs.WordRAM.Compile.QueryG.qEnc J_re (g : J_re.Tag) x)
          refine ⟨congrArg List.length hws, hn, [], ?_⟩
          rw [hws, hn]
          change BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
              (((packBits w (Computational.Proofs.WordRAM.Compile.QueryG.qEnc J_re (g : J_re.Tag) x)).flatMap
                (wordBits w)).take
                (Computational.Proofs.WordRAM.Compile.QueryG.qEnc J_re (g : J_re.Tag) x).length) = _
          rw [he]
          simpa using hdec x)
        hGuard₀
        (sLayPt_desFOKNT_clamp65 hw0 hcapNat hPt (J_base.cod g) ha hnl M p _ hb hBD)
        (fun y hy0 =>
          ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
           ⟨y, hlayPt x y, fits_mono hcap hy0, rfl⟩,
           hy0,
           sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
             (decT := decT) (lam := lam) hSplitW hI g x y⟩)
        (fun y hy0 => by
          have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hSplitW hI g x y
          change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤
            (BitCodec.encode (B.toQ g x)).length + cap
          rw [hsp, List.length_append]
          exact Nat.add_le_add_left hy0 _)
        (ndesTD65_mono (sLayPt ℓ Pt (J_base.cod g) hnt) w)
        le_rfl
    · dsimp only [tDes]
      simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      exact codeQueryN_clamp_haltTouched_cap (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (I := J_re) (A := A) (A₀ := sessWireAnsA hI cap) (cap := cap) (KeepD := (· = regFp))
        (L := fun z => (BitCodec.encode (B.toQ g z)).length + cap) (tG := fun _ => 4)
        P hw0 (g : J_re.Tag) (fun _ y => clampNat capNat (J_base.cod g) hnt y)
        (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
        (sLayPtDesCodeCap_length w hw0 capNat (J_base.cod g) hnt)
        serKeepN_regFp_regQ rfl hroom hblk x ρ' _
        (nwSer_serFOKT hw0 regQ_ge13 S0 hS0 M p (o + 4) hb regX hBS)
        (fun n ws ⟨hws, hn⟩ => by
          change ws = packBits w (S0.bits x) at hws
          change n = (S0.bits x).length at hn
          rw [hbits x] at hws hn
          obtain ⟨_, -, he⟩ := packBits_spec hw0
            (Computational.Proofs.WordRAM.Compile.QueryG.qEnc J_re (g : J_re.Tag) x)
          refine ⟨congrArg List.length hws, hn, [], ?_⟩
          rw [hws, hn]
          change BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
              (((packBits w (Computational.Proofs.WordRAM.Compile.QueryG.qEnc J_re (g : J_re.Tag) x)).flatMap
                (wordBits w)).take
                (Computational.Proofs.WordRAM.Compile.QueryG.qEnc J_re (g : J_re.Tag) x).length) = _
          rw [he]
          simpa using hdec x)
        hGuard₀
        (sLayPt_desFOKNT_clamp hw0 hcapNat hPt (J_base.cod g) ha M p _ hb hBD)
        (fun y hy0 =>
          ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
           ⟨y, hlayPt x y, fits_mono hcap hy0, rfl⟩,
           hy0,
           sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
             (decT := decT) (lam := lam) hSplitW hI g x y⟩)
        (fun y hy0 => by
          have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hSplitW hI g x y
          change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤
            (BitCodec.encode (B.toQ g x)).length + cap
          rw [hsp, List.length_append]
          exact Nat.add_le_add_left hy0 _)
        (ndesTD_mono (sLayPt ℓ Pt (J_base.cod g) hnt) w)
        le_rfl

private theorem exprOps_empty {S : Sig} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr (emptyOps S) Γ t) : ExprOps (fun _ => False) e := by
  induction e with
  | op o _ => nomatch o
  | _ => simp_all [ExprOps]

open Classical in
private theorem queryPrimOKN_post_mult_HT {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w bM : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A A₀ : AnsPred I} {rawT : Ty S} (hw : 0 < w)
    (hb28 : 28 ≤ bM) (hbW : 23 * w + 30 ≤ 128 * bM) (g : I.Tag)
    (rawClamp : (I.dom g).denote → (I.cod g).denote → rawT.denote)
    (ePost : Expr (emptyOps S) [rawT] (I.cod g))
    (heZero : ∀ v, exprExtra (loopBase (emptyOps S)) ePost (.cons v .nil) = 0)
    (hRawFit : ∀ x a, A₀ g x a → ValFitsW w enc rawT (rawClamp x a))
    (hPostFit : ∀ x a, A₀ g x a → exprFitsW w enc ePost (.cons (rawClamp x a) .nil))
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOKT (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      Computational.Proofs.WordRAM.Compile.SpecG.AGuardOK w M A₀ p o lG regQ regC regT tG ∧
      AGuardTagHT P w M A₀ g p o lG regQ regC regT tG)
    {In : List Bool → rawT.denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKNT (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD rawT tD In)
    (hsplitN : ∀ x a, A₀ g x a → ∃ bs, In bs (rawClamp x a) ∧
      BitCodec.encode
          (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x a, A₀ g x a → (BitCodec.encode
        (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD)
    (hPOKC :
      let E0 := loopBase (emptyOps S)
      PrimOKC (O := O) w M enc A
        (codeQueryNPost serC guardC desC (compileExpr w E0 ePost) lS lG lD)
        ((lS + lG + lD + 12) + exprLen E0 ePost + 6)
        (max 3 (exprReq E0 ePost + 2))
        (fun _ => Comp.query g (.var .zero))
        (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12 + bM * ePost.cost + 6)) :
    let E0 := loopBase (emptyOps S)
    let lPost := exprLen E0 ePost
    let rPost := exprReq E0 ePost
    let TPost := bM * ePost.cost
    PrimOKCHT (O := O) P w M enc A
      (codeQueryNPost serC guardC desC (compileExpr w E0 ePost) lS lG lD)
      ((lS + lG + lD + 12) + lPost + 6)
      (max 3 (rPost + 2))
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12 + TPost + 6) := by
  intro E0 lPost rPost TPost
  have hGenPostT : GenOKT w M enc bM (compileExpr w E0 ePost) lPost rPost
      (exprExtra E0 ePost) ePost :=
    Computational.Proofs.WordRAM.Compile.Touched.ExprComp.compileExpr_okOnT E0
      (loopBase_extOKOnT (O := emptyOps S) (w := w) (M := M) (enc := enc) hb28)
      hb28 hbW ePost (exprOps_empty ePost)
  obtain ⟨hlP, tPost, htPost, okPostT⟩ := hGenPostT
  have htPostLe : ∀ ρ : Env [rawT], tPost ρ ≤ TPost := by
    intro ρ; cases ρ with
    | cons v ρ0 =>
      cases ρ0
      have h1 := htPost (.cons v .nil)
      rw [heZero v] at h1; omega
  have hOut' : ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨g, x⟩, rest) := by
    intro n ws x hO
    obtain ⟨hws, hn⟩ := hOut n ws x hO
    refine ⟨congrArg List.length hws, hn, [], ?_⟩
    rw [hws, hn]
    obtain ⟨_, -, he⟩ := packBits_spec hw
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    rw [he]; simpa using hdec x
  refine PrimOKCHT.of_primOKC hPOKC (fun Δ => ⟨fun ρ =>
    2 * tS (envHead ρ) + L (envHead ρ) + tG (L (envHead ρ)) + tD (L (envHead ρ)) + 12 + TPost + 6,
    fun _ _ => le_rfl, ?_⟩)
  intro p offs dst room o hr hblk ρ hb
  have hroom3 : 3 ≤ room := le_trans (Nat.le_max_left _ _) hr
  have hroomP : rPost ≤ room - 2 := by
    have := le_trans (Nat.le_max_right _ _) hr; omega
  cases ρ with
  | cons x ρ' =>
    simp only [envHead_cons]
    let l1 := lS + lG + lD + 12
    simp only [codeQueryNPost] at hblk
    have hB1q : BlockAt p o (codeQueryN serC guardC desC lS lG offs (dst + 1) o) :=
      hblk.left.left
    have hBP : BlockAt p (o + l1) (compileExpr w E0 ePost [dst + 1] (dst + 2) (o + l1)) :=
      blockAt_cast _ hblk.left.right (by rw [codeQueryN_length hlS hlG hlD])
    have hBF : BlockAt p (o + l1 + lPost) (copyFin (dst + 2) dst) :=
      blockAt_cast _ hblk.right (by simp [codeQueryN_length hlS hlG hlD, hlP]; omega)
    have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
    simp only [codeQueryN] at hB1q
    rw [hoG] at hB1q
    have hB1 : BlockAt p o (qSeg1 (offs.headD 0)) := hB1q.left.left.left.left.left.left
    have hBS : BlockAt p (o + 4) (serC (o + 4)) := blockAt_cast _
      hB1q.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
    have hBQ : BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
      hB1q.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
    have hBG : BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) := blockAt_cast _
      hB1q.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
    have hB3 : BlockAt p (o + (4 + lS) + 1 + lG) qSeg3N := blockAt_cast _
      hB1q.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega)
    have hBD : BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + lG + 4)) :=
      blockAt_cast _ hB1q.left.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG]; omega)
    rw [show o + (4 + lS) + 1 + lG + 4 = o + (4 + lS) + 1 + (lG + 4) by omega] at hBD
    have hB4 : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD (dst + 1)) :=
      blockAt_cast _ hB1q.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
    have hIQ : p[o + (4 + lS)]? = some (.query regHp regQ regC regT) := by
      simpa using hBQ 0 (by simp)
    have hoL1 : o + (4 + lS) + 1 + (lG + 4 + lD + 3) = o + l1 := by omega
    have hPostOKT : ExprOKT w M enc p (o + (4 + lS) + 1 + (lG + 4 + lD + 3)) lPost ePost
        [dst + 1] (dst + 2) (room - 2) (fun _ => TPost) := by
      rw [hoL1]
      exact (okPostT p [dst + 1] (dst + 2) (room - 2) (o + l1) hroomP hBP).mono_time htPostLe
    have hBF' : BlockAt p (o + (4 + lS) + 1 + ((lG + 4 + lD + 3) + lPost)) (copyFin (dst + 2) dst) := by
      rw [show o + (4 + lS) + 1 + ((lG + 4 + lD + 3) + lPost) = o + l1 + lPost by omega]
      exact hBF
    let Y := 2 * tS x + L x + tG (L x) + tD (L x) + 12 + TPost + 6
    let qEncG := Computational.Proofs.WordRAM.Compile.QueryG.qEnc I g x
    let aEncG := Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x
    have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A₀ g x a → In bs (rawClamp x a) ∧
        aEncG a = qEncG ++ bs := fun a =>
      if ha : A₀ g x a then let ⟨bs, h⟩ := hsplitN x a ha; ⟨bs, fun _ => h⟩
      else ⟨[], fun h => absurd h ha⟩
    choose bsf hbsf using key
    have hbsL : ∀ a, A₀ g x a → (bsf a).length ≤ L x := fun a ha => by
      have h1 := congrArg List.length (hbsf a ha).2
      have h2 := hL x a ha
      dsimp only [aEncG, qEncG, Computational.Proofs.WordRAM.Compile.QueryG.aEnc,
        Computational.Proofs.WordRAM.Compile.QueryG.qEnc] at h1
      simp only [List.length_append] at h1; omega
    -- Head (`qSeg1 ++ serC`)
    have hH1 := straight_spec (spec := wireSpec I) w M p (qSeg1 (offs.headD 0)) o hB1
    rw [qSeg1_length] at hH1
    have hSer := hS p (o + 4) hb hBS
    obtain ⟨gS, hSB⟩ := hSer.1 x
    have hH_spec := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq (block_mono hH1
        (Pre' := FramePre w enc (.cons x ρ') offs hb dst room Y)
        (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
          FramePre w enc (.cons x ρ') offs hb dst room Y c)
        (fun c _ hc => by
          obtain ⟨-, _⟩ := framePre_head hc
          obtain ⟨-, -, -, _, _, hfit, -⟩ := hc
          exact qSeg1_safe _ c
            (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfit))
        (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl) hSB
      (fun c _ hc _ _ => by
        obtain ⟨hR, -⟩ := framePre_head hc
        obtain ⟨-, -, -, -, -, hfit, -⟩ := hc
        obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
        exact ⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp],
          by rw [hC]; exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by dsimp only [Y]; omega) hfit⟩)
    have hB1_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M)
      (p := p) (qSeg1 (offs.headD 0))
      (Pre := FramePre w enc (.cons x ρ') offs hb dst room Y)
      (B := fun c => c.data.regs regHp + Y) hB1 rfl
      (fun c _ hc => by
        obtain ⟨-, hk⟩ := framePre_head hc
        obtain ⟨-, -, _, hwin, hbhp, _, -⟩ := hc
        dsimp only [List.headD, Y] at hk ⊢
        simp [qSeg1, loadSlot, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
          RAMBinOp.eval, Function.update, regD, regFp, regHp] at hk hwin hbhp ⊢; omega)
    have hBS_tch := blockExitsHaltTouchedWhere_of_det (P := P) hSB (hSer.2 x) (fun _ _ h => h)
    have hH_tch := blockExitsHaltTouchedWhere_seq
      (block_mono hH1
        (Pre' := FramePre w enc (.cons x ρ') offs hb dst room Y)
        (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
          FramePre w enc (.cons x ρ') offs hb dst room Y c)
        (fun c _ hc => by
          obtain ⟨-, _⟩ := framePre_head hc
          obtain ⟨-, -, -, _, _, hfit, -⟩ := hc
          exact qSeg1_safe _ c
            (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfit))
        (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl)
      hB1_tch.toBlockHaltTouchedWhere hBS_tch
      (fun _ _ h => h) (fun _ _ _ => le_rfl)
      (fun c c₁ _ hc _ _ ⟨e1, _⟩ => by
        subst c₁
        obtain ⟨hR, -⟩ := framePre_head hc
        obtain ⟨-, -, -, -, -, hfit, -⟩ := hc
        obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
        exact ⟨⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp],
          by rw [hC]; exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by dsimp only [Y]; omega) hfit⟩,
          by rw [hC]; dsimp only [Y]; omega⟩)
    -- Tail (`(lG + 4 + lD + 3) + lPost + 6`)
    let TailPre3 (a : (I.cod g).denote) (c : RAMCfg numRegs) : Prop :=
      TailPre w (aEncG a) qEncG hb (dst + 1) (tD (bsf a).length + TPost + 6) c ∧
      c.data.regs regFp + dst + room ≤ hb
    have hGuard := hG₀ p (o + (4 + lS) + 1) hBG
    have hDes := hD p (o + (4 + lS) + 1 + (lG + 4)) hb hBD
    have hTail3 : ∀ a, P ⟨g, x⟩ a → A₀ g x a →
        BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + (4 + lS) + 1)
          (((lG + 4 + lD + 3) + lPost) + 6)
          (TailPre3 a)
          (fun qc => qc.data.regs regC + (aEncG a).length + (tD (bsf a).length + TPost + 6)) := by
      intro a hPa ha0
      obtain ⟨hIn, hsp⟩ := hbsf a ha0
      obtain ⟨gK1, hK1⟩ := queryTailN_clamp (dst := dst + 1) hw g x a (rawClamp x a) ha0
        hGuard.1 hB3 hKD hDes.1 hB4 (aEncG a) qEncG (bsf a) hIn rfl rfl hsp
      have hK1_sp := block_mono hK1
        (Pre' := TailPre3 a)
        (Post' := fun c c' => c' = gK1 c ∧
          (TailPre3 a c ∧
            TailPost w enc rawT (rawClamp x a) (aEncG a) hb (dst + 1) (tD (bsf a).length) c c'))
        (fun c _ ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, _⟩ =>
          ⟨h1, h2, h3, h4, h5, h6,
            Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) h7⟩)
        (fun _ _ _ hc _ ⟨hEq, hTP⟩ => ⟨hEq, hc, hTP⟩) le_rfl
      have hK1_tch := queryTailN_clamp_exitsHT hw g x a (rawClamp x a) hPa ha0
        hGuard.2 hB3 hKD hDes hB4 (bsf a) hIn hsp
      obtain ⟨gE, hEB⟩ := hPostOKT.1 (.cons (rawClamp x a) .nil) hb (spec := wireSpec I)
      have hET := blockExitsHaltTouchedWhere_of_det (P := P) hEB
        (hPostOKT.2 (.cons (rawClamp x a) .nil) hb (spec := wireSpec I)) (fun _ _ h => h)
      have hFP_c1 : ∀ c : RAMCfg numRegs, TailPre3 a c →
          TailPost w enc rawT (rawClamp x a) (aEncG a) hb (dst + 1) (tD (bsf a).length) c (gK1 c) →
          FramePre w enc (.cons (rawClamp x a) .nil) [dst + 1] hb (dst + 2) (room - 2)
            TPost (gK1 c) := by
        intro c ⟨⟨_, _, _, hb0, hbhp, _, hFit⟩, hwin⟩ ⟨hfp1, hle1, hle1', hR1, _⟩
        refine ⟨⟨by rw [hfp1]; exact hR1, trivial⟩, ?_, hb0, by rw [hfp1]; omega,
          by omega, Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hFit,
          ⟨hRawFit x a ha0, trivial⟩⟩
        intro o' ho'; simp at ho'; omega
      have h12_sp := seq_det hK1_sp hEB (fun c _ hc ⟨_, hTP⟩ =>
        ⟨hFP_c1 c hc hTP, hPostFit x a ha0⟩)
      have h12_tch := blockExitsHaltTouchedWhere_seq
        (PreA := TailPre3 a)
        (B := fun qc => qc.data.regs regC + (aEncG a).length + (tD (bsf a).length + TPost + 6))
        hK1_sp
        (hK1_tch.toBlockHaltTouchedWhere.mono
          (B₂ := fun qc => qc.data.regs regC + (aEncG a).length + (tD (bsf a).length + TPost + 6))
          (fun c _ ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, _⟩ =>
            ⟨h1, h2, h3, h4, h5, h6,
              Computational.Proofs.WordRAM.Compile.Phase.fits_mono
                (by dsimp only [aEncG, Computational.Proofs.WordRAM.Compile.QueryG.aEnc]; omega) h7⟩)
          (fun _ _ _ => by dsimp only [aEncG, Computational.Proofs.WordRAM.Compile.QueryG.aEnc]; omega))
        hET
        (fun _ _ h => h) (fun _ _ _ => le_rfl)
        (fun c c₁ _ hc _ _ ⟨hc1, _, hTP⟩ => by
          subst hc1
          exact ⟨⟨hFP_c1 c hc hTP, hPostFit x a ha0⟩, by
            have := hTP.2.2.1; dsimp only; omega⟩)
      have hFin_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P)
        (w := w) (M := M) (p := p) (copyFin (dst + 2) dst)
        (Pre := fun c₂ => c₂.data.regs regFp + dst + room ≤ c₂.data.regs regHp ∧ 3 ≤ room)
        (B := fun c₂ => c₂.data.regs regHp) hBF' rfl
        (fun c₂ _ ⟨hwin2, hr3⟩ => by
          simp only [regFp, regHp] at hwin2
          simp [copyFin, loadSlot, storeSlot,
            Computational.Proofs.WordRAM.Compile.Templates.Scalar.r2,
            
            Computational.Proofs.WordRAM.Compile.Templates.Scalar.r4,
            InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, RAMBinOp.eval,
            Function.update, regFp, regHp] at hwin2 ⊢
          omega)
      have h123_tch := blockExitsHaltTouchedWhere_seq
        (PreA := TailPre3 a)
        h12_sp h12_tch.toBlockHaltTouchedWhere
        (by simpa only [copyFin_length] using hFin_tch)
        (fun _ _ h => h) (fun _ _ _ => le_rfl)
        (fun c c₂ _ hc _ _ ⟨hc2, ⟨_, hTP⟩, _, hDisc⟩ => by
          subst hc2
          obtain ⟨hfp1, hle1, hle1', _, _⟩ := hTP
          obtain ⟨hfp2, hle2, hle2', _, _⟩ := hDisc
          obtain ⟨⟨_, _, _, _, hbhp, _, _⟩, hwin⟩ := hc
          exact ⟨⟨by rw [hfp2, hfp1]; omega, hroom3⟩, by dsimp only at hle2' ⊢; omega⟩)
      exact h123_tch
    let PreQ : RAMCfg numRegs → Prop := fun c =>
      (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧
        c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
      c.data.regs regQ = qEncG.length ∧
      c.data.regs regC = c.data.regs regHp + (packBits w qEncG).length ∧
      (packBits w qEncG).length ≤ tS x ∧
      0 < hb ∧ hb ≤ c.data.regs regHp ∧
      c.data.regs regFp + dst + room ≤ hb ∧ Fits w (c.data.regs regHp + Y)
    have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
          c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
    have hQH := queryAfterHead_exitsHT (A := A₀) (PreQ := PreQ)
      (B := fun c => c.data.regs regHp + Y) x
      (by omega) hIQ
      (fun c ⟨_, hQ, _, hle, _, _, _, hF⟩ => by
        rw [hQ, ← packBits_length hw]
        exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by dsimp only [Y]; omega) hF)
      (fun c ⟨⟨_, ws, hO, hm⟩, hQ, _⟩ => by
        obtain ⟨hwsl, _, rest, hd⟩ := hOut' _ _ x hO
        have hwf : wordsFor w (c.data.regs regQ) = ws.length := by
          rw [hQ, ← packBits_length hw, hwsl]
        refine ⟨rest, ?_⟩
        unfold queryIn; rw [hm, unpackWords_writeWords_take _ _ _ hwf]; exact hd)
      (fun _ hc => hc.2.1)
      hGuard.2 hTail3
      (fun c a _ ⟨_, hQ, hC, hle, _⟩ _ ha0 => by
        have h1 := hL x a ha0
        have h2 := packBits_length_le hw (aEncG a)
        dsimp only [aEncG, qEncG, Y, Computational.Proofs.WordRAM.Compile.QueryG.aEnc,
          Computational.Proofs.WordRAM.Compile.QueryG.qEnc] at h1 h2 hQ hC ⊢
        rw [hQ, ← packBits_length hw, hC]
        exact ⟨by omega, by omega⟩)
      (fun c a _ ⟨_, hQ, hC, hle, h0, hbhp, hwin, hF⟩ _ ha0 => by
        have h1 := hL x a ha0
        have h2 := packBits_length_le hw (aEncG a)
        have h3 := hmD (hbsL a ha0)
        have h4 := hmG h1
        dsimp only [aEncG, qEncG, Y, Computational.Proofs.WordRAM.Compile.QueryG.aEnc,
          Computational.Proofs.WordRAM.Compile.QueryG.qEnc] at h1 h2 hQ hC hle hF ⊢
        refine ⟨⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
        · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
        · rw [hne c a regC (by decide)]
          exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono
            (show c.data.regs regC + (packBits w (aEncG a)).length ≤ _ by
              dsimp only [aEncG, Computational.Proofs.WordRAM.Compile.QueryG.aEnc]; omega) hF
        · rw [hne c a regQ (by decide)]; exact hQ
        · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
        · rw [hne c a regHp (by decide)]; exact hbhp
        · rw [hne c a regFp (by decide)]; omega
        · rw [hne c a regC (by decide)]
          exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono
            (show c.data.regs regC + (aEncG a).length + (tD (bsf a).length + TPost + 6) ≤ _ by
              dsimp only [aEncG, Computational.Proofs.WordRAM.Compile.QueryG.aEnc]; omega) hF
        · rw [hne c a regFp (by decide)]; exact hwin
        · rw [hne c a regC (by decide)]; omega)
    let PreAll : RAMCfg numRegs → Prop := fun c =>
      FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
        compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ')
    have hAll := blockExitsHaltTouchedWhere_seq
      (PreA := PreAll)
      hH_spec
      (hH_tch.toBlockHaltTouchedWhere.mono (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl))
      hQH
      (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl)
      (fun c c₂ _ ⟨hFP, _⟩ _ _ ⟨⟨_, _⟩, e2, ws, hO, hwsl, hm, hcur, hhp, _, hKp⟩ => by
        subst c₂
        obtain ⟨-, _⟩ := framePre_head hFP
        obtain ⟨-, -, h0, hwin, hbhp, hfit, -⟩ := hFP
        obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
        obtain ⟨hwslen, hn, -⟩ := hOut' _ _ x hO
        have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
          rw [hKp _ hKS2, hFp1]
        have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by
          rw [hhp, hHp1]
        exact ⟨⟨⟨c.data.mem, ws, hO, by rw [hm, hC1, hM1, hhp']⟩, hn,
          by rw [hcur, hC1, hhp', hwslen], by rw [← hwslen]; exact hwsl, h0,
          by rw [hhp']; exact hbhp, by rw [hfp]; exact hwin, by rw [hhp']; exact hfit⟩,
          by rw [hhp']⟩)
    rw [show (lS + lG + lD + 12) + lPost + 6 =
      (4 + lS) + (1 + (((lG + 4 + lD + 3) + lPost) + 6)) by omega]
    exact hAll.toBlockHaltTouchedWhere

open Classical in
theorem queryPrimOKN_post_bPost_HT {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A A₀ : AnsPred I} {rawT : Ty S} (hw : 0 < w) (g : I.Tag)
    (rawClamp : (I.dom g).denote → (I.cod g).denote → rawT.denote)
    (clamp : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (ePost : Expr (emptyOps S) [rawT] (I.cod g))
    (heZero : ∀ v, exprExtra (loopBase (emptyOps S)) ePost (.cons v .nil) = 0)
    (hRawFit : ∀ x a, A₀ g x a → ValFitsW w enc rawT (rawClamp x a))
    (hPostFit : ∀ x a, A₀ g x a → exprFitsW w enc ePost (.cons (rawClamp x a) .nil))
    (hPostEval : ∀ x a, A₀ g x a → ePost.eval (.cons (rawClamp x a) .nil) = clamp x a)
    (hA_imp : ∀ x a, A g x a → A₀ g x a ∧ clamp x a = a)
    (hA_clamp : ∀ x a, A₀ g x a → A g x (clamp x a))
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOKT (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      Computational.Proofs.WordRAM.Compile.SpecG.AGuardOK w M A₀ p o lG regQ regC regT tG ∧
      AGuardTagHT P w M A₀ g p o lG regQ regC regT tG)
    {In : List Bool → rawT.denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKNT (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD rawT tD In)
    (hsplitN : ∀ x a, A₀ g x a → ∃ bs, In bs (rawClamp x a) ∧
      BitCodec.encode
          (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x a, A₀ g x a → (BitCodec.encode
        (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    let E0 := loopBase (emptyOps S)
    let lPost := exprLen E0 ePost
    let rPost := exprReq E0 ePost
    let TPost := bPost w * ePost.cost
    PrimOKCHT (O := O) P w M enc A
      (codeQueryNPost serC guardC desC (compileExpr w E0 ePost) lS lG lD)
      ((lS + lG + lD + 12) + lPost + 6)
      (max 3 (rPost + 2))
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12 + TPost + 6) :=
  queryPrimOKN_post_mult_HT P hw (bPost_ge_28 w) (bPost_w_ok w) g rawClamp ePost heZero
    hRawFit hPostFit hlS hlG hlD hKS2 hKD hS hOut hdec hG₀ hD hsplitN hL hmG hmD
    (queryPrimOKN_post_bPost (O := O) (I := I) hw g rawClamp clamp ePost heZero
      hRawFit hPostFit hPostEval hA_imp hA_clamp hlS hlG hlD hKS2 hKD
      (fun p o hb hblk => (hS p o hb hblk).1) hOut hdec
      (fun p o hblk => (hG₀ p o hblk).1)
      (fun p o hb hblk => (hD p o hb hblk).1) hsplitN hL hmG hmD)

/-- **Universal primitive-tag `QueryCodeOKOnHT` for `mkSessQueryCodeOfChal_opCap` (`sessFlatTag`).** -/
theorem mkSessQueryCodeOfChal_opCap_okOnHT {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (P : ∀ q : (wireSpec (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g = some o →
      (A g x y ↔ sessWireAnsA hI (capOp o) g x y))
    (hPAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g = some o →
      P ⟨g, x⟩ y → sessWireAnsA hI (capOp o) g x y)
    (chalQC : QueryCode I) (M : RAMMacros)
    (hChal : ∀ g₀ : I.Tag,
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      letI := BR.domCodec
      letI := BR.pairCodec
      PrimOKCHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
        w M (aEnc ℓ Pt) A
        (chalQC.gQ g₀) (chalQC.lQ g₀) (chalQC.rQ g₀)
        (d := J_re.dom (.inr (.inr g₀))) (u := J_re.cod (.inr (.inr g₀)))
        (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
        (fun x => B * J_re.qCost (.inr (.inr g₀)) + chalQC.XQ g₀ x)) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
      w M (aEnc ℓ Pt) A B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := I) g = true)
      (reSampQC f (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)) hU
  · exact nomatch h
  · exact PrimOKCHT.mono_time
      (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 (hcapOp .ptEnc) hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) P
        (fun x y => hAprim _ x y .ptEnc rfl)
        (fun x y => hPAprim _ x y .ptEnc rfl) rfl rfl
        (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (ptEncDomSer_t w regQ_ge13 [false])
        (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun _ y => (sLay_layEnc ReductionDsl.PK _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKCHT.mono_time
      (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 (hcapOp (.sym o)) hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩) P
        (fun x y => hAprim _ x y (.sym o) rfl)
        (fun x y => hPAprim _ x y (.sym o) rfl)
        (symCod_adm o) (by cases o <;> rfl)
        (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (symOpDomSer_t w regQ_ge13 [false] o)
        (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (fun _ y => (symCod_layEnc o _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKCHT.mono_time
      (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 (hcapOp (.grp o)) hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inl (.inr o)), h⟩) P
        (fun x y => hAprim _ x y (.grp o) rfl)
        (fun x y => hPAprim _ x y (.grp o) rfl)
        (grpCod_adm o) (by cases o <;> rfl)
        (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (grpOpDomSer_t w regQ_ge13 [false] o)
        (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (fun _ y => (grpCod_layEnc o _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKCHT.mono_time
      (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 (hcapOp .ptDec) hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) P
        (fun x y => hAprim _ x y .ptDec rfl)
        (fun x y => hPAprim _ x y .ptDec rfl) rfl rfl
        (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (ptDecDomSer_t w regQ_ge13 [false])
        (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun _ y => (sLay_layEnc (.opt PtT) _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · cases o with
    | decEncCheck =>
        exact PrimOKCHT.mono_time
          (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hw0 (hcapOp (.curve .decEncCheck)) hPt hLawful hSplitW hI M
            (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) P
            (fun x y => hAprim _ x y (.curve .decEncCheck) rfl)
            (fun x y => hPAprim _ x y (.curve .decEncCheck) rfl) rfl rfl
            (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
            (curveOpDomSer_t w regQ_ge13 [false] .decEncCheck)
            (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
            (fun _ y => (sLay_layEnc .bool _ y).symm))
          (fun _ => Nat.le_add_left _ _)
    | checkRatchetKeyOnCurve =>
        exact PrimOKCHT.mono_time
          (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hw0 (hcapOp (.curve .checkRatchetKeyOnCurve)) hPt hLawful
            hSplitW hI M
            (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) P
            (fun x y => hAprim _ x y (.curve .checkRatchetKeyOnCurve) rfl)
            (fun x y => hPAprim _ x y (.curve .checkRatchetKeyOnCurve) rfl) rfl rfl
            (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
            (curveOpDomSer_t w regQ_ge13 [false] .checkRatchetKeyOnCurve)
            (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
            (fun _ y => (sLay_layEnc .bool _ y).symm))
          (fun _ => Nat.le_add_left _ _)
  · have ho : spqrOpFlat o = true := hU
    dsimp only [reSampQC, mkSessQueryCodeOfChal_opCap, mkSessQueryCodeOfChal_cap,
      mkSessQueryCodeOfChal, sessOpOfBaseTag]
    simp only [ho, ↓reduceDIte]
    exact PrimOKCHT.mono_time
      (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 (hcapOp (.spqr o)) hPt hLawful hSplitW hI M
        (.inl ⟨.inr o, h⟩) P
        (fun x y => hAprim _ x y (.spqr o) rfl)
        (fun x y => hPAprim _ x y (.spqr o) rfl)
        (spqrCod_adm o) (by cases o <;> rfl)
        (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
        (spqrFlatOpDomSer_t w regQ_ge13 [false] o ho)
        (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
        (fun _ y => (spqrCod_layEnc o _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact PrimOKCHT.mono_time
        (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapOp .samplePt) hPt hLawful hSplitW hI M
          (.inr (.inl ⟨.base .pt, h⟩)) P
          (fun x y => hAprim _ x y .samplePt rfl)
          (fun x y => hPAprim _ x y .samplePt rfl) rfl rfl
          (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          (samplePtDomSer_t w regQ_ge13 [false])
          (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ())
          (fun _ y => (sLay_layEnc PtT _ y).symm))
        (fun _ => Nat.le_add_left _ _)
  · exact hChal g₀

/-- **Universal all-tag `QueryCodeOKOnHT` (`fun _ => True`) for `mkSessQueryCodeAll_opCap`**, using
`SessionTouchedSlices.spqrChainAddEpochDomSer_nserIT` on `.spqrChainAddEpoch`! -/
theorem mkSessQueryCodeAll_opCap_okOnHT {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (P : ∀ q : (wireSpec (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g = some o →
      (A g x y ↔ sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI (capOp o) g x y))
    (hPAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g = some o →
      P ⟨g, x⟩ y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI (capOp o) g x y)
    (chalQC : QueryCode I) (M : RAMMacros)
    (hChal : ∀ g₀ : I.Tag,
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      letI := BR.domCodec
      letI := BR.pairCodec
      PrimOKCHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
        w M (aEnc ℓ Pt) A
        (chalQC.gQ g₀) (chalQC.lQ g₀) (chalQC.rQ g₀)
        (d := J_re.dom (.inr (.inr g₀))) (u := J_re.cod (.inr (.inr g₀)))
        (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
        (fun x => B * J_re.qCost (.inr (.inr g₀)) + chalQC.XQ g₀ x)) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) P
      w M (aEnc ℓ Pt) A B (fun _ => True)
      (reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)) _
  · exact nomatch h
  · exact PrimOKCHT.mono_time
      (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 (hcapOp .ptEnc) hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) P
        (fun x y => hAprim _ x y .ptEnc rfl) (fun x y => hPAprim _ x y .ptEnc rfl) rfl rfl
        (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (ptEncDomSer_t w regQ_ge13 [false])
        (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun _ y => (sLay_layEnc ReductionDsl.PK _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKCHT.mono_time
      (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 (hcapOp (.sym o)) hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩) P
        (fun x y => hAprim _ x y (.sym o) rfl) (fun x y => hPAprim _ x y (.sym o) rfl)
        (symCod_adm o) (by cases o <;> rfl)
        (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (symOpDomSer_t w regQ_ge13 [false] o)
        (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (fun _ y => (symCod_layEnc o _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKCHT.mono_time
      (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 (hcapOp (.grp o)) hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inl (.inr o)), h⟩) P
        (fun x y => hAprim _ x y (.grp o) rfl) (fun x y => hPAprim _ x y (.grp o) rfl)
        (grpCod_adm o) (by cases o <;> rfl)
        (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (grpOpDomSer_t w regQ_ge13 [false] o)
        (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (fun _ y => (grpCod_layEnc o _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKCHT.mono_time
      (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 (hcapOp .ptDec) hPt hLawful hSplitW hI M
        (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) P
        (fun x y => hAprim _ x y .ptDec rfl) (fun x y => hPAprim _ x y .ptDec rfl) rfl rfl
        (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (ptDecDomSer_t w regQ_ge13 [false])
        (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun _ y => (sLay_layEnc (.opt PtT) _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · cases o with
    | decEncCheck =>
        exact PrimOKCHT.mono_time
          (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hw0 (hcapOp (.curve .decEncCheck)) hPt hLawful hSplitW hI M
            (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) P
            (fun x y => hAprim _ x y (.curve .decEncCheck) rfl)
            (fun x y => hPAprim _ x y (.curve .decEncCheck) rfl) rfl rfl
            (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
            (curveOpDomSer_t w regQ_ge13 [false] .decEncCheck)
            (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
            (fun _ y => (sLay_layEnc .bool _ y).symm))
          (fun _ => Nat.le_add_left _ _)
    | checkRatchetKeyOnCurve =>
        exact PrimOKCHT.mono_time
          (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hw0 (hcapOp (.curve .checkRatchetKeyOnCurve)) hPt hLawful
            hSplitW hI M
            (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) P
            (fun x y => hAprim _ x y (.curve .checkRatchetKeyOnCurve) rfl)
            (fun x y => hPAprim _ x y (.curve .checkRatchetKeyOnCurve) rfl) rfl rfl
            (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
            (curveOpDomSer_t w regQ_ge13 [false] .checkRatchetKeyOnCurve)
            (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
            (fun _ y => (sLay_layEnc .bool _ y).symm))
          (fun _ => Nat.le_add_left _ _)
  · by_cases ho : spqrOpFlat o = true
    · dsimp only [reSampQC, mkSessQueryCodeAll_opCap, mkSessQueryCodeAll_cap, mkSessQueryCodeAll,
        sessOpOfBaseTag]
      simp only [ho, ↓reduceDIte]
      exact PrimOKCHT.mono_time
        (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapOp (.spqr o)) hPt hLawful hSplitW hI M
          (.inl ⟨.inr o, h⟩) P
          (fun x y => hAprim _ x y (.spqr o) rfl) (fun x y => hPAprim _ x y (.spqr o) rfl)
          (spqrCod_adm o) (by cases o <;> rfl)
          (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
          (spqrFlatOpDomSer_t w regQ_ge13 [false] o ho)
          (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
          (fun _ y => (spqrCod_layEnc o _ y).symm))
        (fun _ => Nat.le_add_left _ _)
    · have ho' : o = .spqrChainAddEpoch := by
        cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      exact PrimOKCHT.mono_time
        (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapOp (.spqr .spqrChainAddEpoch)) hPt hLawful hSplitW hI M
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) P
          (fun x y => hAprim _ x y (.spqr .spqrChainAddEpoch) rfl)
          (fun x y => hPAprim _ x y (.spqr .spqrChainAddEpoch) rfl)
          (spqrCod_adm .spqrChainAddEpoch) rfl
          (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          (spqrChainAddEpochDomSer_nserIT w regQ_ge13 [false])
          (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          (fun _ y => (spqrCod_layEnc .spqrChainAddEpoch _ y).symm))
        (fun _ => Nat.le_add_left _ _)
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact PrimOKCHT.mono_time
        (sessTag_primOKC_at_cap_HT (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapOp .samplePt) hPt hLawful hSplitW hI M
          (.inr (.inl ⟨.base .pt, h⟩)) P
          (fun x y => hAprim _ x y .samplePt rfl) (fun x y => hPAprim _ x y .samplePt rfl) rfl rfl
          (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          (samplePtDomSer_t w regQ_ge13 [false])
          (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ())
          (fun _ y => (sLay_layEnc PtT _ y).symm))
        (fun _ => Nat.le_add_left _ _)
  · exact hChal g₀

end ClampedAndTightQueries

end Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp
