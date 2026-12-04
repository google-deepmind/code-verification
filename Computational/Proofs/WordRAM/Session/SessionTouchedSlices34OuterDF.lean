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
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp  -- proof-setup: allow-public-import shared sibling definitions and theorems
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes  -- proof-setup: allow-public-import shared sibling definitions and theorems
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8  -- proof-setup: allow-public-import shared sibling definitions and theorems

/-!
# SessionTouchedSlices34OuterDF — Slice s4 OuterDF phase codecs and 3-phase closers

**Not trusted.** Split sub-module of `SessionTouchedSlices34` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF

open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (RAMPhaseRawHaltsAt
  nativeRC_phases_haltStep_of_raw_halts)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp (nw_desFOKNT_bs sLayPtCap_blockTouched sLayPt_desFOKNT_clamp sLayPt_desFOKNT_clamp65 sLayPt_desFOKNT_fpSt65 sessTag_primOKC_at_cap_HT sessTag_primOKC_capNat65_HT queryPrimOKN_post_bPost_HT mkSessQueryCodeOfChal_opCap_okOnHT mkSessQueryCodeAll_opCap_okOnHT)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes (ckaSessQueryCode_opCap_okOnHT
  prngSessQueryCode_opCap_okOnHT fsSessQueryCode_opCap_okOnHT f8ChalQC35_opCap dfChalQC35_opCap
  f8ChalQC35_opCap_primOKCHT f8SessQueryCode_opCap_okOnHT dfChalQC35_opCap_primOKCHT
  dfSessQueryCode_opCap_okOnHT f8SessQueryCodeAll_opCap_okHT dfSessQueryCodeAll_opCap_okHT
  sessBaseExtCodeC_extOKCHaltOn_of_qc ckaSessExtCodeC_extOKCHaltOn_closed
  prngSessExtCodeC_extOKCHaltOn_closed fsSessExtCodeC_extOKCHaltOn_closed
  f8SessExtCodeC_extOKCHaltOn_closed dfSessExtCodeC_extOKCHaltOn_closed
  f8SessAllExtCodeC_extOKCHaltOn_closed dfSessAllExtCodeC_extOKCHaltOn_closed)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (desFOKNT_mono_keep sLayPt_desFOKNT_st65 Fig8TSerIT fig8OfNSerI_t fig8TserProd_t fig8TserOpt_t tserList_t fsRecvStTSer_t optRecvSer_t TSer4T ofTSerI_t4 ofNSerI_t4 tser4Prod_t tser4Opt_t tser4UntaggedSum_t tblLookupCode_blockTouched tser4TblPrefixRest_t fig8StTailSer_t fig8StSer_t fig8SmRTSer_t SerNatOKPOutT serNatOKPT_of_nwTSer4Code fig8SmRSerCode_serNatOKPT_split fig8SmRSerCode_serNatOKPT_outBound serNatHaltOutT_spec handlePCN_touched_where_out nativeRC_handle_touched_lt_out phaseDesCode_desOKT phaseDesCode_bool_desOKT phaseDesCode_dynInUnit_desOKT spk_assocSumVal_eq assoc5Val_eq_s34 phaseDesAssoc5Code_desOKT65 fig8SmCodecCode_step_desOKT65 fig8SmSer_unit_serNatOKPT fig8SmSer_bool_serNatOKPT shortAnsAt_le_sessWireAnsA inOK_of_len_le_34 desSerOK_nativeRC_init_34 desSerOKG_nativeRC_handle_34 desSerOKG_nativeRC_finish_34 Fig8InitDesSpec fig8InitDesSpec_dynInUnit transducer_progs_eq_of_eq compOps_mono_34 fig8Slice_phases_haltStep_of_ext dynFig8SmCodecCode_ccEq)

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


/-! ## 3b. Slice `s4` (`OuterDF`) Phase Codecs: `rdLeftTag_blockTouched`, `leftTagPhaseDesOKT`, `fig8SmDFCodecCode` / `dynFig8SmDFCodecCode` / `sessPhaseCodecCode`, `smRT_serNatOKPT`, & 3-Phase Closers -/

section SliceS4OuterDFPhaseCodecs

/-! ### 3b.1 `rdLeftTag_blockTouched` → `ndesLeftTag_blockTouched` → `leftTagPhaseDesOKT` → `smQT_phaseDesOKT` & `fig8DFQ_phaseDesOKT` -/

/-- **`rdLeftTag K o` meets `BlockTouched`** strictly below `c.data.regs rC + (c.data.regs rSB + |leftTagBits K idx|) / w + 1`. -/
theorem rdLeftTag_blockTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (M : RAMMacros) (p : RAMProgram numRegs) :
    ∀ (K idx o : ℕ), K < 2 ^ w → idx ≤ K → BlockAt p o (rdLeftTag K o) →
      BlockTouched (spec := spec) w M p o (rdLeftTagLen K)
        (RdPre w (leftTagBits K idx))
        (fun c => c.data.regs rC + (c.data.regs rSB + (leftTagBits K idx).length) / w + 1)
  | 0, idx, o, _, hidx, hc => by
      have hidx0 : idx = 0 := by omega
      subst hidx0
      exact simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) [.copy rD rZ] hc rfl
        (fun _ _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  | K + 1, idx, o, hK, hidx, hc => by
      have hw1 : 1 ≤ w := by
        by_contra hnw
        have hw0 : w = 0 := by omega
        subst hw0
        omega
      obtain ⟨hFix, hIte⟩ := blockAt_app hc (rdFix_length 1 o)
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hIte
      have hEl : ([RAMInstr.const rD (K + 1)] : List (RAMInstr numRegs)).length = 1 := rfl
      have hTl : (rdLeftTag K (o + 16 + 1 + 2)).length = rdLeftTagLen K := rdLeftTag_length K _
      simp only [hEl, hTl] at hbr hj hT
      by_cases heq : idx = K + 1
      · subst heq
        have hbits : leftTagBits (K + 1) (K + 1) = fixBits 1 1 := by
          simp [leftTagBits, Computational.Proofs.WordRAM.Native.DesI.fixBits_one_one]
        obtain ⟨gF, hF0⟩ := rdFixOK (spec := spec) (w := w) (M := M) (p := p) 1 1 o hw1
          (by decide : 1 < 2 ^ 1) hFix
        have hFT := DetBT.of_detB_blockTouched hF0
          (rdFix_blockTouched (spec := spec) (w := w) (M := M) (p := p) 1 1 o hw1
            (by decide : 1 < 2 ^ 1) hFix)
        rw [rdFix_length, ← hbits] at hFT
        have hF : DetBT (spec := spec) w M p o 16
            (RdPre w (leftTagBits (K + 1) (K + 1))) gF
            (fun c c' => RdPre w (leftTagBits (K + 1) (K + 1)) c ∧
              RdPost (leftTagBits (K + 1) (K + 1)) 1 c c') 24
            (fun c => c.data.regs rC + (c.data.regs rSB +
              (leftTagBits (K + 1) (K + 1)).length) / w + 1) :=
          hFT.mono (fun _ h => h) (fun _ _ h hq => ⟨h, hq⟩)
            (fun _ _ _ => by rw [hbits]) le_rfl
        have hEb := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.const rD (K + 1)] _
          (Pre := fun _ => True) (B := fun _ => 0) hE
          (fun _ _ => by simp [SafeAll, Safe, show Fits w (K + 1) from hK])
          (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
        have hBranch := detBT_ite_false (.eq rN rZ) (lt := rdLeftTagLen K)
          (Pre := fun c1 => c1.data.regs rN = 1 ∧ c1.data.regs rZ = 0)
          (B := fun _ => 0) hbr hj hEb
          (fun c1 _ ⟨hN1, hZ0⟩ => by simp [condHolds, hN1, hZ0])
          (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
        have hAll := detBT_seq hF hBranch
          (fun c _ hpre ⟨_, hq⟩ =>
            ⟨hq.1, (hq.2.2.2 rZ (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide)).trans hpre.zero⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => Nat.zero_le _)
        exact (DetBT.len_eq hAll (by simp [rdLeftTagLen])).toBlockTouched
      · have hidxK : idx ≤ K := by omega
        have hbits : leftTagBits (K + 1) idx = fixBits 1 0 ++ leftTagBits K idx := by
          simp [leftTagBits, heq, Computational.Proofs.WordRAM.Native.DesI.fixBits_one_zero]
        obtain ⟨gF, hF0⟩ := rdFixOK (spec := spec) (w := w) (M := M) (p := p) 1 0 o hw1
          (by decide : 0 < 2 ^ 1) hFix
        have hFT := DetBT.of_detB_blockTouched hF0
          (rdFix_blockTouched (spec := spec) (w := w) (M := M) (p := p) 1 0 o hw1
            (by decide : 0 < 2 ^ 1) hFix)
        rw [rdFix_length] at hFT
        have hF : DetBT (spec := spec) w M p o 16
            (RdPre w (leftTagBits (K + 1) idx)) gF
            (fun c c' => RdPre w (leftTagBits (K + 1) idx) c ∧
              RdPost (fixBits 1 0) 0 c c') 24
            (fun c => c.data.regs rC + (c.data.regs rSB +
              (leftTagBits (K + 1) idx).length) / w + 1) :=
          hFT.mono
            (fun _ h => by
              have h' : RdPre w (fixBits 1 0 ++ leftTagBits K idx) _ := hbits ▸ h
              exact ⟨h'.wpos, h'.one, h'.zero, h'.wr, (bitsAt_append.mp h'.bits).1,
                fits_mono h'.fit (by simp only [List.length_append]; omega)⟩)
            (fun _ _ h hq => ⟨h, hq⟩)
            (fun c _ _ => by
              have hd : (c.data.regs rSB + (fixBits 1 0).length) / w ≤
                  (c.data.regs rSB + (leftTagBits (K + 1) idx).length) / w :=
                Nat.div_le_div_right (by rw [hbits, List.length_append]; omega)
              omega)
            le_rfl
        obtain ⟨gK, hK0⟩ := rdLeftTag_ok (spec := spec) (w := w) M p K idx (o + 16 + 1 + 2)
          (lt_of_le_of_lt (Nat.le_succ K) hK) hidxK hT
        have hKT := DetBT.of_detB_blockTouched hK0
          (rdLeftTag_blockTouched (spec := spec) M p K idx (o + 16 + 1 + 2)
            (lt_of_le_of_lt (Nat.le_succ K) hK) hidxK hT)
        have hBranch := detBT_ite_true (.eq rN rZ) (le := 1)
          (Pre := fun c1 => c1.data.regs rN = 0 ∧ c1.data.regs rZ = 0 ∧
            RdPre w (leftTagBits K idx) c1)
          (B := fun c1 => c1.data.regs rC + (c1.data.regs rSB + (leftTagBits K idx).length) / w + 1)
          hbr hj hKT
          (fun c1 _ ⟨hN0, hZ0, _⟩ => by simp [condHolds, hN0, hZ0])
          (fun _ _ ⟨_, _, hP⟩ =>
            ⟨hP.wpos, hP.one, hP.zero, hP.wr, hP.bits, hP.fit⟩)
          (fun _ _ _ => le_rfl)
        have hAll := detBT_seq hF hBranch
          (fun c _ hpre ⟨_, hq⟩ => by
            obtain ⟨hN0, hSB, hM, hR⟩ := hq
            have h1 := hR rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            have hz := hR rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            have hwr := hR rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            have hC := hR rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            have hpre' : RdPre w (fixBits 1 0 ++ leftTagBits K idx) c := hbits ▸ hpre
            refine ⟨hN0, hz.trans hpre.zero,
              ⟨hpre.wpos, h1.trans hpre.one, hz.trans hpre.zero, hwr.trans hpre.wr, ?_, ?_⟩⟩
            · rw [hM, hC, hSB]
              exact (bitsAt_append.mp hpre'.bits).2
            · rw [hC, hSB]
              have hf := hpre'.fit
              simp only [List.length_append] at hf
              exact fits_mono hf (by omega))
          (fun _ _ _ => Nat.le_refl _)
          (fun c _ _ ⟨_, _, hSB, _, hR⟩ => by
            have hC := hR rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            rw [hC, hSB, hbits, List.length_append,
              show c.data.regs rSB + (fixBits 1 0).length + (leftTagBits K idx).length =
                c.data.regs rSB + ((fixBits 1 0).length + (leftTagBits K idx).length) by omega])
        exact (DetBT.len_eq hAll (by simp [rdLeftTagLen])).toBlockTouched

/-- **`ndesLeftTagCode` meets `BlockTouched`** strictly below `c.data.regs regHp + (ntag ...).alloc v`. -/
theorem ndesLeftTag_blockTouched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) (enc : (b : S.Base) → S.den b → List Bool)
    (M : RAMMacros) (p : RAMProgram numRegs)
    {t : Ty S} (T : TagLay t) (hT : TagW w T) (hdep : TagLay.depth T < 2 ^ w)
    (o : ℕ) (v : t.denote) (hl : TagOK enc T v) (hv : ValFitsW w enc t v)
    (hc : BlockAt p o (ndesLeftTagCode enc hw T hT o)) :
    let B := ntag w enc hw T hT
    let bs := leftTagBits (TagLay.depth T) (T.idx v) ++ tagPay enc T v
    BlockTouched (spec := spec) w M p o (ndesLeftTagLen enc hw T hT)
      (NDesPre w bs (B.alloc v))
      (fun c => c.data.regs regHp + B.alloc v) := by
  set B := ntag w enc hw T hT
  set pfx := leftTagBits (TagLay.depth T) (T.idx v)
  obtain ⟨hRd, hBc⟩ := blockAt_app hc (rdLeftTag_length (TagLay.depth T) o)
  have hBt : NTagIT B := ntag_t w enc hw T hT
  obtain ⟨gB, hBd⟩ := hBt.detBT (spec := spec) M p (o + rdLeftTagLen (TagLay.depth T)) v hl hv hBc
  have hidxLe : T.idx v ≤ TagLay.depth T := idx_le_depth T v
  have hidxFits : Fits w (T.idx v) := lt_of_le_of_lt hidxLe hdep
  obtain ⟨gL, hL0⟩ := rdLeftTag_ok (spec := spec) (w := w) M p (TagLay.depth T) (T.idx v) o
    hdep hidxLe hRd
  have hLT := DetBT.of_detB_blockTouched hL0
    (rdLeftTag_blockTouched (spec := spec) M p (TagLay.depth T) (T.idx v) o hdep hidxLe hRd)
  have hL := hLT.mono
    (Pre' := NDesPre w (pfx ++ tagPay enc T v) (B.alloc v))
    (Q' := fun c c' => NDesPre w (pfx ++ tagPay enc T v) (B.alloc v) c ∧
      LeftTagPost pfx (T.idx v) c c')
    (B' := fun c => c.data.regs regHp + B.alloc v)
    (fun _ h => rdPre_prefix h)
    (fun c _ h hq => ⟨h, hq⟩)
    (fun c _ h => by
      have hsR := h.sR
      have hRhp := h.Rhp
      have hdiv : (c.data.regs rSB + (leftTagBits (TagLay.depth T) (T.idx v)).length) / w ≤
          (c.data.regs rSB + (pfx ++ tagPay enc T v).length) / w :=
        Nat.div_le_div_right (by dsimp only [pfx]; simp)
      omega)
    le_rfl
  have hAll := detBT_seq hL hBd
    (fun c _ _ ⟨hpre, r2D, r2SB, m2, r2o⟩ => by
      obtain ⟨hw0, h1, hz, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre
      simp only [List.length_append] at hsR hfitS hfitH
      refine ⟨⟨hw0, by rw [r2o rONE (by decide)]; exact h1,
        by rw [r2o rZ (by decide)]; exact hz,
        by rw [r2o rWR (by decide)]; exact hwr, ?_, ?_, ?_, ?_, ?_⟩, r2D, hidxFits⟩
      · rw [m2, r2o rC (by decide), r2SB]
        exact (bitsAt_append.mp hbits).2
      · rw [r2o rC (by decide), r2SB, r2o rR (by decide)]
        rw [show c.data.regs rSB + pfx.length + (tagPay enc T v).length =
          c.data.regs rSB + (pfx.length + (tagPay enc T v).length) by omega]
        exact hsR
      · rw [r2o rR (by decide), r2o regHp (by decide)]; exact hRhp
      · rw [r2o rC (by decide), r2SB]; exact fits_mono hfitS (by omega)
      · rw [r2o regHp (by decide)]; exact fits_mono hfitH (by omega))
    (fun _ _ _ => le_rfl)
    (fun _ _ _ ⟨_, _, _, _, r2o⟩ => by rw [r2o regHp (by decide)])
  exact hAll.toBlockTouched

/-! ### 3b.2 Tight `phaseDesAssoc6Code_desOKT65`, `fig8SmDFCodecCode` / `dynFig8SmDFCodecCode`, & `sessPhaseCodecCode` Scalar Helpers -/

theorem assoc6Val_eq_s34 {α0 α1 α2 α3 α4 α5 : Type}
    (x : (((((α0 ⊕ α1) ⊕ α2) ⊕ α3) ⊕ α4) ⊕ α5)) :
    assocSumVal (assocSumVal (assocSumVal (assocSumVal x))) = assoc6Val x := by
  rcases x with ((((q0 | q1) | q2) | q3) | q4) | q5 <;> rfl

/-- Tight `DesOKT` for `phaseDesAssoc6Code` on list-free `sumL6`. -/
theorem phaseDesAssoc6Code_desOKT65 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (Q0 Q1 Q2 Q3 Q4 Q5 : Ty (atomicSig ℓ Pt))
    (ha : adm ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) = true)
    (hnl : tyNoList (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (In : List Bool → (sumR6 Q0 Q1 Q2 Q3 Q4 Q5).denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ vL : (sumL6 Q0 Q1 Q2 Q3 Q4 Q5).denote,
      assoc6Val vL = vR ∧
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)) vL ∧
      ValFitsW w (aEnc ℓ Pt) (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) vL ∧
      4 + ndesTD65 (sLayPt ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)) w bs.length + 104 ≤ T)
    (hT3 : 3 ≤ T)
    (hc : BlockAt p o (phaseDesAssoc6Code w hw Q0 Q1 Q2 Q3 Q4 Q5 (adm_noTbl _ ha) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      (phaseDesAssoc6Len w hw Q0 Q1 Q2 Q3 Q4 Q5 (adm_noTbl _ ha)) hb T
      (sumR6 Q0 Q1 Q2 Q3 Q4 Q5) In := by
  let lD := sLayPtDesLen w hw (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)
  obtain ⟨hpro, hrest1⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  change BlockAt p (o + 3) _ at hrest1
  obtain ⟨h0, hrest2⟩ := blockAt_app hrest1 (rfl : ([RAMInstr.const regQ 0]).length = 1)
  change BlockAt p (o + 4) _ at hrest2
  obtain ⟨hdes, haAll⟩ := blockAt_app hrest2
    (sLayPtDesCode_length w hw (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha) (o + 4))
  obtain ⟨ha1, ha234⟩ := blockAt_app haAll (assocSumCode_length _)
  obtain ⟨ha2, ha34⟩ := blockAt_app ha234 (assocSumCode_length _)
  obtain ⟨ha3, ha4⟩ := blockAt_app ha34 (assocSumCode_length _)
  have hF0 := desFOKT_of_constZero_desFOKNT (spec := spec) hw h0
    (sLayPt_desFOKNT_st65 (spec := spec) hw hPt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) ha hnl M p (o + 4) hb
      hdes)
    (by decide)
  let In0 : List Bool → (sumL6 Q0 Q1 Q2 Q3 Q4 Q5).denote → Prop :=
    fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) v
  let In1 : List Bool → _ → Prop := fun bs v1 => ∃ v0, In0 bs v0 ∧ assocSumVal v0 = v1
  let In2 : List Bool → _ → Prop := fun bs v2 => ∃ v1, In1 bs v1 ∧ assocSumVal v1 = v2
  let In3 : List Bool → _ → Prop := fun bs v3 => ∃ v2, In2 bs v2 ∧ assocSumVal v2 = v3
  have hF1 := desFOKT_assocSum (spec := spec) hw (In' := In1) (by omega) rfl hF0 ha1
    (fun _ _ ⟨v0, h0, he⟩ => ⟨v0, h0, (spk_assocSumVal_eq v0).trans he⟩)
  have hF2 := desFOKT_assocSum (spec := spec) hw (In' := In2) (by omega) rfl hF1 ha2
    (fun _ _ ⟨v1, h1, he⟩ => ⟨v1, h1, (spk_assocSumVal_eq v1).trans he⟩)
  have hF3 := desFOKT_assocSum (spec := spec) hw (In' := In3) (by omega) rfl hF2 ha3
    (fun _ _ ⟨v2, h2, he⟩ => ⟨v2, h2, (spk_assocSumVal_eq v2).trans he⟩)
  have hF4 := desFOKT_assocSum (spec := spec) hw (len' := 1 + lD + 104) (In' := In)
    (by omega) (by omega) hF3 ha4
    (fun bs vR hvR => by
      obtain ⟨vL, hEq, hbs, hvf, -⟩ := hIn bs vR hvR
      refine ⟨assocSumVal (assocSumVal (assocSumVal vL)),
        ⟨assocSumVal (assocSumVal vL), ⟨assocSumVal vL, ⟨vL, ⟨hbs, hvf⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [spk_assocSumVal_eq, assoc6Val_eq_s34, hEq])
  have hOut := desOKT_of_desFOKT (spec := spec) (T := T) hpro hF4 rfl hT3
    (fun bs vR hvR => by
      obtain ⟨_, -, -, -, hT⟩ := hIn bs vR hvR
      omega)
  simpa only [phaseDesAssoc6Len, show 3 + (1 + lD + 104) = 4 + lD + 104 by omega] using hOut

/-- **Tight `67`-slope `DesOKT` for `(fig8SmCodecDF ℓ Pt).Q` on `fig8SmDFCodecCode`.** -/
theorem fig8SmDFCodecCode_step_desOKT65 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb tD tS : Nat) (Q_in : (Fig8DFG Pt ℓ).Domain → Prop)
    (hQ : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      Fits w (BitCodec.encode t).length ∧
      67 * (BitCodec.encode t).length + w + 2124 ≤ tD)
    (htD3 : 3 ≤ tD)
    (hc : BlockAt p o ((fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).des
      (fig8SmCodecDF ℓ Pt).Q o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).desLen (fig8SmCodecDF ℓ Pt).Q) hb tD
      (fig8SmCodecDF ℓ Pt).Q
      (fun bs vR => ∃ t : (Fig8DFG Pt ℓ).Domain,
        Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodecDF ℓ Pt).qenc t) :=
  phaseDesAssoc6Code_desOKT65 (spec := spec) hw hPt _ _ _ _ _ _ fig8SmDFQL_adm rfl M p o hb
    tD _
    (fun bs _ ⟨t, hqt, hbs, hvR⟩ => by
      obtain ⟨hnf, hfit, htBound⟩ := hQ t hqt
      have hlay := (fig8SmDFQL_layEnc (ℓ := ℓ) (Pt := Pt) t).symm
      have hC := fig8SmDFQL_layConst65_le (ℓ := ℓ) (Pt := Pt)
      refine ⟨fig8SmDFQLOfQ t, hvR ▸ assoc6Val_fig8SmDFQLOfQ t, hbs.trans hlay, ?_, ?_⟩
      · exact valFitsW_of_natLeavesFit_and_len (fig8SmDFQL ℓ Pt) (adm_noTbl _ fig8SmDFQL_adm)
          (fig8SmDFQLOfQ t) (natLeavesFit_fig8SmDFQLOfQ t hnf) (by rwa [← hlay])
      · dsimp only [ndesTD65]
        dsimp only [fig8SmDFQL] at hC
        rw [hbs]
        omega)
    htD3 hc

theorem boolPhaseDesOKT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : ℕ} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : ℕ) (hT : w + 72 ≤ T)
    (hc : BlockAt p o (boolPhaseDesCode ℓ Pt w hw o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o (boolPhaseDesLen ℓ Pt w hw) HB T .bool
      (fun bs b => bs = [b]) := by
  have h0 := phaseDesCode_bool_desOKT (spec := spec) hw hPt M p o HB T hT hc
  have hLen : boolPhaseDesLen ℓ Pt w hw = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .bool trivial := by
    simp [boolPhaseDesLen, Computational.Proofs.WordRAM.Session.SpkExtCode.sLayPtPhaseDesLen,
      phaseDesLen]; omega
  rw [hLen]
  exact h0

theorem heapSumIdx_blockTouched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : ℕ}
    (enc : (b : S.Base) → S.den b → List Bool) (M : RAMMacros) (p : RAMProgram numRegs) :
    ∀ {t : Ty S} (T : TagLay t) (hb hp : ℕ) (v : t.denote) (o : ℕ),
      Fits w hp → TagLay.depth T < 2 ^ w → BlockAt p o (heapSumIdx (TagLay.depth T) o) →
      BlockTouched (spec := spec) w M p o (heapSumIdxLen (TagLay.depth T))
        (fun c => c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧
          Repr w enc hb hp c.data.mem t v (c.data.regs rI))
        (fun _ => hp)
  | _, .one _, _, _, _, o, _, _, hc =>
      simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) [.copy rD rZ] hc rfl
        (fun _ _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  | .sum t₁ t₂, .cons L T', hb, hp, v, o, hfHp, hdep, hc => by
      have hLd : BlockAt p o [.load rT rI] :=
        (blockAt_app (b₁ := [.load rT rI]) hc rfl).1
      have hIte : BlockAt p (o + 1)
          (iteC (.eq rT rZ) (o + 1)
            (fun o' => [.bin .add rI rI rONE, .load rI rI] ++
              (heapSumIdx (TagLay.depth T') (o' + 2) ++ [.bin .add rD rD rONE]))
            (fun _ => [.copy rD rZ])) :=
        (blockAt_app (b₁ := [.load rT rI]) hc rfl).2
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hIte
      have hEl : ([RAMInstr.bin .add rI rI rONE, .load rI rI] ++
          (heapSumIdx (TagLay.depth T') (o + 1 + 1 + 2) ++ [RAMInstr.bin .add rD rD rONE])).length =
          2 + (heapSumIdxLen (TagLay.depth T') + 1) := by
        simp [heapSumIdx_length]; omega
      have hTl : ([RAMInstr.copy rD rZ] : List (RAMInstr numRegs)).length = 1 := rfl
      simp only [hEl, hTl] at hbr hj hT
      cases v with
      | inl a =>
          have hLoad := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
            [.load rT rI] o
            (Pre := fun c => c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧
              Repr w enc hb hp c.data.mem (.sum t₁ t₂) (.inl a) (c.data.regs rI))
            (B := fun _ => hp) hLd
            (fun _ _ => by simp [SafeAll, Safe])
            (fun c ⟨_, _, _, _, hle, _⟩ => by
              have hlt : c.data.regs rI < hp := by omega
              simpa [InstrsTouchedBelow, InstrTouchedBelow] using hlt)
          have hTb := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
            [.copy rD rZ] (o + 1 + (2 + (heapSumIdxLen (TagLay.depth T') + 1)) + 2)
            (Pre := fun _ => True) (B := fun _ => hp) hT
            (fun _ _ => by simp [SafeAll, Safe])
            (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
          have hBr := detBT_ite_true (.eq rT rZ)
            (Pre := fun c1 => c1.data.regs rT = 0 ∧ c1.data.regs rZ = 0)
            (B := fun _ => hp) hbr hj hTb
            (fun c1 _ ⟨hT0, hZ0⟩ => by simp [condHolds, hT0, hZ0])
            (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
          have hAll := detBT_seq hLoad hBr
            (fun c _ ⟨_, hz, _, _, _, hm0, _⟩ rfl =>
              ⟨by simp [execs, exec, set_regs, hm0],
               by simp [execs, exec, set_regs, show rZ ≠ rT by decide, hz]⟩)
            (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
          exact (DetBT.len_eq hAll (by simp [TagLay.depth, heapSumIdxLen])).toBlockTouched
      | inr b =>
          have hLoad := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
            [.load rT rI] o
            (Pre := fun c => c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧
              Repr w enc hb hp c.data.mem (.sum t₁ t₂) (.inr b) (c.data.regs rI))
            (B := fun _ => hp) hLd
            (fun _ _ => by simp [SafeAll, Safe])
            (fun c ⟨_, _, _, _, hle, _⟩ => by
              have hlt : c.data.regs rI < hp := by omega
              simpa [InstrsTouchedBelow, InstrTouchedBelow] using hlt)
          obtain ⟨hStep, hRest⟩ := blockAt_app
            (b₁ := [.bin .add rI rI rONE, .load rI rI]) hE rfl
          obtain ⟨hMid, hInc⟩ := blockAt_app hRest (heapSumIdx_length (TagLay.depth T') _)
          obtain ⟨gM0, hM0⟩ := heapSumIdx_ok (spec := spec) enc M p T' hb hp b _ hfHp
            (by simp only [TagLay.depth] at hdep; omega) hMid
          have hM := DetBT.of_detB_blockTouched hM0
            (heapSumIdx_blockTouched (spec := spec) enc M p T' hb hp b _ hfHp
              (by simp only [TagLay.depth] at hdep; omega) hMid)
          have hStepB := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
            [.bin .add rI rI rONE, .load rI rI] (o + 1 + 1)
            (Pre := fun c1 => c1.data.regs rONE = 1 ∧ c1.data.regs rZ = 0 ∧
              c1.data.regs rI + 2 ≤ hp ∧
              Repr w enc hb hp c1.data.mem t₂ b (c1.data.mem (c1.data.regs rI + 1)))
            (B := fun _ => hp) hStep
            (fun c1 ⟨h1, _, hle, _⟩ => by
              have hf1 : Fits w (c1.data.regs rI + 1) := fits_mono hfHp (by omega)
              simp [SafeAll, Safe, RAMBinOp.eval, h1, hf1])
            (fun c1 ⟨h1, _, hle, _⟩ => by
              have hlt1 : c1.data.regs rI + 1 < hp := by omega
              simpa [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, h1]
                using hlt1)) (rfl : _ = 2)).mono
            (Q' := fun _ c2 => c2.data.regs rONE = 1 ∧ c2.data.regs rZ = 0 ∧
              Repr w enc hb hp c2.data.mem t₂ b (c2.data.regs rI))
            (t' := 2)
            (fun _ h => h)
            (fun c1 _ ⟨h1, hz, _, hRb⟩ _ =>
              ⟨by simp [execs, exec, set_regs, show rONE ≠ rI by decide, h1],
               by simp [execs, exec, set_regs, show rZ ≠ rI by decide, hz],
               by simpa [execs, exec, set_regs, RAMBinOp.eval, h1] using hRb⟩)
            (fun _ _ _ => le_rfl) (by decide)
          have hInc' : BlockAt p (o + 1 + 1 + (2 + heapSumIdxLen (TagLay.depth T')))
              [.bin .add rD rD rONE] := by
            have heq : o + 1 + 1 + ([RAMInstr.bin .add rI rI rONE, .load rI rI] :
                List (RAMInstr numRegs)).length + heapSumIdxLen (TagLay.depth T') =
              o + 1 + 1 + (2 + heapSumIdxLen (TagLay.depth T')) := by simp; omega
            exact heq ▸ hInc
          have hIncB := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
            [.bin .add rD rD rONE] (o + 1 + 1 + (2 + heapSumIdxLen (TagLay.depth T')))
            (Pre := fun c3 => c3.data.regs rONE = 1 ∧ c3.data.regs rD = T'.idx b)
            (B := fun _ => hp) hInc'
            (fun c3 ⟨h1, hD⟩ => by
              have hle : T'.idx b + 1 ≤ TagLay.depth (TagLay.cons L T') := by
                have := idx_le_depth T' b; simp only [TagLay.depth]; omega
              have hf1 : Fits w (T'.idx b + 1) := fits_mono hdep hle
              simp [SafeAll, Safe, RAMBinOp.eval, h1, hD, hf1])
            (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
          have hSM := detBT_seq hStepB hM (fun _ _ _ h => h)
            (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
          have hSMI := detBT_seq hSM hIncB
            (fun c1 _ ⟨h1, _, _, _⟩ ⟨⟨h1', _, _⟩, hD, _, hR⟩ =>
              ⟨(hR rONE (by decide) (by decide) (by decide)).trans h1', hD⟩)
            (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
          have hEall := DetBT.len_eq hSMI (by omega : 2 + heapSumIdxLen (TagLay.depth T') + 1 =
            2 + (heapSumIdxLen (TagLay.depth T') + 1))
          have hBr := detBT_ite_false (.eq rT rZ) (lt := 1)
            (Pre := fun c1 => c1.data.regs rT = 1 ∧ c1.data.regs rONE = 1 ∧
              c1.data.regs rZ = 0 ∧ c1.data.regs rI + 2 ≤ hp ∧
              Repr w enc hb hp c1.data.mem t₂ b (c1.data.mem (c1.data.regs rI + 1)))
            (B := fun _ => hp) hbr hj hEall
            (fun c1 _ ⟨hT1, _, hZ0, _, _⟩ => by simp [condHolds, hT1, hZ0])
            (fun _ _ ⟨_, h1, hz, hle, hRb⟩ => ⟨h1, hz, hle, hRb⟩)
            (fun _ _ _ => le_rfl)
          have hAll := detBT_seq hLoad hBr
            (fun c _ ⟨h1, hz, _, _, hle, hm1, hRb⟩ rfl =>
              ⟨by simp [execs, exec, set_regs, hm1],
               by simp [execs, exec, set_regs, show rONE ≠ rT by decide, h1],
               by simp [execs, exec, set_regs, show rZ ≠ rT by decide, hz],
               by simpa [execs, exec, set_regs, show rI ≠ rT by decide] using hle,
               by simpa [execs, exec, set_regs, show rI ≠ rT by decide] using hRb⟩)
            (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
          exact (DetBT.len_eq hAll (by simp [TagLay.depth, heapSumIdxLen])).toBlockTouched

private theorem arm_proj_serNat_BT {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs}
    (proj : List (RAMInstr numRegs)) (_hProjSimple : isSimpleAll proj = true)
    (t_arm : Ty (atomicSig ℓ Pt)) (hf : tyFlat t_arm = true)
    (v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote) (v_arm : t_arm.denote)
    (o HB Hmax tS tArm : ℕ)
    (hpt : 2 * (5 + (48 * ((t_arm.bitCodec (tyFlat_noTbl t_arm hf)).encode v_arm).length +
      flatTimeConst t_arm []) + 5) ≤ tArm)
    (hArmLe : proj.length + tArm / 2 ≤ tS / 2)
    (hSafe : ∀ c, SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v
        (fun d => d.data.regs rONE = 1) c →
      SafeAll w proj c ∧
      InstrsTouchedBelow (c.data.regs regHp) proj c ∧
      Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem t_arm v_arm
        ((execs proj c).data.regs regX) ∧
      (execs proj c).data.mem = c.data.mem ∧
      (∀ i, i ≠ regX → (execs proj c).data.regs i = c.data.regs i))
    (hc : BlockAt p o
      (proj ++ nwSerCode (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t_arm hf [])
        regX (o + proj.length))) :
    ∃ g, DetBT (spec := spec) w M p o
      (proj.length + (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t_arm hf []).len + 5))
      (SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1))
      g
      (fun c c' =>
        SerNatPost w (tS / 2)
          (fun bs _ => bs = (t_arm.bitCodec (tyFlat_noTbl t_arm hf)).encode v_arm) v c c' ∧
        c'.data.regs regOut = c.data.regs regOut)
      (proj.length + tArm / 2)
      (fun c => c.data.regs regHp + tS) := by
  obtain ⟨hP, hS⟩ := blockAt_app hc rfl
  let S_arm := flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t_arm hf []
  have hFOKT := nwSer_serFOKT (spec := spec) hw regLen_ge13 S_arm
    (sessFlatSer_t regLen_ge13 t_arm hf []) M p (o + proj.length) HB regX hS
  obtain ⟨gS, hgS⟩ := hFOKT.1 v_arm
  have ht0 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t_arm hf [] v_arm
  rw [flatSer_bits regLen_ge13 t_arm hf [] v_arm] at ht0
  have htB : 5 + S_arm.time v_arm + 5 ≤ tArm / 2 := by dsimp only [S_arm]; omega
  have htB_tS : 2 * (5 + S_arm.time v_arm + 5) ≤ tS := by omega
  have hS_detB : DetB (spec := spec) w M p (o + proj.length) (5 + S_arm.len + 5)
      (SerNatPre w (aEnc ℓ Pt) HB Hmax tS t_arm v_arm (fun _ => True))
      gS
      (fun d d' =>
        SerNatPost w (tS / 2)
          (fun bs _ => bs = (t_arm.bitCodec (tyFlat_noTbl t_arm hf)).encode v_arm) v d d' ∧
        d'.data.regs regOut = d.data.regs regOut)
      (tArm / 2) := by
    refine det_of (hgS.mono ?_ ?_ htB)
    · rintro d ⟨hpc, hR, -, hC, -, hHmax, hFit, -⟩
      exact ⟨hpc, by rw [sEnc_eq_aEnc ℓ Pt]; exact hR, by omega,
        fits_mono hFit (by dsimp only; omega)⟩
    · rintro d d' ⟨_, -, hOut, hC, -, hHmax, hFit, -⟩
        ⟨hpc', ws, ⟨hws, hlen⟩, hwlen, hmem, _, hHp, _, hK⟩
      have hKOut := hK regOut (regLen_eq_regQ ▸ serKeepN_regOut_regQ)
      have hKFp := hK regFp (regLen_eq_regQ ▸ serKeepN_regFp_regQ)
      have hKSt := hK regSt (regLen_eq_regQ ▸ serKeepN_regSt_regQ)
      subst hws
      have hpkLen := packBits_length hw (S_arm.bits v_arm)
      dsimp only at hwlen
      rw [hpkLen] at hwlen
      refine ⟨hpc', ⟨?_, ?_, ?_, hHp, hKFp, hKSt, fun a ha => ?_⟩, hKOut⟩
      · simp only [haltOut]
        rw [hmem, hKOut, hOut, hC, hlen,
          unpackWords_writeWords_packBits hw d.data.mem (d.data.regs regHp),
          flatSer_bits regLen_ge13 t_arm hf [] v_arm]
      · rw [hKOut, hOut, hlen]
        exact fits_mono hFit (by omega)
      · rw [hlen]; omega
      · rw [hmem, hC, writeWords_below d.data.mem _ _ ha]
  have hS_tch : BlockTouched (spec := spec) w M p (o + proj.length) (5 + S_arm.len + 5)
      (SerNatPre w (aEnc ℓ Pt) HB Hmax tS t_arm v_arm (fun _ => True))
      (fun d => d.data.regs regHp + tS) := by
    refine (hFOKT.2 v_arm).mono ?_ ?_
    · rintro d _ ⟨hR, -, hC, -, hHmax, hFit, -⟩
      exact ⟨by rw [sEnc_eq_aEnc ℓ Pt]; exact hR, by omega,
        fits_mono hFit (by dsimp only; omega)⟩
    · rintro d _ ⟨-, -, hC, -, -, -, -⟩
      dsimp only; rw [hC]; omega
  have hSdet := DetBT.of_detB_blockTouched hS_detB hS_tch
  have hPdet := (detBT_straight (spec := spec) (w := w) (M := M) (p := p) proj o
    (Pre := SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v (fun d => d.data.regs rONE = 1))
    (B := fun c => c.data.regs regHp + tS) hP
    (fun c hc' => (hSafe c hc').1)
    (fun c hc' => InstrsTouchedBelow.mono (hSafe c hc').2.1 (Nat.le_add_right _ _))).mono
    (Q' := fun c c' => SerNatPre w (aEnc ℓ Pt) HB Hmax tS (smRT GhostStT) v
        (fun d => d.data.regs rONE = 1) c ∧
      Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem t_arm v_arm (c'.data.regs regX) ∧
      c'.data.mem = c.data.mem ∧
      (∀ i, i ≠ regX → c'.data.regs i = c.data.regs i))
    (fun _ h => h)
    (fun c _ hc' _ => by
      obtain ⟨_, _, hR, hm, hr⟩ := hSafe c hc'
      refine ⟨hc', ?_, hm, hr⟩
      rw [hr regHp (by decide), hm]
      exact hR)
    (fun _ _ _ => le_rfl) le_rfl
  have hSeq := detBT_seq hPdet hSdet
    (fun c _ _ ⟨⟨_, hOut, hC, hHB, hHm, hFit, _⟩, hR, _, hr⟩ =>
      ⟨hR, by rw [hr regOut (by decide), hr regHp (by decide)]; exact hOut,
       by rw [hr regC (by decide), hr regHp (by decide)]; exact hC,
       by rw [hr regHp (by decide)]; exact hHB,
       by rw [hr regHp (by decide)]; exact hHm,
       hFit, trivial⟩)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ ⟨_, _, _, hr⟩ => by rw [hr regHp (by decide)])
  refine ⟨_, hSeq.mono (fun _ h => h) ?_ (fun _ _ _ => le_rfl) le_rfl⟩
  rintro c - _ ⟨⟨_, _, hm1, hr1⟩, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hOutEq⟩
  refine ⟨⟨h1, h2, h3,
    h4.trans (hr1 regHp (by decide)),
    h5.trans (hr1 regFp (by decide)),
    h6.trans (hr1 regSt (by decide)),
    fun a ha => ?_⟩, hOutEq.trans (hr1 regOut (by decide))⟩
  rw [h7 a (by rw [hr1 regHp (by decide)]; exact ha), hm1]

/-- **Unified `SerNatOKPT` for `smRTSerCode`**, parameterized over BOTH the serializer heap base
`HB_ser` (`HB` in `DesSerOKG`, `0` in `nativeRC_handle_touched_lt`) AND the frame query heap base
`HB_q` (`FB + 1 < HB_q`). -/
theorem smRT_serNatOKPT_gen {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw3 : 3 ≤ w) {M : RAMMacros} {p : RAMProgram numRegs}
    (FB o HB_ser HB_q Hmax tS : ℕ) (hFB : FB + 1 < HB_q)
    (q : (SessG ℓ).Domain)
    (hc : BlockAt p o (smRTSerCode ℓ Pt w FB o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o (smRTSerLen ℓ Pt w) HB_ser Hmax tS
      (smRT (ℓ := ℓ) (Pt := Pt) GhostStT)
      (smRTFitsTS ℓ Pt tS q)
      (fun c => HB_q ≤ c.data.regs regHp ∧
        Repr w (aEnc ℓ Pt) HB_q (c.data.regs regHp) c.data.mem
          (smQT (ℓ := ℓ) (Pt := Pt)) (smQenc (ℓ := ℓ) (Pt := Pt) q) (c.data.mem (FB + 1)))
      (fun bs v => bs = (OracleRangeCodec.codec (G := SessG ℓ) q).encode
        ((e2eSessionCodec ℓ Pt).rdec q v)) := by
  have hw0 : 0 < w := by omega
  have hf4 : Fits w 4 :=
    lt_of_lt_of_le (by decide : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hw3)
  have hMain : ∀ v, smRTFitsTS ℓ Pt tS q v →
      ∃ g, DetBT (spec := spec) w M p o (smRTSerLen ℓ Pt w)
        (SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v
          (fun c => HB_q ≤ c.data.regs regHp ∧
            Repr w (aEnc ℓ Pt) HB_q (c.data.regs regHp) c.data.mem
              (smQT (ℓ := ℓ) (Pt := Pt)) (smQenc (ℓ := ℓ) (Pt := Pt) q) (c.data.mem (FB + 1))))
        g
        (fun c c' =>
          SerNatPost w (tS / 2)
            (fun bs _ => bs = (OracleRangeCodec.codec (G := SessG ℓ) q).encode
              ((e2eSessionCodec ℓ Pt).rdec q v)) v c c' ∧
          c'.data.regs regOut = c.data.regs regOut)
        (tS / 2)
        (fun c => c.data.regs regHp + tS) := by
    intro v hvT
    have hPreLen : ([RAMInstr.const rZ 0, .const rONE 1, .const rI (FB + 1), .load rI rI] ++
        (heapSumIdx 4 (o + 4) ++ [RAMInstr.const rI 2, .const rT 4])).length = 35 := by
      simp [heapSumIdx_length 4, heapSumIdxLen]
    obtain ⟨hPreBlk, hOuter⟩ := blockAt_app hc hPreLen
    obtain ⟨hInit4, hMidRest⟩ := blockAt_app
      (b₁ := [.const rZ 0, .const rONE 1, .const rI (FB + 1), .load rI rI]) hPreBlk rfl
    obtain ⟨hHeapIdx, hEnd2⟩ := blockAt_app hMidRest (heapSumIdx_length 4 (o + 4))
    let PreQ := SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v
      (fun c => HB_q ≤ c.data.regs regHp ∧
        Repr w (aEnc ℓ Pt) HB_q (c.data.regs regHp) c.data.mem
          (smQT (ℓ := ℓ) (Pt := Pt)) (smQenc (ℓ := ℓ) (Pt := Pt) q) (c.data.mem (FB + 1)))
    have hPreDet : ∃ gPre, DetBT (spec := spec) w M p o 35 PreQ gPre
        (fun c c1 => PreQ c ∧
          c1.data.regs rD = (smQTagLay ℓ Pt).idx (smQenc (ℓ := ℓ) (Pt := Pt) q) ∧
          c1.data.regs rI = 2 ∧ c1.data.regs rT = 4 ∧ c1.data.regs rONE = 1 ∧
          c1.data.mem = c.data.mem ∧
          (∀ i, i ≠ rZ → i ≠ rONE → i ≠ rI → i ≠ rT → i ≠ rD → c1.data.regs i = c.data.regs i))
        31 (fun c => c.data.regs regHp + tS) := by
      refine detBT_point _ _ _ (fun c0 _ hc0 => ?_)
      have ⟨_, _, _, _, hHm0, hFit0, hHBq0, hRq0⟩ := hc0
      have hfHp0 : Fits w (c0.data.regs regHp) := fits_mono hFit0 (by omega)
      have hfFB1 : Fits w (FB + 1) := fits_mono hfHp0 (by omega)
      have hf0 : Fits w 0 := Nat.two_pow_pos w
      have hf1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
      have hf2 : Fits w 2 := fits_mono hf4 (by omega)
      have hI4 := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        [.const rZ 0, .const rONE 1, .const rI (FB + 1), .load rI rI] o
        (Pre := fun c => c = c0) (B := fun _ => c0.data.regs regHp + tS) hInit4
        (fun c e => by subst e; simp [SafeAll, Safe, hf0, hf1, hfFB1])
        (fun c e => by
          subst e
          have hlt : FB + 1 < c.data.regs regHp + tS := by omega
          simpa [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs] using hlt))
        (rfl : _ = 4)).mono
        (Q' := fun c _ => c = c0) (t' := 4)
        (fun _ e => e) (fun _ _ e _ => e) (fun _ _ _ => le_rfl) (by simp)
      obtain ⟨gH, hH0⟩ := heapSumIdx_ok (spec := spec) (aEnc ℓ Pt) M p (smQTagLay ℓ Pt)
        HB_q (c0.data.regs regHp) (smQenc (ℓ := ℓ) (Pt := Pt) q) (o + 4) hfHp0
        (by rw [smQTagLay_depth]; exact hf4) hHeapIdx
      have hHT := DetBT.of_detB_blockTouched hH0
        (heapSumIdx_blockTouched (spec := spec) (aEnc ℓ Pt) M p (smQTagLay ℓ Pt)
          HB_q (c0.data.regs regHp) (smQenc (ℓ := ℓ) (Pt := Pt) q) (o + 4) hfHp0
          (by rw [smQTagLay_depth]; exact hf4) hHeapIdx)
      rw [smQTagLay_depth] at hHT
      have hH := hHT.mono
        (Q' := fun d d' => d'.data.regs rD = (smQTagLay ℓ Pt).idx (smQenc (ℓ := ℓ) (Pt := Pt) q) ∧
          d'.data.mem = d.data.mem ∧
          ∀ i, i ≠ rI → i ≠ rT → i ≠ rD → d'.data.regs i = d.data.regs i)
        (fun _ h => h) (fun _ _ _ hq => hq)
        (fun _ _ _ => Nat.le_add_right (c0.data.regs regHp) tS) le_rfl
      have hE2 := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        [.const rI 2, .const rT 4] (o + 4 + 29) (Pre := fun _ => True)
        (B := fun _ => c0.data.regs regHp + tS) hEnd2
        (fun _ _ => by simp [SafeAll, Safe, hf2, hf4])
        (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 2)).mono
        (Q' := fun _ _ => True) (t' := 2)
        (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (by decide)
      have hIH := detBT_seq hI4 hH
        (fun c _ _ e => by
          subst e
          exact ⟨by simp [execs, exec, set_regs],
            by simp [execs, exec, set_regs],
            by simpa [execs, exec, set_regs] using hRq0⟩)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have hIHE := detBT_seq hIH hE2 (fun _ _ _ _ => trivial)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      refine ⟨_, DetBT.len_eq (hIHE.mono (fun _ h => h) ?_ (fun _ _ _ => le_rfl) (by omega))
        (by simp [heapSumIdxLen])⟩
      rintro c - ec ⟨⟨_, hDH, hmH, hrH⟩, -⟩ -
      refine ⟨ec.symm ▸ hc0,
        by simpa [execs, exec, set_regs, show rD ≠ rI by decide, show rD ≠ rT by decide] using hDH,
        by simp [execs, exec, set_regs],
        by simp [execs, exec, set_regs],
        by
          have h1 := hrH rONE (by decide) (by decide) (by decide)
          simp [execs, exec, set_regs, show rONE ≠ rI by decide, show rONE ≠ rT by decide] at h1 ⊢
          exact h1,
        by simpa [execs, exec] using hmH,
        fun i hz h1 hi ht hd => ?_⟩
      have h := hrH i hi ht hd
      simp [execs, exec, set_regs, hz, h1, hi, ht] at h ⊢
      exact h
    obtain ⟨gPre, hPre⟩ := hPreDet
    set S0 := flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) rfl []
    set S1 := flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt recvResultT) rfl []
    set S2 := flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt GhostStT) rfl []
    set l0 := 1 + (5 + S0.len + 5)
    set l1 := 3 + (5 + S1.len + 5)
    set l2 := 4 + (5 + S2.len + 5)
    obtain ⟨hbr1, hj1, hInner, hArm0⟩ := iteC_parts (p := p) hOuter
    have hInnerLen : (iteC (.lt rD rT) (o + 35 + 1)
        (fun o2 => [.bin .add regX regX rONE, .load regX regX, .bin .add regX regX rONE,
            .load regX regX] ++ nwSerCode S2 regX (o2 + 4))
        (fun o2 => [.bin .add regX regX rONE, .load regX regX, .load regX regX] ++
            nwSerCode S1 regX (o2 + 3))).length = l2 + 2 + l1 := by
      simp [iteC, nwSerCode_length, l1, l2]; omega
    have hArm0Len : ([RAMInstr.load regX regX] ++
        nwSerCode S0 regX (o + 35 + (l2 + 2 + l1) + 2 + 1)).length = l0 := by
      simp [nwSerCode_length, l0]; omega
    simp only [hInnerLen, hArm0Len] at hbr1 hj1 hArm0
    obtain ⟨hbr2, hj2, hArm2, hArm1⟩ := iteC_parts (p := p) hInner
    have hArm2Len : ([RAMInstr.bin .add regX regX rONE, .load regX regX, .bin .add regX regX rONE,
        .load regX regX] ++ nwSerCode S2 regX (o + 35 + 1 + 1 + 4)).length = l2 := by
      simp [nwSerCode_length, l2]; omega
    have hArm1Len : ([RAMInstr.bin .add regX regX rONE, .load regX regX, .load regX regX] ++
        nwSerCode S1 regX (o + 35 + 1 + l2 + 2 + 3)).length = l1 := by
      simp [nwSerCode_length, l1]; omega
    simp only [hArm2Len, hArm1Len] at hbr2 hj2 hArm1
    have hMidPre : ∀ c, PreQ c →
        PreQ c ∧
        (gPre c).data.regs rD = (smQTagLay ℓ Pt).idx (smQenc (ℓ := ℓ) (Pt := Pt) q) ∧
        (gPre c).data.regs rI = 2 ∧ (gPre c).data.regs rT = 4 ∧ (gPre c).data.regs rONE = 1 ∧
        (gPre c).data.mem = c.data.mem ∧
        (∀ i, i ≠ rZ → i ≠ rONE → i ≠ rI → i ≠ rT → i ≠ rD →
          (gPre c).data.regs i = c.data.regs i) →
        SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v
          (fun d => d.data.regs rONE = 1) (gPre c) := by
      intro c _ ⟨⟨hR, hOut, hC, hHB, hHm, hFit, _⟩, _, _, _, h1, hm, hr⟩
      have hHp := hr regHp (by decide) (by decide) (by decide) (by decide) (by decide)
      have hX := hr regX (by decide) (by decide) (by decide) (by decide) (by decide)
      have hO := hr regOut (by decide) (by decide) (by decide) (by decide) (by decide)
      have hC' := hr regC (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨by rwa [hHp, hm, hX], by rwa [hO, hHp], by rwa [hC', hHp],
        by rwa [hHp], by rwa [hHp], hFit, h1⟩
    have hPostTransfer : ∀ {Out : List Bool → (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Prop}
        (c c' : RAMCfg numRegs),
        (gPre c).data.mem = c.data.mem →
        (∀ i, i ≠ rZ → i ≠ rONE → i ≠ rI → i ≠ rT → i ≠ rD →
          (gPre c).data.regs i = c.data.regs i) →
        (SerNatPost w (tS / 2) Out v (gPre c) c' ∧ c'.data.regs regOut = (gPre c).data.regs regOut) →
        (SerNatPost w (tS / 2) Out v c c' ∧ c'.data.regs regOut = c.data.regs regOut) := by
      intro Out c c' hm hr ⟨⟨o1, o2, o3, o4, o5, o6, o7⟩, oOut⟩
      have hHp := hr regHp (by decide) (by decide) (by decide) (by decide) (by decide)
      have hFp := hr regFp (by decide) (by decide) (by decide) (by decide) (by decide)
      have hSt := hr regSt (by decide) (by decide) (by decide) (by decide) (by decide)
      have hOut := hr regOut (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨⟨o1, o2, o3, o4.trans hHp, o5.trans hFp, o6.trans hSt,
        fun a ha => (o7 a (hHp ▸ ha)).trans (congrFun hm a)⟩, oOut.trans hOut⟩
    have hGotoPost : ∀ {Out : List Bool → (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Prop}
        {c c' : RAMCfg numRegs} (pc : ℕ),
        (SerNatPost w (tS / 2) Out v c c' ∧ c'.data.regs regOut = c.data.regs regOut) →
        (SerNatPost w (tS / 2) Out v c (goto c' pc) ∧
          (goto c' pc).data.regs regOut = c.data.regs regOut) := by
      intro Out c c' pc ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hOut⟩
      exact ⟨⟨by simpa [haltOut, goto_data] using h1,
        by simpa [goto_data] using h2, by simpa [goto_data] using h3,
        by simpa [goto_data] using h4, by simpa [goto_data] using h5,
        by simpa [goto_data] using h6, fun a ha => by simpa [goto_data] using h7 a ha⟩,
        by simpa [goto_data] using hOut⟩
    have htS128 : 128 ≤ tS := by unfold smRTFitsTS at hvT; omega
    rcases q with ((((⟨p_tr, m_tr, r_tr⟩ | ⟨p_ch, m0_ch, m1_ch, r_ch⟩) | ⟨p_dl, c_dl⟩) |
        ⟨p_ij, c_ij⟩) | p_cr)
    · have hFc : flatTimeConst (S := atomicSig ℓ Pt) (.opt (B 32)) [] ≤
          smRTFlatConst ℓ Pt := le_max_left _ _
      have htArm : 2 * (5 + (48 * (((Ty.opt (B 32 : Ty (atomicSig ℓ Pt))).bitCodec
          (tyFlat_noTbl _ rfl)).encode v.1).length +
          flatTimeConst (S := atomicSig ℓ Pt) (.opt (B 32)) []) + 5) ≤ tS - 80 := by
        rw [smRT_arm0_encode]
        unfold smRTFitsTS at hvT
        change 2 * (64 + 48 * (BitCodec.encode v.1).length + smRTFlatConst ℓ Pt) ≤ tS at hvT
        omega
      obtain ⟨gA, hA⟩ := arm_proj_serNat_BT (spec := spec) hw0 [.load regX regX] rfl
        (.opt (B 32)) rfl v v.1 _ HB_ser Hmax tS (tS - 80) htArm (by simp; omega)
        (fun c hc' => by
          obtain ⟨⟨_, _, hxLe, hR1, _⟩, _⟩ := hc'
          have hlt : c.data.regs regX < c.data.regs regHp := by omega
          exact ⟨by simp [SafeAll, Safe],
            by simpa [InstrsTouchedBelow, InstrTouchedBelow] using hlt,
            by simpa [execs, exec, set_regs] using hR1, rfl,
            fun i hi => by simp [execs, exec, set_regs, hi]⟩) hArm0
      have hBr := detBT_ite_true (.lt rD rI) (le := l2 + 2 + l1)
        (Pre := fun c1 => c1.data.regs rD = 0 ∧ c1.data.regs rI = 2 ∧
          SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v
            (fun d => d.data.regs rONE = 1) c1)
        (B := fun c1 => c1.data.regs regHp + tS)
        hbr1 hj1 hA
        (fun c1 _ ⟨hD, hI, _⟩ => by simp [condHolds, hD, hI])
        (fun _ _ ⟨_, _, hP⟩ => hP) (fun _ _ _ => le_rfl)
      have hAll := detBT_seq hPre hBr
        (fun c _ _ hq => ⟨hq.2.1, hq.2.2.1, hMidPre c hq.1 hq⟩)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ hq => by
          rw [hq.2.2.2.2.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)])
      refine ⟨_, (DetBT.len_eq hAll (by simp [smRTSerLen, l0, l1, l2, S0, S1, S2])).mono
        (fun _ h => h) ?_ (fun _ _ _ => le_rfl) (by simp; omega)⟩
      rintro c _ _ ⟨⟨_, _, _, _, _, hm, hr⟩, hPost⟩
      rw [smRT_arm0_encode] at hPost
      exact hPostTransfer c _ hm hr hPost
    · have hFc : flatTimeConst (S := atomicSig ℓ Pt) (.opt (B 32)) [] ≤
          smRTFlatConst ℓ Pt := le_max_left _ _
      have htArm : 2 * (5 + (48 * (((Ty.opt (B 32 : Ty (atomicSig ℓ Pt))).bitCodec
          (tyFlat_noTbl _ rfl)).encode v.1).length +
          flatTimeConst (S := atomicSig ℓ Pt) (.opt (B 32)) []) + 5) ≤ tS - 80 := by
        rw [smRT_arm0_encode]
        unfold smRTFitsTS at hvT
        change 2 * (64 + 48 * (BitCodec.encode v.1).length + smRTFlatConst ℓ Pt) ≤ tS at hvT
        omega
      obtain ⟨gA, hA⟩ := arm_proj_serNat_BT (spec := spec) hw0 [.load regX regX] rfl
        (.opt (B 32)) rfl v v.1 _ HB_ser Hmax tS (tS - 80) htArm (by simp; omega)
        (fun c hc' => by
          obtain ⟨⟨_, _, hxLe, hR1, _⟩, _⟩ := hc'
          have hlt : c.data.regs regX < c.data.regs regHp := by omega
          exact ⟨by simp [SafeAll, Safe],
            by simpa [InstrsTouchedBelow, InstrTouchedBelow] using hlt,
            by simpa [execs, exec, set_regs] using hR1, rfl,
            fun i hi => by simp [execs, exec, set_regs, hi]⟩) hArm0
      have hBr := detBT_ite_true (.lt rD rI) (le := l2 + 2 + l1)
        (Pre := fun c1 => c1.data.regs rD = 1 ∧ c1.data.regs rI = 2 ∧
          SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v
            (fun d => d.data.regs rONE = 1) c1)
        (B := fun c1 => c1.data.regs regHp + tS)
        hbr1 hj1 hA
        (fun c1 _ ⟨hD, hI, _⟩ => by simp [condHolds, hD, hI])
        (fun _ _ ⟨_, _, hP⟩ => hP) (fun _ _ _ => le_rfl)
      have hAll := detBT_seq hPre hBr
        (fun c _ _ hq => ⟨hq.2.1, hq.2.2.1, hMidPre c hq.1 hq⟩)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ hq => by
          rw [hq.2.2.2.2.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)])
      refine ⟨_, (DetBT.len_eq hAll (by simp [smRTSerLen, l0, l1, l2, S0, S1, S2])).mono
        (fun _ h => h) ?_ (fun _ _ _ => le_rfl) (by simp; omega)⟩
      rintro c _ _ ⟨⟨_, _, _, _, _, hm, hr⟩, hPost⟩
      rw [smRT_arm0_encode] at hPost
      exact hPostTransfer c _ hm hr hPost
    · have hFc : flatTimeConst (S := atomicSig ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) [] ≤
          smRTFlatConst ℓ Pt := (le_max_left _ _).trans (le_max_right _ _)
      have htArm : 2 * (5 + (48 * (((Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).bitCodec
          (tyFlat_noTbl _ rfl)).encode v.2.1).length +
          flatTimeConst (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) []) + 5) ≤ tS - 80 := by
        rw [smRT_arm1_encode]
        unfold smRTFitsTS at hvT
        change 2 * (64 + 48 * (BitCodec.encode (v.2.1.map recvResultDec)).length +
          smRTFlatConst ℓ Pt) ≤ tS at hvT
        omega
      obtain ⟨gA, hA⟩ := arm_proj_serNat_BT (spec := spec) hw0
        [.bin .add regX regX rONE, .load regX regX, .load regX regX] rfl (.opt recvResultT) rfl
        v v.2.1 _ HB_ser Hmax tS (tS - 80) htArm (by simp; omega)
        (fun c hc' => by
          obtain ⟨⟨_, _, hxLe, _, _, _, hp2Le, hR21, _⟩, _, _, _, hHm, hFit, h1⟩ := hc'
          have hfX1 : Fits w (c.data.regs regX + 1) := fits_mono hFit (by omega)
          have hlt1 : c.data.regs regX + 1 < c.data.regs regHp := by omega
          have hlt2 : c.data.mem (c.data.regs regX + 1) < c.data.regs regHp := by omega
          have hne1 : rONE ≠ regX := by decide
          exact ⟨by simp [SafeAll, Safe, RAMBinOp.eval, h1, hfX1],
            by simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
                h1, hlt1, hlt2],
            by simpa [execs, exec, set_regs, RAMBinOp.eval, h1] using hR21, rfl,
            fun i hi => by simp [execs, exec, set_regs, hi]⟩) hArm1
      have hBr2 := detBT_ite_true (.lt rD rT) (le := l2)
        (Pre := fun c2 => c2.data.regs rD = 2 ∧ c2.data.regs rT = 4 ∧
          SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v
            (fun d => d.data.regs rONE = 1) c2)
        (B := fun c2 => c2.data.regs regHp + tS)
        hbr2 hj2 hA
        (fun c2 _ ⟨hD, hT4, _⟩ => by simp [condHolds, hD, hT4])
        (fun _ _ ⟨_, _, hP⟩ => hP) (fun _ _ _ => le_rfl)
      have hBr1 := detBT_ite_false (.lt rD rI) (lt := l0)
        (Pre := fun c1 => c1.data.regs rD = 2 ∧ c1.data.regs rI = 2 ∧ c1.data.regs rT = 4 ∧
          SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v
            (fun d => d.data.regs rONE = 1) c1)
        (B := fun c1 => c1.data.regs regHp + tS)
        hbr1 hj1 hBr2
        (fun c1 _ ⟨hD, hI, _, _⟩ => by simp [condHolds, hD, hI])
        (fun _ _ ⟨hD, _, hT4, hP⟩ => ⟨hD, hT4, hP⟩) (fun _ _ _ => le_rfl)
      have hAll := detBT_seq hPre hBr1
        (fun c _ _ hq => ⟨hq.2.1, hq.2.2.1, hq.2.2.2.1, hMidPre c hq.1 hq⟩)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ hq => by
          rw [hq.2.2.2.2.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)])
      refine ⟨_, (DetBT.len_eq hAll (by simp [smRTSerLen, l0, l1, l2, S0, S1, S2])).mono
        (fun _ h => h) ?_ (fun _ _ _ => le_rfl) (by simp; omega)⟩
      rintro c _ _ ⟨⟨_, _, _, _, _, hm, hr⟩, hPost⟩
      rw [smRT_arm1_encode] at hPost
      exact hPostTransfer c _ hm hr (hGotoPost _ hPost)
    · have hFc : flatTimeConst (S := atomicSig ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) [] ≤
          smRTFlatConst ℓ Pt := (le_max_left _ _).trans (le_max_right _ _)
      have htArm : 2 * (5 + (48 * (((Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).bitCodec
          (tyFlat_noTbl _ rfl)).encode v.2.1).length +
          flatTimeConst (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) []) + 5) ≤ tS - 80 := by
        rw [smRT_arm1_encode]
        unfold smRTFitsTS at hvT
        change 2 * (64 + 48 * (BitCodec.encode (v.2.1.map recvResultDec)).length +
          smRTFlatConst ℓ Pt) ≤ tS at hvT
        omega
      obtain ⟨gA, hA⟩ := arm_proj_serNat_BT (spec := spec) hw0
        [.bin .add regX regX rONE, .load regX regX, .load regX regX] rfl (.opt recvResultT) rfl
        v v.2.1 _ HB_ser Hmax tS (tS - 80) htArm (by simp; omega)
        (fun c hc' => by
          obtain ⟨⟨_, _, hxLe, _, _, _, hp2Le, hR21, _⟩, _, _, _, hHm, hFit, h1⟩ := hc'
          have hfX1 : Fits w (c.data.regs regX + 1) := fits_mono hFit (by omega)
          have hlt1 : c.data.regs regX + 1 < c.data.regs regHp := by omega
          have hlt2 : c.data.mem (c.data.regs regX + 1) < c.data.regs regHp := by omega
          have hne1 : rONE ≠ regX := by decide
          exact ⟨by simp [SafeAll, Safe, RAMBinOp.eval, h1, hfX1],
            by simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
                h1, hlt1, hlt2],
            by simpa [execs, exec, set_regs, RAMBinOp.eval, h1] using hR21, rfl,
            fun i hi => by simp [execs, exec, set_regs, hi]⟩) hArm1
      have hBr2 := detBT_ite_true (.lt rD rT) (le := l2)
        (Pre := fun c2 => c2.data.regs rD = 3 ∧ c2.data.regs rT = 4 ∧
          SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v
            (fun d => d.data.regs rONE = 1) c2)
        (B := fun c2 => c2.data.regs regHp + tS)
        hbr2 hj2 hA
        (fun c2 _ ⟨hD, hT4, _⟩ => by simp [condHolds, hD, hT4])
        (fun _ _ ⟨_, _, hP⟩ => hP) (fun _ _ _ => le_rfl)
      have hBr1 := detBT_ite_false (.lt rD rI) (lt := l0)
        (Pre := fun c1 => c1.data.regs rD = 3 ∧ c1.data.regs rI = 2 ∧ c1.data.regs rT = 4 ∧
          SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v
            (fun d => d.data.regs rONE = 1) c1)
        (B := fun c1 => c1.data.regs regHp + tS)
        hbr1 hj1 hBr2
        (fun c1 _ ⟨hD, hI, _, _⟩ => by simp [condHolds, hD, hI])
        (fun _ _ ⟨hD, _, hT4, hP⟩ => ⟨hD, hT4, hP⟩) (fun _ _ _ => le_rfl)
      have hAll := detBT_seq hPre hBr1
        (fun c _ _ hq => ⟨hq.2.1, hq.2.2.1, hq.2.2.2.1, hMidPre c hq.1 hq⟩)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ hq => by
          rw [hq.2.2.2.2.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)])
      refine ⟨_, (DetBT.len_eq hAll (by simp [smRTSerLen, l0, l1, l2, S0, S1, S2])).mono
        (fun _ h => h) ?_ (fun _ _ _ => le_rfl) (by simp; omega)⟩
      rintro c _ _ ⟨⟨_, _, _, _, _, hm, hr⟩, hPost⟩
      rw [smRT_arm1_encode] at hPost
      exact hPostTransfer c _ hm hr (hGotoPost _ hPost)
    · have hFc : flatTimeConst (S := atomicSig ℓ Pt) (.opt (GhostStT (ℓ := ℓ) (Pt := Pt))) [] ≤
          smRTFlatConst ℓ Pt := (le_max_right _ _).trans (le_max_right _ _)
      have htArm : 2 * (5 + (48 * (((Ty.opt (GhostStT (ℓ := ℓ) (Pt := Pt))).bitCodec
          (tyFlat_noTbl _ rfl)).encode v.2.2).length +
          flatTimeConst (.opt (GhostStT (ℓ := ℓ) (Pt := Pt))) []) + 5) ≤ tS - 80 := by
        rw [smRT_arm2_encode]
        unfold smRTFitsTS at hvT
        have hmap : (e2eSessionCodec ℓ Pt).rdec (.inr p_cr) v = v.2.2 := by
          rcases v with ⟨_, _, _ | _⟩ <;> rfl
        rw [hmap] at hvT
        change 2 * (64 + 48 * (BitCodec.encode v.2.2).length + smRTFlatConst ℓ Pt) ≤ tS at hvT
        omega
      obtain ⟨gA, hA⟩ := arm_proj_serNat_BT (spec := spec) hw0
        [.bin .add regX regX rONE, .load regX regX, .bin .add regX regX rONE, .load regX regX] rfl
        (.opt GhostStT) rfl v v.2.2 _ HB_ser Hmax tS (tS - 80) htArm (by simp; omega)
        (fun c hc' => by
          obtain ⟨⟨_, _, hxLe, _, _, _, hp2Le, _, hR22⟩, _, _, _, hHm, hFit, h1⟩ := hc'
          have hfX1 : Fits w (c.data.regs regX + 1) := fits_mono hFit (by omega)
          have hfP2 : Fits w (c.data.mem (c.data.regs regX + 1) + 1) := fits_mono hFit (by omega)
          have hlt1 : c.data.regs regX + 1 < c.data.regs regHp := by omega
          have hlt2 : c.data.mem (c.data.regs regX + 1) + 1 < c.data.regs regHp := by omega
          have hne1 : rONE ≠ regX := by decide
          exact ⟨by simp [SafeAll, Safe, exec, set_regs, set_mem, RAMBinOp.eval, hne1, h1, hfX1, hfP2],
            by simp [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem,
                RAMBinOp.eval, hne1, h1, hlt1, hlt2],
            by simpa [execs, exec, set_regs, set_mem, RAMBinOp.eval, hne1, h1] using hR22,
            by simp [execs, exec, set_mem],
            fun i hi => by simp [execs, exec, set_regs, hi]⟩) hArm2
      have hBr2 := detBT_ite_false (.lt rD rT) (lt := l1)
        (Pre := fun c2 => c2.data.regs rD = 4 ∧ c2.data.regs rT = 4 ∧
          SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v
            (fun d => d.data.regs rONE = 1) c2)
        (B := fun c2 => c2.data.regs regHp + tS)
        hbr2 hj2 hA
        (fun c2 _ ⟨hD, hT4, _⟩ => by simp [condHolds, hD, hT4])
        (fun _ _ ⟨_, _, hP⟩ => hP) (fun _ _ _ => le_rfl)
      have hBr1 := detBT_ite_false (.lt rD rI) (lt := l0)
        (Pre := fun c1 => c1.data.regs rD = 4 ∧ c1.data.regs rI = 2 ∧ c1.data.regs rT = 4 ∧
          SerNatPre w (aEnc ℓ Pt) HB_ser Hmax tS (smRT GhostStT) v
            (fun d => d.data.regs rONE = 1) c1)
        (B := fun c1 => c1.data.regs regHp + tS)
        hbr1 hj1 hBr2
        (fun c1 _ ⟨hD, hI, _, _⟩ => by simp [condHolds, hD, hI])
        (fun _ _ ⟨hD, _, hT4, hP⟩ => ⟨hD, hT4, hP⟩) (fun _ _ _ => le_rfl)
      have hAll := detBT_seq hPre hBr1
        (fun c _ _ hq => ⟨hq.2.1, hq.2.2.1, hq.2.2.2.1, hMidPre c hq.1 hq⟩)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ hq => by
          rw [hq.2.2.2.2.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)])
      refine ⟨_, (DetBT.len_eq hAll (by simp [smRTSerLen, l0, l1, l2, S0, S1, S2])).mono
        (fun _ h => h) ?_ (fun _ _ _ => le_rfl) (by simp; omega)⟩
      rintro c _ _ ⟨⟨_, _, _, _, _, hm, hr⟩, hPost⟩
      rw [smRT_arm2_encode] at hPost
      obtain ⟨⟨p1, p2, p3, p4, p5, p6, p7⟩, pOut⟩ := hPost
      have hPost' : SerNatPost w (tS / 2)
          (fun bs (v' : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote) =>
            bs = (OracleRangeCodec.codec (G := SessG ℓ) (.inr p_cr)).encode
              ((e2eSessionCodec ℓ Pt).rdec (.inr p_cr) v')) v
          (goto (goto (gPre c) (o + 35 + 1)) (o + 35 + 1 + 1))
          (gA (goto (goto (gPre c) (o + 35 + 1)) (o + 35 + 1 + 1))) ∧
          (gA (goto (goto (gPre c) (o + 35 + 1)) (o + 35 + 1 + 1))).data.regs regOut =
            (goto (goto (gPre c) (o + 35 + 1)) (o + 35 + 1 + 1)).data.regs regOut :=
        ⟨⟨by rcases v with ⟨_, _, _ | _⟩ <;> exact p1, p2, p3, p4, p5, p6, p7⟩, pOut⟩
      exact hPostTransfer c _ hm hr (hGotoPost _ (hGotoPost _ hPost'))
  refine ⟨tS / 2, tS / 2, by omega, fun v hvT => ?_, fun v hvT => ?_⟩
  · obtain ⟨g, hg⟩ := hMain v hvT
    exact ⟨g, block_mono hg.toDetB (fun _ _ h => h) (fun _ _ _ _ _ ⟨_, hq⟩ => hq) le_rfl⟩
  · obtain ⟨_, hg⟩ := hMain v hvT
    exact hg.toBlockTouched

/-- **Closed `SerNatOKPT` for `smRTSerCode` at heap base `HB`** (`smRTFitsTS ℓ Pt tS q`). -/
theorem smRT_serNatOKPT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw3 : 3 ≤ w) {M : RAMMacros} {p : RAMProgram numRegs}
    (FB o HB Hmax tS : ℕ) (hFB : FB + 1 < HB)
    (q : (SessG ℓ).Domain)
    (hc : BlockAt p o (smRTSerCode ℓ Pt w FB o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o (smRTSerLen ℓ Pt w) HB Hmax tS
      (smRT (ℓ := ℓ) (Pt := Pt) GhostStT)
      (smRTFitsTS ℓ Pt tS q)
      (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
        (smQT (ℓ := ℓ) (Pt := Pt)) (smQenc (ℓ := ℓ) (Pt := Pt) q) (c.data.mem (FB + 1)))
      (fun bs v => bs = (OracleRangeCodec.codec (G := SessG ℓ) q).encode
        ((e2eSessionCodec ℓ Pt).rdec q v)) := by
  have h0 := smRT_serNatOKPT_gen (spec := spec) (M := M) hw3 FB o HB HB Hmax tS hFB q hc
  obtain ⟨tS', hw', hsum, h1, h2⟩ := h0
  exact ⟨tS', hw', hsum,
    fun v hv =>
      let ⟨g, hg⟩ := h1 v hv
      ⟨g, block_mono hg (fun _ _ ⟨hR, hOut, hC, hHB, hHm, hFit, hRq⟩ =>
        ⟨hR, hOut, hC, hHB, hHm, hFit, hHB, hRq⟩) (fun _ _ _ _ _ hq => hq) le_rfl⟩,
    fun v hv => (h2 v hv).mono
      (fun _ _ ⟨hR, hOut, hC, hHB, hHm, hFit, hRq⟩ => ⟨hR, hOut, hC, hHB, hHm, hFit, hHB, hRq⟩)
      (fun _ _ _ => le_rfl)⟩

/-- **Closed `SerNatOKPT` for `smRTSerCode` at serializer base `0`** (`nativeRC_handle_touched_lt`
form). -/
theorem smRT_serNatOKPT_zero {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw3 : 3 ≤ w) {M : RAMMacros} {p : RAMProgram numRegs}
    (FB o HB Hmax tS : ℕ) (hFB : FB + 1 < HB)
    (q : (SessG ℓ).Domain)
    (hc : BlockAt p o (smRTSerCode ℓ Pt w FB o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o (smRTSerLen ℓ Pt w) 0 Hmax tS
      (smRT (ℓ := ℓ) (Pt := Pt) GhostStT)
      (smRTFitsTS ℓ Pt tS q)
      (fun c => HB ≤ c.data.regs regHp ∧
        Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
          (smQT (ℓ := ℓ) (Pt := Pt)) (smQenc (ℓ := ℓ) (Pt := Pt) q) (c.data.mem (FB + 1)))
      (fun bs v => bs = (OracleRangeCodec.codec (G := SessG ℓ) q).encode
        ((e2eSessionCodec ℓ Pt).rdec q v)) :=
  smRT_serNatOKPT_gen (spec := spec) (M := M) hw3 FB o 0 HB Hmax tS hFB q hc

/-! ### 3b.4 Concrete 0-Open-Hypothesis Slice `s4` (`OuterDF`) 3-Phase `< B` & `RAMPhaseHaltsStepAt` Closers -/

private theorem mkTransducer_progs_eq_odf {i₁ h₁ f₁ i₂ h₂ f₂ : RAMProgram numRegs}
    {ti₁ ts₁ tf₁ ti₂ ts₂ tf₂ : ℕ}
    (h : ({ r := numRegs, initP := i₁, handleP := h₁, finishP := f₁,
            tInit := ti₁, tStep := ts₁, tFin := tf₁ } : OracleRAMTransducer) =
          { r := numRegs, initP := i₂, handleP := h₂, finishP := f₂,
            tInit := ti₂, tStep := ts₂, tFin := tf₂ }) :
    i₁ = i₂ ∧ h₁ = h₂ ∧ f₁ = f₂ := by
  injection h with _ hi hh hf
  exact ⟨hi, hh, hf⟩

theorem outerDFSlice_phases_haltStep_of_ext {ℓ w n qep q tD tS FB HB dst xI xS xF Δ B bankSize : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (cc : CodecCode (atomicSig ℓ Pt))
    (hccEq : cc.tD = tD ∧ cc.tS = tS ∧
      cc.des .bool = phaseDesCode (ℓ := ℓ) (Pt := Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) .bool trivial ∧
      cc.desLen .bool = phaseDesLen (ℓ := ℓ) (Pt := Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) .bool trivial ∧
      cc.des (fig8SmCodecDF ℓ Pt).Q = fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) ∧
      cc.desLen (fig8SmCodecDF ℓ Pt).Q = fig8SmDFQDesLen (ℓ := ℓ) (Pt := Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) ∧
      cc.ser = fig8SmSer (ℓ := ℓ) (Pt := Pt) w ∧
      cc.serLen = fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w)
    (hrIn : Fig8InitDesSpec ℓ Pt w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) cc rIn)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (x : rIn.denote)
    (Q_in : (Fig8DFG Pt ℓ).Domain → Prop)
    (hQin : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n))
    (htD : fig8StepTD ℓ w n ≤ tD)
    (htS_min : 142 ≤ tS)
    (htS : fig8StepTS ℓ w n qep ≤ tS)
    (hHB512 : 513 ≤ HB)
    (hHBq : sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hB : Hmax HB Δ q + tS ≤ B) (hBank : B ≤ bankSize)
    (hWH : Fits w (Hmax HB Δ q + tS))
    {ιC : Type} {W_chal : OracleSpec ιC}
    [BitCodec W_chal.Domain] [BitCodec (Σ q' : W_chal.Domain, W_chal.Range q')] :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let J_re := reSampI J f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC := sessBaseExtCodeC w hw0 qc
    let EC_re := reSampEC f EC
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
    let R_re := reSampR f RL
    let rc := nativeRC E EC RL cc FB HB dst xI xS xF
    let p_red : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I := mkSessRedParams w hw0 qc rc
    ∀ (Ans : AnsPred J_re)
      (e : WireIso (wireSpec J_re) W_chal) (ansW : W_chal.Domain → ℕ),
      ShortAnsNonemptyAt W_chal ansW →
      ExtOKCHaltOn (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ))
        (fun g => sessFlatTag g = true) w RAMMacros.none (aEnc ℓ Pt) Ans 35 E EC_re →
      LayoutOK FB HB dst (compReq E EC_re R_re.init) →
      LayoutOK FB HB dst (compReq E EC_re R_re.handle) →
      LayoutOK FB HB dst (compReq E EC_re R_re.finish) →
      tD + (35 * R_re.init.cost + xI) ≤ Δ →
      tD + (35 * R_re.handle.cost + xS) ≤ Δ →
      tD + (35 * R_re.finish.cost + xF) ≤ Δ →
      ∀ (Reach : ℕ → R_re.σ.denote → Prop)
        (XI : Env [rIn] → ℕ) (_hXI : CompXB Ans E EC_re R_re.init XI)
        (_hXI_le : XI (.cons x .nil) ≤ xI)
        (XS : Env [R_re.σ, (fig8SmCodecDF ℓ Pt).Q] → ℕ)
        (_hXS : CompXB Ans E EC_re R_re.handle XS)
        (_hXS_le : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil)) ≤ xS)
        (XF : Env [R_re.σ, .bool] → ℕ) (_hXF : CompXB Ans E EC_re R_re.finish XF)
        (_hXF_le : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ xF),
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))),
        Fig8DFRMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n qep v.1) →
      compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))) →
      (∀ k s b, k ≤ q → Reach k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
      ∀ {tInit tHandle tFinish qInit qHandle qFinish : ℕ}
        {PostInit : List Bool → R_re.σ.denote → Prop}
        {PostStep : List Bool → List Bool → R_re.σ.denote → R_re.σ.denote → Prop}
        {PostFin : List Bool → R_re.σ.denote → List Bool → Prop},
      RAMPhaseRawHaltsAt (r := numRegs) W_chal w RAMMacros.none
        (compileFig8Adv w p_red R₀).initP tInit qInit ansW
        (fun out snap => ∃ s, PostInit out s ∧
          (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ q snap s ∧ Reach q s))
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) →
      (∀ {k : ℕ} (_hk : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
          (_hinv : InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s ∧ Reach (k + 1) s)
          {bs : List Bool} (_hq : ∃ t : (Fig8DFG Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t),
        RAMPhaseRawHaltsAt (r := numRegs) W_chal w RAMMacros.none
          (compileFig8Adv w p_red R₀).handleP tHandle qHandle ansW
          (fun out snap' => ∃ s', PostStep bs out s s' ∧
            (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap' s' ∧ Reach k s'))
          snap bs) →
      (∀ {k : ℕ} (_hk : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
          (_hinv : InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s)
          {bs : List Bool} (_hb : ∃ b : Bool, bs = BitCodec.encode b),
        RAMPhaseRawHaltsAt (r := numRegs) W_chal w RAMMacros.none
          (compileFig8Adv w p_red R₀).finishP tFinish qFinish ansW
          (fun out _ => PostFin bs s out) snap bs) →
      let InvT := fun k snap s =>
        (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s) ∧ ∀ a ∈ snap.touched, a < B
      RAMPhaseHaltsStepAt (r := numRegs) W_chal w (compileFig8Adv w p_red R₀).initP
        tInit qInit bankSize ansW (fun s => ∀ a ∈ s, a < bankSize)
        (fun out snap => ∃ s, PostInit out s ∧ InvT q snap s)
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
      (∀ {k : ℕ} (_hk : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
          (_hinvT : InvT (k + 1) snap s) {bs : List Bool}
          (_hq : ∃ t : (Fig8DFG Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t),
        RAMPhaseHaltsStepAt (r := numRegs) W_chal w (compileFig8Adv w p_red R₀).handleP
          tHandle qHandle bankSize ansW (fun s => ∀ a ∈ s, a < bankSize)
          (fun out snap' => ∃ s', PostStep bs out s s' ∧ InvT k snap' s') snap bs) ∧
      (∀ {k : ℕ} (_hk : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
          (_hinvT : InvT k snap s) {bs : List Bool} (_hb : ∃ b : Bool, bs = BitCodec.encode b),
        RAMPhaseHaltsStepAt (r := numRegs) W_chal w (compileFig8Adv w p_red R₀).finishP
          tFinish qFinish bankSize ansW (fun s => ∀ a ∈ s, a < bankSize)
          (fun out _ => PostFin bs s out) snap bs) := by
  intro hw0 f J J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  intro E EC EC_re RL R_re rc p_red Ans e ansW hNE hEC hLI hLS hLF hΔI hΔS hΔF
    Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le hOutM hFitsI hFitsS hFitsF
    tInit tHandle tFinish qInit qHandle qFinish PostInit PostStep PostFin hInitH hStepH hFinH InvT
  obtain ⟨htDEq, htSEq, hdesB, hdesLenB, hdesQ, hdesLenQ, hserEq, hserLenEq⟩ := hccEq
  have hrcEq : rc = nativeRC E EC_re R_re cc FB HB dst xI xS xF :=
    (Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase.nativeRC_reSampR
      f E EC RL cc FB HB dst xI xS xF).symm
  have hTeq : compileFig8Adv w p_red R₀ =
      compileRedB 35 w E EC_re R_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF) := by
    change compileRedB 35 w E EC RL rc = _
    exact (compileRedB_reSampR f 35 w E EC RL rc).symm.trans (congrArg _ hrcEq)
  have ⟨hInitEq, hStepEq, hFinEq⟩ :
      @Eq (RAMProgram numRegs) (compileFig8Adv w p_red R₀).initP
        (compileRedB 35 w E EC_re R_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF)).initP ∧
      @Eq (RAMProgram numRegs) (compileFig8Adv w p_red R₀).handleP
        (compileRedB 35 w E EC_re R_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF)).handleP ∧
      @Eq (RAMProgram numRegs) (compileFig8Adv w p_red R₀).finishP
        (compileRedB 35 w E EC_re R_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF)).finishP :=
    mkTransducer_progs_eq_odf hTeq
  let P_wire := ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ)
  have hROps0 := reSamp_liftFig8_redOps f hOps
  have hSubOp : ∀ o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op,
      sessPureOpB o → sessLiftOpPred (fun p => compMFOpB p = true) o := by
    rintro ((((p | _) | _) | _) | _) ho
    · exact ho
    all_goals exact ho.elim
  have hQFlat := reSamp_liftFig8_queriesIn_flat f R₀
  have hGenI := compileComp_sessPureExtCode_ok35HT P_wire hWin EC_re hEC hXI
    (compOps_mono_34 hSubOp _ hROps0.1)
    hQFlat.init
  have hGenS := compileComp_sessPureExtCode_ok35HT P_wire hWin EC_re hEC hXS
    (compOps_mono_34 hSubOp _ hROps0.2.1)
    hQFlat.handle
  have hGenF := compileComp_sessPureExtCode_ok35HT P_wire hWin EC_re hEC hXF
    (compOps_mono_34 hSubOp _ hROps0.2.2)
    hQFlat.finish
  have htD_ge : w + 2200 ≤ tD := by dsimp only [fig8StepTD] at htD; omega
  have hWH' : Fits w (Hmax HB Δ q + cc.tS) := htSEq ▸ hWH
  have hB' : Hmax HB Δ q + cc.tS ≤ B := htSEq ▸ hB
  have hdstB : FB + dst < B := by
    have hHB_lt : HB < B := by unfold Hmax at hB; omega
    have hfb := hLI.2.2
    omega
  refine nativeRC_phases_haltStep_of_raw_halts W_chal hw0 hNE hBank hInitH ?_ hStepH ?_ hFinH ?_
  · rw [hInitEq]
    have hFit512 : Fits w 512 :=
      lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)
    have hInI : InOK w HB (BitCodec.encode x) :=
      inOK_of_len_le_34 hw0 (hrIn.enc_len_le x) hFit512 hHB512
    have hDesI := hrIn.desOKT (spec := wireSpec J_re) RAMMacros.none
      (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).init R_re.init)
      1 HB (blockAt_initN_des w E EC_re R_re cc FB HB dst xI xS xF)
    have hlI := hGenI.1 [1] dst (1 + cc.desLen rIn + 5)
    have hblkSI := blockAt_initN_ser w E EC_re R_re cc FB HB dst xI xS xF hlI
    rw [hserEq] at hblkSI
    have hSerI0 : SerNatOKPT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).init R_re.init)
        (1 + cc.desLen rIn + 5 + compLen E EC_re R_re.init + 7 + 2) (cc.serLen .unit) 0
        (Hmax HB Δ q) cc.tS .unit (fun _ => True) (fun _ => True)
        (fun bs u => bs = BitCodec.encode u) := by
      rw [hserLenEq]
      exact fig8SmSer_unit_serNatOKPT hw0 (by rw [htSEq]; omega) hblkSI
    have hSerIHB : SerNatOKPT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).init R_re.init)
        (1 + cc.desLen rIn + 5 + compLen E EC_re R_re.init + 7 + 2) (cc.serLen .unit) HB
        (Hmax HB Δ q) cc.tS .unit (fun _ => True) (fun _ => True)
        (fun bs u => bs = BitCodec.encode u) := by
      rw [hserLenEq]
      exact fig8SmSer_unit_serNatOKPT hw0 (by rw [htSEq]; omega) hblkSI
    have hDSI := desSerOK_nativeRC_init_34 w hw0 RAMMacros.none (aEnc ℓ Pt) E EC_re R_re cc FB HB
      dst xI xS xF Δ q (35 * R_re.init.cost + xI) hlI (fun bs v => bs = BitCodec.encode v)
      (fun _ => ()) (fun bs u => bs = BitCodec.encode u) hWH' hLI (htDEq ▸ hΔI) hDesI.1
      hSerIHB.toSerNatOKP (fun _ _ _ => rfl) (BitCodec.encode x) x hInI rfl
    intro outBits c_end
    exact nativeRC_init_touched_lt e ansW E EC_re R_re cc FB HB dst xI xS xF Δ q hB' hWH' hLI
      (htDEq ▸ hΔI) hDSI hInI rfl hDesI (fun _ _ => trivial) hSerI0 hXI_le hGenI hFitsI tInit
      hdstB
  · intro k hk snap s ⟨hinv, hR⟩ htch bs ⟨t, ht, hbs⟩
    subst hbs
    rw [hStepEq]
    obtain ⟨hnf, htLen⟩ := hQin t ht
    have hInS : InOK w HB (BitCodec.encode t) :=
      inOK_of_len_le_34 hw0 htLen hQMaxFit (by omega)
    have hblkDS := blockAt_stepN_des w E EC_re R_re cc FB HB dst xI xS xF
    rw [hdesQ] at hblkDS
    have hDesS0 := fig8SmDFCodecCode_step_desOKT65 (spec := wireSpec J_re) hw0 hPt
      RAMMacros.none
      (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).step R_re.handle)
      0 HB cc.tD cc.tS Q_in
      (fun t' ht' => by
        obtain ⟨hnf', hl'⟩ := hQin t' ht'
        refine ⟨hnf', fits_mono hQMaxFit hl', ?_⟩
        rw [htDEq]; dsimp only [fig8StepTD] at htD
        have hm := Nat.mul_le_mul_left 67 hl'
        omega)
      (by rw [htDEq]; omega) hblkDS
    have hDesS : DesOKT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).step R_re.handle)
        0 (cc.desLen (fig8SmCodecDF ℓ Pt).Q) HB cc.tD (fig8SmCodecDF ℓ Pt).Q
        (fun bs' vR => ∃ t' : (Fig8DFG Pt ℓ).Domain,
          Q_in t' ∧ bs' = BitCodec.encode t' ∧ vR = (fig8SmCodecDF ℓ Pt).qenc t') := by
      rw [hdesLenQ]; exact hDesS0
    have hlS := hGenS.1 [0, 1] dst (cc.desLen (fig8SmCodecDF ℓ Pt).Q + 5)
    have hblkSS := blockAt_stepN_ser w E EC_re R_re cc FB HB dst xI xS xF hlS
    have hserR : cc.ser (fig8SmCodecDF ℓ Pt).R = fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w := by
      rw [hserEq]; rfl
    have hserLenR : cc.serLen (fig8SmCodecDF ℓ Pt).R = fig8SmRSerLen (ℓ := ℓ) (Pt := Pt) w := by
      rw [hserLenEq]; rfl
    rw [hserR] at hblkSS
    have hSerS0 : SerNatOKPOutT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).step R_re.handle)
        (cc.desLen (fig8SmCodecDF ℓ Pt).Q + 5 + compLen E EC_re R_re.handle + 7 + 2)
        (cc.serLen (fig8SmCodecDF ℓ Pt).R) 0 (Hmax HB Δ q) cc.tS (fig8SmCodecDF ℓ Pt).R
        (fun r => Fig8DFRMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n qep r)
        (fun _ => True)
        (fun bs' r => bs' = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r) := by
      rw [hserLenR]
      exact fig8SmRSerCode_serNatOKPT_outBound hw0 (fun _ h => h.2) (htSEq ▸ htS) hblkSS
    have hSerSHB : SerNatOKPOutT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).step R_re.handle)
        (cc.desLen (fig8SmCodecDF ℓ Pt).Q + 5 + compLen E EC_re R_re.handle + 7 + 2)
        (cc.serLen (fig8SmCodecDF ℓ Pt).R) HB (Hmax HB Δ q) cc.tS (fig8SmCodecDF ℓ Pt).R
        (fun r => Fig8DFRMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n qep r)
        (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem (fig8SmCodecDF ℓ Pt).Q
          ((fig8SmCodecDF ℓ Pt).qenc t) (c.data.mem (FB + 1)))
        (fun bs' r => bs' = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r) := by
      rw [hserLenR]
      exact fig8SmRSerCode_serNatOKPT_outBound hw0 (fun _ h => h.2) (htSEq ▸ htS) hblkSS
    have hDSS := desSerOKG_nativeRC_handle_34 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re cc
      FB HB dst xI xS xF Δ q (35 * R_re.handle.cost + xS) hlS
      (fun bs' vR => ∃ t' : (Fig8DFG Pt ℓ).Domain,
        Q_in t' ∧ bs' = BitCodec.encode t' ∧ vR = (fig8SmCodecDF ℓ Pt).qenc t')
      ((fig8SmCodecDF ℓ Pt).rdec t) ((gameOf (Fig8DFG Pt ℓ)).decR t)
      (fun r => Fig8DFRMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n qep r)
      (fun bs' r => bs' = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r)
      hWH' hLS (htDEq ▸ hΔS) hDesS.1 k hk snap s hinv (BitCodec.encode t)
      ((fig8SmCodecDF ℓ Pt).qenc t) hInS ⟨t, ht, rfl, rfl⟩
      (fun v hv => hOutM k t s hk ht hR v hv) hSerSHB.toSerNatOKP
      (fun bs' v hv hbs' => by
        rw [hbs']
        exact fig8SmDFR_decR_eq_rdec hLaw w t v.1 (hOutM k t s hk ht hR v hv).1)
    intro outBits c_end
    exact nativeRC_handle_touched_lt_out e ansW E EC_re R_re cc FB HB dst xI xS xF Δ q hB' hWH'
      hLS (htDEq ▸ hΔS) hk ⟨hinv, htch⟩ hDSS hInS ⟨t, ht, rfl, rfl⟩ hDesS
      (fun _ _ => trivial) (fun _ _ _ => trivial) (fun v hv => hOutM k t s hk ht hR v hv)
      hSerS0 (hXS_le k t s hk ht hR) hGenS (hFitsS k t s hk ht hR) tHandle hdstB
  · intro k hk snap s ⟨hinv, hR⟩ htch bs ⟨b, hbs⟩
    subst hbs
    rw [hFinEq]
    have hFit1 : Fits w 1 := fits_one hw0
    have hInF : InOK w HB (BitCodec.encode b) :=
      inOK_of_len_le_34 (n := 1) hw0 (by rw [encode_bool_length]) hFit1 (by omega)
    have hblkDF := blockAt_finN_des w E EC_re R_re cc FB HB dst xI xS xF
    rw [hdesB] at hblkDF
    have hDesF0 := phaseDesCode_bool_desOKT (spec := wireSpec J_re) hw0 hPt RAMMacros.none
      (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).fin R_re.finish)
      0 HB cc.tD (by rw [htDEq]; omega) hblkDF
    have hDesF : DesOKT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).fin R_re.finish)
        0 (cc.desLen .bool) HB cc.tD .bool (fun bs' b' => bs' = BitCodec.encode b') := by
      rw [hdesLenB]; exact hDesF0
    have hlF := hGenF.1 [0, 1] dst (cc.desLen .bool + 5)
    have hblkSF := blockAt_finN_ser w E EC_re R_re cc FB HB dst xI xS xF hlF
    rw [hserEq] at hblkSF
    have hSerF0 : SerNatOKPT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).fin R_re.finish)
        (cc.desLen .bool + 5 + compLen E EC_re R_re.finish + 3 + 2) (cc.serLen .bool) 0
        (Hmax HB Δ q) cc.tS .bool (fun _ => True) (fun _ => True)
        (fun bs' v => bs' = BitCodec.encode v) := by
      rw [hserLenEq]
      exact fig8SmSer_bool_serNatOKPT hw0 (htSEq ▸ htS_min) hblkSF
    have hSerFHB : SerNatOKPT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).fin R_re.finish)
        (cc.desLen .bool + 5 + compLen E EC_re R_re.finish + 3 + 2) (cc.serLen .bool) HB
        (Hmax HB Δ q) cc.tS .bool (fun _ => True) (fun _ => True)
        (fun bs' v => bs' = BitCodec.encode v) := by
      rw [hserLenEq]
      exact fig8SmSer_bool_serNatOKPT hw0 (htSEq ▸ htS_min) hblkSF
    have hDSF := desSerOKG_nativeRC_finish_34 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re cc
      FB HB dst xI xS xF Δ q (35 * R_re.finish.cost + xF) hlF
      (fun bs' b' => bs' = BitCodec.encode b') (nativeWire false).decodeOut (fun _ => True)
      (fun bs' v => bs' = BitCodec.encode v) hWH' hLF (htDEq ▸ hΔF) hDesF.1 k hk snap s hinv
      (BitCodec.encode b) b hInF rfl (fun _ _ => trivial) hSerFHB.toSerNatOKP
      (fun bs' v _ hbs' => hbs' ▸ nativeWire_decodeOut_eq lawfulBitCodec_bool false v)
    intro outBits c_end
    exact nativeRC_finish_touched_lt e ansW E EC_re R_re cc FB HB dst xI xS xF Δ q hB' hWH' hLF
      (htDEq ▸ hΔF) hk ⟨hinv, htch⟩ hDSF hInF rfl hDesF (fun _ _ => trivial) hSerF0
      (hXF_le k s b hk hR) hGenF (hFitsF k s b hk hR) tFinish hdstB

theorem dynFig8SmDFCodecCode_ccEq {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) :
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    cc.tD = tD ∧ cc.tS = tS ∧
      cc.des .bool = phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ∧
      cc.desLen .bool = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ∧
      cc.des (fig8SmCodecDF ℓ Pt).Q = fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w hw0 ∧
      cc.desLen (fig8SmCodecDF ℓ Pt).Q = fig8SmDFQDesLen (ℓ := ℓ) (Pt := Pt) w hw0 ∧
      cc.ser = fig8SmSer (ℓ := ℓ) (Pt := Pt) w ∧
      cc.serLen = fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem outerDFSlice_fs_phases_haltStep_closed {ℓ w n qep q capNat tD tS FB HB dst xI xS xF
    Δ B bankSize : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {capOp : SessOp → ℕ} {capTag : FSAEADTag → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (cc : CodecCode (atomicSig ℓ Pt))
    (hccEq : cc.tD = tD ∧ cc.tS = tS ∧
      cc.des .bool = phaseDesCode (ℓ := ℓ) (Pt := Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) .bool trivial ∧
      cc.desLen .bool = phaseDesLen (ℓ := ℓ) (Pt := Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) .bool trivial ∧
      cc.des (fig8SmCodecDF ℓ Pt).Q = fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) ∧
      cc.desLen (fig8SmCodecDF ℓ Pt).Q = fig8SmDFQDesLen (ℓ := ℓ) (Pt := Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) ∧
      cc.ser = fig8SmSer (ℓ := ℓ) (Pt := Pt) w ∧
      cc.serLen = fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w)
    (hrIn : Fig8InitDesSpec ℓ Pt w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) cc rIn)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      rIn .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (x : rIn.denote) (Q_in : (Fig8DFG Pt ℓ).Domain → Prop)
    (hQin : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n))
    (htD : fig8StepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS) (htS : fig8StepTS ℓ w n qep ≤ tS)
    (hHB512 : 513 ≤ HB) (hHBq : sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hB : Hmax HB Δ q + tS ≤ B) (hBank : B ≤ bankSize) (hWH : Fits w (Hmax HB Δ q + tS))
    {ιC : Type} {W_chal : OracleSpec ιC}
    [BitCodec W_chal.Domain] [BitCodec (Σ q' : W_chal.Domain, W_chal.Range q')] :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let qc := fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 capOp capTag capNat
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC := sessBaseExtCodeC w hw0 qc
    let EC_re := reSampEC f EC
    let RL := liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀)
    let R_re := reSampR f RL
    let rc := nativeRC E EC RL cc FB HB dst xI xS xF
    let p_red := mkSessRedParams w hw0 qc rc
    let Ans : AnsPred J_re := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w capOp capTag capNat
    ∀ (e : WireIso (wireSpec J_re) W_chal) (ansW : W_chal.Domain → ℕ),
      ShortAnsNonemptyAt W_chal ansW →
      (∀ g x' o, sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = some o → ansW (e.toQ ⟨g, x'⟩) ≤ capOp o) →
      (∀ g₀ x', ansW (e.toQ ⟨.inr (.inr g₀), x'⟩) ≤ capTag g₀) →
      LayoutOK FB HB dst (compReq E EC_re R_re.init) →
      LayoutOK FB HB dst (compReq E EC_re R_re.handle) →
      LayoutOK FB HB dst (compReq E EC_re R_re.finish) →
      tD + (35 * R_re.init.cost + xI) ≤ Δ →
      tD + (35 * R_re.handle.cost + xS) ≤ Δ →
      tD + (35 * R_re.finish.cost + xF) ≤ Δ →
      ∀ (Reach : ℕ → R_re.σ.denote → Prop)
        (XI : Env [rIn] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI) (_ : XI (.cons x .nil) ≤ xI)
        (XS : Env [R_re.σ, (fig8SmCodecDF ℓ Pt).Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
        (_ : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil)) ≤ xS)
        (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
        (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ xF),
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))),
        Fig8DFRMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n qep v.1) →
      compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))) →
      (∀ k s b, k ≤ q → Reach k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
      ∀ {tInit tHandle tFinish qInit qHandle qFinish : ℕ}
        {PostInit : List Bool → R_re.σ.denote → Prop}
        {PostStep : List Bool → List Bool → R_re.σ.denote → R_re.σ.denote → Prop}
        {PostFin : List Bool → R_re.σ.denote → List Bool → Prop},
      RAMPhaseRawHaltsAt (r := numRegs) W_chal w RAMMacros.none
        (compileFig8Adv w p_red R₀).initP tInit qInit ansW
        (fun out snap => ∃ s, PostInit out s ∧
          (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ q snap s ∧ Reach q s))
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) →
      (∀ {k : ℕ} (_hk : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
          (_hinv : InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s ∧ Reach (k + 1) s)
          {bs : List Bool} (_hq : ∃ t : (Fig8DFG Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t),
        RAMPhaseRawHaltsAt (r := numRegs) W_chal w RAMMacros.none
          (compileFig8Adv w p_red R₀).handleP tHandle qHandle ansW
          (fun out snap' => ∃ s', PostStep bs out s s' ∧
            (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap' s' ∧ Reach k s'))
          snap bs) →
      (∀ {k : ℕ} (_hk : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
          (_hinv : InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s)
          {bs : List Bool} (_hb : ∃ b : Bool, bs = BitCodec.encode b),
        RAMPhaseRawHaltsAt (r := numRegs) W_chal w RAMMacros.none
          (compileFig8Adv w p_red R₀).finishP tFinish qFinish ansW
          (fun out _ => PostFin bs s out) snap bs) →
      let InvT := fun k snap s =>
        (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s) ∧ ∀ a ∈ snap.touched, a < B
      RAMPhaseHaltsStepAt (r := numRegs) W_chal w (compileFig8Adv w p_red R₀).initP
        tInit qInit bankSize ansW (fun s => ∀ a ∈ s, a < bankSize)
        (fun out snap => ∃ s, PostInit out s ∧ InvT q snap s)
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
      (∀ {k : ℕ} (_hk : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
          (_hinvT : InvT (k + 1) snap s) {bs : List Bool}
          (_hq : ∃ t : (Fig8DFG Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t),
        RAMPhaseHaltsStepAt (r := numRegs) W_chal w (compileFig8Adv w p_red R₀).handleP
          tHandle qHandle bankSize ansW (fun s => ∀ a ∈ s, a < bankSize)
          (fun out snap' => ∃ s', PostStep bs out s s' ∧ InvT k snap' s') snap bs) ∧
      (∀ {k : ℕ} (_hk : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
          (_hinvT : InvT k snap s) {bs : List Bool} (_hb : ∃ b : Bool, bs = BitCodec.encode b),
        RAMPhaseHaltsStepAt (r := numRegs) W_chal w (compileFig8Adv w p_red R₀).finishP
          tFinish qFinish bankSize ansW (fun s => ∀ a ∈ s, a < bankSize)
          (fun out _ => PostFin bs s out) snap bs) := by
  intro hw0 qc f J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  intro E EC EC_re RL R_re rc p_red Ans e ansW hNE hCapOp hCapTag
  exact outerDFSlice_phases_haltStep_of_ext hWin hLaw hPt (fsaeadHeaderWireBij ℓ Pt) cc hccEq hrIn
    qc R₀ hOps x Q_in hQin hQMaxFit htD htS_min htS hHB512 hHBq hB hBank hWH Ans e ansW hNE
    (fsSessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none E _
      (fun g x' y' o ho hS => shortAnsAt_le_sessWireAnsA hw0 fsG_sigma_split
        (fsaeadHeaderWireBij ℓ Pt) e ansW g (capOp o) (fun z => hCapOp g z o ho) x' y' hS)
      (fun g₀ x' y' hS => shortAnsAt_le_sessWireAnsA hw0 fsG_sigma_split
        (fsaeadHeaderWireBij ℓ Pt) e ansW (.inr (.inr g₀)) (capTag g₀)
        (hCapTag g₀) x' y' hS))

end SliceS4OuterDFPhaseCodecs

end Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF
