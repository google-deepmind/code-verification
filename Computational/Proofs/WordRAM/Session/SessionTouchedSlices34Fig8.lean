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

/-!
# SessionTouchedSlices34Fig8 — Slice s3 Fig8 phase codecs and 3-phase closers

**Not trusted.** Split sub-module of `SessionTouchedSlices34` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8

open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp (nw_desFOKNT_bs sLayPtCap_blockTouched sLayPt_desFOKNT_clamp sLayPt_desFOKNT_clamp65 sLayPt_desFOKNT_fpSt65 sessTag_primOKC_at_cap_HT sessTag_primOKC_capNat65_HT queryPrimOKN_post_bPost_HT mkSessQueryCodeOfChal_opCap_okOnHT mkSessQueryCodeAll_opCap_okOnHT)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes (ckaSessQueryCode_opCap_okOnHT
  prngSessQueryCode_opCap_okOnHT fsSessQueryCode_opCap_okOnHT f8ChalQC35_opCap dfChalQC35_opCap
  f8ChalQC35_opCap_primOKCHT f8SessQueryCode_opCap_okOnHT dfChalQC35_opCap_primOKCHT
  dfSessQueryCode_opCap_okOnHT f8SessQueryCodeAll_opCap_okHT dfSessQueryCodeAll_opCap_okHT
  sessBaseExtCodeC_extOKCHaltOn_of_qc ckaSessExtCodeC_extOKCHaltOn_closed
  prngSessExtCodeC_extOKCHaltOn_closed fsSessExtCodeC_extOKCHaltOn_closed
  f8SessExtCodeC_extOKCHaltOn_closed dfSessExtCodeC_extOKCHaltOn_closed
  f8SessAllExtCodeC_extOKCHaltOn_closed dfSessAllExtCodeC_extOKCHaltOn_closed)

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
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (RAMPhaseRawHaltsAt desFOKT_assocSum
  desFOKT_of_constZero_desFOKNT desOKT_of_desFOKT detBT_loop_sum
  nativeRC_phases_haltStep_of_raw_halts spqrChainAddEpochDomSer_nserIT)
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


/-! ## 2b. Slice `s3` (`Fig8`) Phase Codecs: `Fig8TSerIT`, `TSer4T`, `SerNatOKPOutT`, `fig8SmCodecCode` / `dynFig8SmCodecCode`, & 3-Phase Closers -/

section SliceS3Fig8PhaseCodecs

/-! ### 2b.1 `DesFOKNT` Monotonicity & Tight `regSt` Deserializer -/

theorem desFOKNT_mono_keep {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len hb : ℕ} {inp off inLen dstR : Fin numRegs}
    {Keep Keep' : Fin numRegs → Prop} {t : Ty S} {tD : ℕ → ℕ}
    {In In' : List Bool → t.denote → Prop}
    (h : DesFOKNT (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD In)
    (hK : ∀ i, Keep' i → Keep i)
    (hIn : ∀ bs v, In' bs v → In bs v) :
    DesFOKNT (spec := spec) w M enc p o len hb inp off inLen dstR Keep' t tD In' := by
  refine ⟨fun pre bs v hv => ?_, fun pre bs v hv => h.2 pre bs v (hIn bs v hv)⟩
  obtain ⟨g, hg⟩ := h.1 pre bs v (hIn bs v hv)
  refine ⟨g, block_mono hg (fun _ _ hp => hp) ?_ le_rfl⟩
  rintro c c' _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, h4, h5, fun i hi => h6 i (hK i hi)⟩

theorem sLayPt_desFOKNT_st65 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (hnl : tyNoList t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ)
    (hc : BlockAt p o (sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regSt) t
      (ndesTD65 (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v =>
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
        ValFitsW w (aEnc ℓ Pt) t v) :=
  desFOKNT_mono_keep (sLayPt_desFOKNT_fpSt65 hw hPt t ha hnl M p o hb hc)
    (fun _ hi => Or.inr hi) (fun _ _ h => h)

/-! ### 2b.2 `Fig8TSerIT` (`optRecvSer_t`) and `TSer4T` (`fig8SmRTSer_t`) -/

/-- Touched-address sidecar predicate for `Fig8PhaseCodecs.TSerI`: touches strictly below
`c.data.regs rC + wordsFor w (acc.length + (A.bits v).length)` under `NSerPre`. -/
@[expose] def Fig8TSerIT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (A : TSerI w enc lenR t π) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool),
    BlockAt p o (A.code o) →
    BlockTouched (spec := spec) w M p o A.len
      (NSerPre w enc lenR hb H R t v π acc (A.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v).length))

theorem Fig8TSerIT.detBT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {A : TSerI w enc lenR t π} (hT : Fig8TSerIT A)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool) (hc : BlockAt p o (A.code o)) :
    ∃ g, DetBT (spec := spec) w M p o A.len
      (NSerPre w enc lenR hb H R t v π acc (A.bits v).length) g
      (TWrPost w lenR acc (A.bits v)) (A.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v).length)) := by
  obtain ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v acc hc
  exact ⟨g, DetBT.of_detB_blockTouched hg (hT M p o hb H R v acc hc)⟩

theorem fig8OfNSerI_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {A : NSerI w enc lenR t π} (hA : NSerIT A) :
    Fig8TSerIT (ofNSerI A) :=
  hA

theorem fig8TserProd_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [false])} {B : TSerI w enc lenR u (π ++ [true])}
    (hA : NSerIT A) (hB : Fig8TSerIT B) :
    Fig8TSerIT (tserProd h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
  obtain ⟨_, h1⟩ := hA.detBT (spec := spec) M p o hb H R v.1 acc hb1
  have h1' := h1.mono
    (Pre' := NSerPre w enc lenR hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v.1 ++ B.bits v.2).length))
    (fun _ hc' => by
      obtain ⟨_, _, _, hr1, _⟩ := hc'.repr
      refine ⟨wrPre_mono hc'.wrPre (by simp), hc'.root, hc'.hpLeC,
        navIn_append _ _ _ _ false hc'.navIn (by simp; omega), ?_⟩
      rw [navFrom_append]; simpa using hr1)
    (fun _ _ _ hq => hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _)
    le_rfl
  obtain ⟨_, h2⟩ := hB.detBT (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
  have h12 := detBT_seq h1' h2
    (fun _ _ hc' hq1 => by
      obtain ⟨_, _, _, _, hr2⟩ := hc'.repr
      have hlen : (A.bits v.1 ++ B.bits v.2).length = (A.bits v.1).length + (B.bits v.2).length :=
        List.length_append
      exact nserPre_after_post h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC
        (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
        (by rw [navFrom_append]; simpa using hr2) hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by
      have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm
      rw [hrC]
      exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
  exact h12.toBlockTouched

theorem fig8TserOpt_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : TSerI w enc lenR t (π ++ [false])} (hA : Fig8TSerIT A) :
    Fig8TSerIT (tserOpt h13 A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hite⟩ := blockAt_app hc rfl
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hELen : (wrConst lenR true (o + (navCode π).length + 1) ++
      A.code (o + (navCode π).length + 1 + 12)).length = 12 + A.len := by
    simp [wrConst_length, A.code_length]
  have hTLen : (wrConst lenR false
      (o + (navCode π).length + (wrConst lenR true (o + (navCode π).length + 1) ++
        A.code (o + (navCode π).length + 1 + 12)).length + 2)).length = 12 :=
    wrConst_length _ _ _
  cases v with
  | none =>
      obtain ⟨_, h00⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR false acc _
        h13 hT
      have h0' := DetBT.len_eq (DetBT.of_detB_blockTouched h00
        (wrConst_blockTouched lenR h13 false acc _ hT)) hTLen
      have hI := detBT_ite_true (.eq rX rZ)
        (Pre := fun c => NSerPre w enc lenR hb H R (.opt t) none π acc 1 c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + 1))
        hbr hj h0'
        (fun c _ ⟨hc', hX⟩ => by
          have hrep : navFrom c.data.mem R π = 0 := hc'.repr
          simp [condHolds, hX, hrep, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => wrPre_goto _ hc'.wrPre)
        (fun _ _ _ => le_rfl)
      exact blockTouched_after_navSer h13 hnav
        (DetBT.len_eq hI (by simp [wrConst_length, A.code_length])).toBlockExitsTouched
  | some a =>
      obtain ⟨hE1, hE2⟩ := blockAt_app hE (wrConst_length lenR true _)
      obtain ⟨_, h10⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR true acc _
        h13 hE1
      have h1' := (DetBT.len_eq (DetBT.of_detB_blockTouched h10
        (wrConst_blockTouched lenR h13 true acc _ hE1)) (wrConst_length _ _ _)).mono
        (Pre' := NSerPre w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length))
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        (fun _ hc' => wrPre_mono hc'.wrPre (by omega))
        (fun _ _ _ hq => hq)
        (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by omega)) _)
        le_rfl
      obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p _ hb H R a (acc ++ [true]) hE2
      have h12 := detBT_seq h1' h2
        (fun c _ hc' hq1 => by
          obtain ⟨_, _, _, hr⟩ := hc'.repr
          exact nserPre_after_post h13
            (show WrPre w lenR acc ([true].length + (A.bits a).length) c from hc'.wrPre)
            hc'.root hc'.hpLeC
            (navIn_append _ _ _ _ false hc'.navIn (by simp; omega))
            (by rw [navFrom_append]; simpa using hr) hq1)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ hq1 => by
          have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm
          rw [hrC]
          exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
      have h12' := DetBT.len_eq h12 hELen.symm
      have hI := detBT_ite_false (.eq rX rZ)
        (Pre := fun c => NSerPre w enc lenR hb H R (.opt t) (some a) π acc
            (1 + (A.bits a).length) c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        hbr hj h12'
        (fun c _ ⟨hc', hX⟩ => by
          have hpos : 0 < navFrom c.data.mem R π := hc'.repr.1
          simp only [condHolds, decide_eq_false_iff_not, hX, hc'.wrPre.zero]; omega)
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        (fun _ _ _ => le_rfl)
      exact blockTouched_after_navSer h13 hnav (by
        simpa [tserOpt, Nat.add_comm 1] using
          (DetBT.len_eq hI (len' := 12 + A.len + 2 + 12)
            (by simp [wrConst_length, A.code_length])).toBlockExitsTouched)

/-- **`.list t` tail-position serializer (`tserList`) meets `Fig8TSerIT`** whenever `NSerIT A`. -/
theorem tserList_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (A : NSerI w enc regQ t [false]) (hA : NSerIT A)
    (hA_noRI : ∀ o, (A.code o).all
      (Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.noWriteReg rI) = true)
    (π : List Bool) :
    Fig8TSerIT (tserList A hA_noRI π) := by
  intro ι spec _ _ M p o hb H R l acc hc
  obtain ⟨hnav, hrest0⟩ := blockAt_app hc rfl
  obtain ⟨hpre, hrest1⟩ := blockAt_app hrest0 (rfl : tserListPre.length = 3)
  have hloopLen : (loopC (.eq rI rZ) (o + (navCode π).length + 3) (tserListStep A)).length =
      (12 + A.len + 3) + 2 := by
    simp [tserListStep, loopC_length, wrConst_length, A.code_length]; omega
  obtain ⟨hloop, hfin⟩ := blockAt_app hrest1 hloopLen
  have hloop' : BlockAt p (o + (navCode π).length + 3)
      (loopC (.eq rI rZ) (o + (navCode π).length + 3) (tserListStep A)) := hloop
  have hfin' : BlockAt p (o + (navCode π).length + 3 + ((12 + A.len + 3) + 2))
      (wrConst regQ false (o + (navCode π).length + 3 + ((12 + A.len + 3) + 2))) := hfin
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop'
  have hbodyLen : (tserListStep A (o + (navCode π).length + 3 + 1)).length = 12 + A.len + 3 := by
    simp [tserListStep, wrConst_length, A.code_length]; omega
  rw [hbodyLen] at hbr hj
  set oL := o + (navCode π).length + 3
  obtain ⟨hb1, hbr1⟩ := blockAt_app hbody (wrConst_length regQ true (oL + 1))
  obtain ⟨hb2, hb3⟩ := blockAt_app hbr1 (A.code_length (oL + 1 + 12))
  have hP := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    tserListPre (o + (navCode π).length)
    (Pre := fun c => NSerPre w enc regQ hb H R (.list t) l π acc (encodeListBits A.bits l).length c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + (encodeListBits A.bits l).length))
    hpre
    (fun c ⟨hc', hX⟩ => by
      have hxH := hc'.repr.2.2.1
      have hf1 : Fits w (c.data.regs rX + 1) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by rw [hX]; omega) hc'.fitsH
      simp [tserListPre, SafeAll, Safe, exec, RAMBinOp.eval, hc'.wrPre.one, hf1])
    (fun c ⟨hc', hX⟩ => by
      have hxH := hc'.repr.2.2.1
      have hHC := hc'.hpLeC
      simp +decide [tserListPre, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
        RAMBinOp.eval, hc'.wrPre.one, hX]
      omega)) (rfl : _ = 3)).mono
    (fun _ h => h)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ => le_rfl) le_rfl
  let PreLoop : RAMCfg numRegs → Prop := fun d => ∃ p0 : Nat,
    WrPre w regQ acc (encodeListBits A.bits l).length d ∧
    H ≤ d.data.regs rC ∧
    d.data.regs rI = l.length ∧
    d.data.regs rR = cellPtr d.data.mem p0 0 ∧
    (∀ k (hk : k < l.length),
      hb ≤ cellPtr d.data.mem p0 k ∧ cellPtr d.data.mem p0 k + 2 ≤ H ∧
      Repr w enc hb H d.data.mem t (l.get ⟨k, hk⟩) (d.data.mem (cellPtr d.data.mem p0 k)))
  let tBk : Nat → Nat := fun k =>
    if hk : k + 1 ≤ l.length then
      16 + A.time (l.get ⟨l.length - (k + 1), by omega⟩) + 3
    else 19
  have hRest : ∃ gRest, DetBT (spec := spec) w M p oL (((12 + A.len + 3) + 2) + 12)
      PreLoop gRest (fun _ _ => True) (loopT tBk l.length + 16)
      (fun d => d.data.regs rC + wordsFor w (acc.length + (encodeListBits A.bits l).length)) := by
    refine detBT_point _ _ _ (fun d0 _ hd0 => ?_)
    set m0 := d0.data.mem
    set r0 := d0.data.regs
    set B₀ := r0 rC + wordsFor w (acc.length + (encodeListBits A.bits l).length) with hB₀
    let preBits : Nat → List Bool := fun k =>
      (l.take (l.length - k)).flatMap (fun x => true :: A.bits x)
    let remBits : Nat → List Bool := fun k => encodeListBits A.bits (l.drop (l.length - k))
    have hSplitBits : ∀ k, k ≤ l.length →
        preBits k ++ remBits k = encodeListBits A.bits l := by
      intro k _
      have htd : l.take (l.length - k) ++ l.drop (l.length - k) = l := List.take_append_drop _ _
      dsimp only [preBits, remBits]
      conv_rhs => rw [← htd]
      clear htd
      induction (l.take (l.length - k)) with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.flatMap_cons, List.cons_append, encodeListBits, List.append_assoc]
          rw [ih]
    let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
      ∃ p0 : Nat,
        k ≤ l.length ∧
        WrPre w regQ (acc ++ preBits k) (remBits k).length c ∧
        H ≤ r0 rC ∧
        c.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ preBits k)) ∧
        c.data.regs rI = k ∧
        c.data.regs rR = cellPtr m0 p0 (l.length - k) ∧
        (∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ regQ →
          c.data.regs i = r0 i) ∧
        (∀ j (hj : j < l.length),
          hb ≤ cellPtr m0 p0 j ∧ cellPtr m0 p0 j + 2 ≤ H ∧
          Repr w enc hb H m0 t (l.get ⟨j, hj⟩) (m0 (cellPtr m0 p0 j)))
    have hBodyAll : ∀ k, ∃ gBk,
        DetBT (spec := spec) w M p (oL + 1) (12 + A.len + 3)
          (Inv (k + 1)) gBk (fun _ c' => Inv k c') (tBk k) (fun _ => B₀) := by
      intro k
      by_cases hkLe : k + 1 ≤ l.length
      · have hk : l.length - (k + 1) < l.length := by omega
        let idx := l.length - (k + 1)
        let elem := l.get ⟨idx, hk⟩
        let accK := acc ++ preBits (k + 1)
        have hremDrop : l.drop (l.length - (k + 1)) = elem :: l.drop (l.length - k) := by
          have h1' : l.length - k = (l.length - (k + 1)) + 1 := by omega
          rw [h1', ← List.cons_getElem_drop_succ (h := hk)]
          rfl
        have hremLen : (remBits (k + 1)).length = 1 + (A.bits elem).length + (remBits k).length := by
          dsimp only [remBits]
          rw [hremDrop, encodeListBits, List.length_cons, List.length_append]
          omega
        have hpreStep : preBits k = preBits (k + 1) ++ (true :: A.bits elem) := by
          dsimp only [preBits]
          have h1' : l.length - k = idx + 1 := by omega
          rw [h1', List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
            List.flatMap_append, List.flatMap_singleton]
          rfl
        obtain ⟨g1, h10⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) regQ true
          accK (oL + 1) regQ_ge13 hb1
        have h1k := Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.det_keep_reg
          (reg := rI) hb1
          (by rfl)
          (DetB.len_eq h10 (wrConst_length _ _ _).symm)
        rw [wrConst_length] at h1k
        have h1bt := DetBT.of_detB_blockTouched h1k
          (by simpa [wrConst_length] using wrConst_blockTouched regQ regQ_ge13 true accK (oL + 1) hb1)
        have h1' := h1bt.mono (Pre' := Inv (k + 1))
          (Q' := fun c c1 => Inv (k + 1) c ∧ WrPost w regQ accK [true] c c1 ∧
            c1.data.regs rI = c.data.regs rI)
          (B' := fun _ => B₀)
          (fun _ ⟨_, _, hW, _⟩ => wrPre_mono hW (by omega))
          (fun _ _ hcI hq => ⟨hcI, hq⟩)
          (fun c _ ⟨_, _, _, _, _, _, _, hfr, _⟩ => by
            have hrC0 : c.data.regs rC = r0 rC :=
              hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)
            have heqL : accK.length + 1 ≤ acc.length + (encodeListBits A.bits l).length := by
              rw [← hSplitBits (k + 1) hkLe, List.length_append]
              rw [List.length_append, hremLen]
              omega
            rw [hrC0, hB₀]
            exact Nat.add_le_add_left (wordsFor_mono heqL) _)
          le_rfl
        obtain ⟨g2, h2⟩ := Computational.Proofs.WordRAM.Compile.Touched.MacroWord.detBT_param
          (spec := spec) (w := w) (M := M) (p := p)
          (o := oL + 1 + 12) (len := A.len) (t := A.time elem)
          (fun c1 => NSerPre w enc regQ hb H (c1.data.regs rR) t elem [false] (accK ++ [true])
            (A.bits elem).length c1)
          (fun c1 => c1.data.regs rR)
          (fun Rcur c1 => NSerPre w enc regQ hb H Rcur t elem [false] (accK ++ [true])
            (A.bits elem).length c1 ∧ c1.data.regs rR = Rcur)
          (fun c1 c2 => WrPost w regQ (accK ++ [true]) (A.bits elem) c1 c2 ∧
            c2.data.regs rI = c1.data.regs rI)
          (fun c1 => c1.data.regs rC + wordsFor w ((accK ++ [true]).length + (A.bits elem).length))
          (fun _ h => ⟨h, rfl⟩)
          (fun Rcur => by
            obtain ⟨gA, hA0⟩ := A.ok (spec := spec) M p (oL + 1 + 12) hb H Rcur elem
              (accK ++ [true]) hb2
            have hAk := Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.det_keep_reg
              (reg := rI) hb2 (hA_noRI _) (DetB.len_eq hA0 (A.code_length _).symm)
            rw [A.code_length] at hAk
            have hAbt := DetBT.of_detB_blockTouched hAk
              (hA M p (oL + 1 + 12) hb H Rcur elem (accK ++ [true]) hb2)
            exact ⟨gA, hAbt.mono (fun _ h => h.1) (fun _ _ _ hq _ => hq) (fun _ _ _ => le_rfl) le_rfl⟩)
        have h3 := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
          [.bin .add rD rR rONE, .load rR rD, .bin .sub rI rI rONE] ((oL + 1) + (12 + A.len))
          (Pre := fun c2 => c2.data.regs rONE = 1 ∧ c2.data.regs rR + 2 ≤ H ∧ Fits w H ∧
            1 ≤ c2.data.regs rI ∧ Fits w (c2.data.regs rI) ∧ H ≤ r0 rC)
          (B := fun _ => B₀)
          (by rw [← Nat.add_assoc (oL + 1) 12 A.len]; exact hb3)
          (fun c2 ⟨h1o, hRH, hfH, hI1, hfI, _⟩ => by
            have hfR1 : Fits w (c2.data.regs rR + 1) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfH
            have hfSub : Fits w (c2.data.regs rI - 1) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfI
            simp [SafeAll, Safe, exec, RAMBinOp.eval, h1o, hfR1, hfSub])
          (fun c2 ⟨h1o, hRH, _, _, _, hHC⟩ => by
            simp +decide [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
              RAMBinOp.eval, h1o]
            simp only [hB₀]; omega)) (rfl : _ = 3)).mono
          (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) le_rfl
        have h12 := detBT_seq h1' h2
          (fun c _ _ ⟨⟨p0, _, hW, hHC, hm0, _, hRk, hfr, hcells⟩, hq1, _⟩ => by
            set c1 := g1 c
            have hW1 : WrPre w regQ (accK ++ [true]) ((A.bits elem).length + (remBits k).length) c1 :=
              wrPre_after_post regQ_ge13
                (show WrPre w regQ accK (([true]).length + ((A.bits elem).length + (remBits k).length)) c by
                  simpa [accK, hremLen, Nat.add_assoc] using hW) hq1
            have hrC1 : c1.data.regs rC = r0 rC := by
              rw [hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide), hfr rC (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)]
            have hrR1 : c1.data.regs rR = cellPtr m0 p0 idx := by
              rw [hq1.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide), hRk]
            have hm1 : c1.data.mem = writeWords m0 (r0 rC) (packBits w (accK ++ [true])) := by
              rw [hq1.2.1, hm0, hfr rC (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)]
              exact writeWords_writeWords_le _ _ (packBits_length_mono hW.wpos (by simp [accK]))
            have hag1 : AgreeOn hb H m0 c1.data.mem := fun a _ ha => by
              rw [hm1, writeWords_below _ _ _ (by omega)]
            obtain ⟨_, _, hRelem⟩ := hcells idx hk
            have hm1_cp : c1.data.mem (cellPtr m0 p0 idx) = m0 (cellPtr m0 p0 idx) := by
              rw [hm1, writeWords_below _ _ _ (by omega)]
            refine ⟨wrPre_mono hW1 (by omega), rfl, by rw [hrC1]; exact hHC, ?_, ?_⟩
            · simp [NavIn, hrR1]; omega
            · simp only [navFrom, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hrR1, hm1_cp]
              exact Repr_stable w enc hag1 t elem _ hRelem)
          (fun _ _ _ => le_rfl)
          (fun c _ _ ⟨⟨_, _, _, _, _, _, _, hfr, _⟩, hq1, _⟩ => by
            have hrC1 : (g1 c).data.regs rC = r0 rC := by
              rw [hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide), hfr rC (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)]
            have heqL : (accK ++ [true]).length + (A.bits elem).length ≤
                acc.length + (encodeListBits A.bits l).length := by
              rw [← hSplitBits (k + 1) hkLe, List.length_append]
              rw [List.length_append, List.length_append, hremLen]
              simp only [List.length_singleton]; omega
            rw [hrC1, hB₀]
            exact Nat.add_le_add_left (wordsFor_mono heqL) _)
        have h123 := detBT_seq h12 h3
          (fun c _ _ ⟨⟨⟨p0, _, hW, hHC, _, hIk, hRk, hfr, hcells⟩, hq1, hI1⟩, hq2, hI2⟩ => by
            set c2 := g2 (g1 c)
            have hr1_2 : c2.data.regs rONE = 1 := by
              rw [hq2.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide), hq1.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)]
              exact hW.one
            have hrR_2 : c2.data.regs rR = cellPtr m0 p0 idx := by
              rw [hq2.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide), hq1.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide), hRk]
            have hrC_0 : c.data.regs rC = r0 rC :=
              hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)
            have hfH : Fits w H := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hW.fit
            have hrI_2 : c2.data.regs rI = k + 1 := by rw [hI2, hI1, hIk]
            have hll : l.length ≤ (acc ++ encodeListBits A.bits l).length := by
              rw [← hSplitBits (k + 1) hkLe, List.length_append, List.length_append]
              have h1l : (l.take idx).length ≤ (preBits (k + 1)).length := by
                dsimp only [preBits]
                clear *-
                induction (l.take idx) with
                | nil => simp
                | cons _ _ ih => simp [List.flatMap_cons]; omega
              have h2l : (l.drop idx).length ≤ (remBits (k + 1)).length := by
                dsimp only [remBits]
                clear *-
                induction (l.drop idx) with
                | nil => simp [encodeListBits]
                | cons _ _ ih => simp [encodeListBits]; omega
              have hsum : (l.take idx).length + (l.drop idx).length = l.length := by
                rw [← List.length_append, List.take_append_drop]
              omega
            have hfI : Fits w (k + 1) := by
              have hfitAll : Fits w (c.data.regs rC + (acc ++ preBits (k + 1)).length +
                  (remBits (k + 1)).length) := hW.fit
              have heqL : (acc ++ preBits (k + 1)).length + (remBits (k + 1)).length =
                  (acc ++ encodeListBits A.bits l).length := by
                rw [← List.length_append, List.append_assoc, hSplitBits (k + 1) hkLe]
              exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfitAll
            exact ⟨hr1_2, by rw [hrR_2]; exact (hcells idx hk).2.1, hfH, by rw [hrI_2]; omega,
              by rw [hrI_2]; exact hfI, hHC⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        refine ⟨_, (DetBT.len_eq h123 (by omega : 12 + A.len + 3 = 12 + A.len + 3)).mono
          (fun _ h => h)
          (fun c _ _ ⟨⟨⟨⟨p0, _, hW, hHC, hm0, hIk, hRk, hfr, hcells⟩, hq1, hI1⟩, hq2, hI2⟩, rfl⟩ => ?_)
          (fun _ _ _ => le_rfl)
          (by dsimp only [tBk, elem, idx, List.length]; split_ifs; omega)⟩
        set c2 := g2 (g1 c)
        have hq12 := wrPost_trans regQ_ge13 hW.wpos hq1 hq2
        have hW2 : WrPre w regQ (acc ++ preBits k) (remBits k).length c2 := by
          have hW' := wrPre_after_post regQ_ge13
            (show WrPre w regQ accK (([true] ++ A.bits elem).length + (remBits k).length) c from
              wrPre_mono hW (by simp [hremLen]))
            hq12
          simpa only [accK, hpreStep, List.append_assoc, List.cons_append, List.nil_append] using hW'
        have hr1_2 : c2.data.regs rONE = 1 := by
          rw [hq12.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)]
          exact hW.one
        have hrR_2 : c2.data.regs rR = cellPtr m0 p0 idx := by
          rw [hq12.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hRk]
        have hrI_2 : c2.data.regs rI = k + 1 := by rw [hI2, hI1, hIk]
        have hm2 : c2.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ preBits k)) := by
          rw [hq12.2.1, hm0, hfr rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), hpreStep]
          simp only [accK, List.append_assoc, List.cons_append, List.nil_append]
          exact writeWords_writeWords_le _ _ (packBits_length_mono hW.wpos (by simp))
        have hm2_next : c2.data.mem (cellPtr m0 p0 idx + 1) = m0 (cellPtr m0 p0 idx + 1) := by
          have hcp2 := (hcells idx hk).2.1
          rw [hm2, writeWords_below _ _ _ (by omega)]
        have hcpStep : cellPtr m0 p0 (l.length - k) = m0 (cellPtr m0 p0 idx + 1) := by
          have h1l : l.length - k = idx + 1 := by omega
          rw [h1l]
          have hAux : ∀ (n q0 : Nat), cellPtr m0 q0 (n + 1) = m0 (cellPtr m0 q0 n + 1) := by
            intro n
            induction n with
            | zero => intro _; rfl
            | succ n ih => intro q0; exact ih (m0 (q0 + 1))
          exact hAux idx p0
        refine ⟨p0, by omega, ?_, hHC, by simpa [exec] using hm2, ?_, ?_, ?_, hcells⟩
        · obtain ⟨hw0, ho0, hz0, hwr0, hwd0, hl0, hf0⟩ := hW2
          exact ⟨hw0, by simpa [exec, rD, rR, rI, rONE] using ho0,
            by simpa [exec, rD, rR, rI, rZ] using hz0,
            by simpa [exec, rD, rR, rI, rWR] using hwr0,
            by simpa [exec, rD, rR, rI, rC] using hwd0,
            by simpa [exec, rD, rR, rI, regQ] using hl0,
            by simpa [exec, rD, rR, rI, rC] using hf0⟩
        · simp [exec, RAMBinOp.eval, hrI_2, hr1_2]
        · simp [exec, RAMBinOp.eval, hrR_2, hr1_2, hm2_next, hcpStep]
        · intro i i1 i2 i3 i4 i5 i6 i7 i8
          have he : (execs [.bin .add rD rR rONE, .load rR rD, .bin .sub rI rI rONE] c2).data.regs i =
              c2.data.regs i := by simp [exec, i3, i4, i7]
          rw [he, hq12.2.2 i i1 i2 i3 i4 i5 i6 i8, hfr i i1 i2 i3 i4 i5 i6 i7 i8]
      · exact ⟨id, (detBT_vac (spec := spec) (w := w) (M := M) (p := p)
          (oL + 1) (12 + A.len + 3) (tBk k) id (fun _ _ => Inv k _) (fun _ => B₀)).mono
          (fun _ ⟨_, hkLe', _⟩ => absurd hkLe' hkLe) (fun _ _ _ h => h) (fun _ _ _ => le_rfl) le_rfl⟩
    obtain ⟨gLoop, hLoop⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p)
      (o := oL) (lb := 12 + A.len + 3) tBk (.eq rI rZ) Inv (fun c => c.data.regs rI) B₀
      hbr hj
      (fun _ _ pc' ⟨p0, hk, hW, hHC, hm, hI, hR', hfr, hc'⟩ =>
        ⟨p0, hk, wrPre_goto pc' hW, hHC, hm, hI, hR', hfr, hc'⟩)
      (fun _ _ ⟨_, _, hW, _, _, hI0, _⟩ => by simp [condHolds, hI0, hW.zero])
      (fun _ _ _ ⟨_, _, hW, _, _, hIS, _⟩ => by simp [condHolds, hIS, hW.zero])
      (fun _ _ ⟨_, _, _, _, _, hIS, _⟩ => hIS)
      hBodyAll l.length
    let accEnd := acc ++ preBits 0
    obtain ⟨_, hNil0⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) regQ false
      accEnd (oL + ((12 + A.len + 3) + 2)) regQ_ge13 hfin'
    have hNil := (DetBT.len_eq (DetBT.of_detB_blockTouched hNil0
      (wrConst_blockTouched regQ regQ_ge13 false accEnd _ hfin'))
      (wrConst_length regQ false _)).mono
      (Pre' := Inv 0) (Q' := fun _ _ => True) (B' := fun _ => B₀)
      (fun _ ⟨_, _, hW, _⟩ =>
        wrPre_mono (by simpa [accEnd, remBits, Nat.sub_zero, List.drop_length,
          encodeListBits] using hW) (by simp))
      (fun _ _ _ _ => trivial)
      (fun c _ ⟨_, _, _, _, _, _, _, hfr, _⟩ => by
        have hrC0 : c.data.regs rC = r0 rC :=
          hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)
        have heqL : accEnd.length + 1 = acc.length + (encodeListBits A.bits l).length := by
          have hs0 := hSplitBits 0 (Nat.zero_le _)
          dsimp only [remBits] at hs0
          simp only [Nat.sub_zero, List.drop_length, encodeListBits] at hs0
          dsimp only [accEnd]
          rw [List.length_append, ← hs0, List.length_append, List.length_singleton]
          omega
        rw [hrC0, heqL, hB₀])
      le_rfl
    have hLN := detBT_seq hLoop hNil (fun _ _ _ h => h)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    refine ⟨_, hLN.mono (fun c ec => ?_) (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl⟩
    subst ec
    obtain ⟨p0, hW0, hHC0, hI0, hR0, hcells0⟩ := hd0
    refine ⟨p0, le_rfl, ?_, hHC0, ?_, hI0, by simpa [Nat.sub_self] using hR0,
      fun _ _ _ _ _ _ _ _ _ => rfl, hcells0⟩
    · simpa [preBits, remBits, Nat.sub_self] using hW0
    · simp only [preBits, Nat.sub_self, List.take_zero, List.flatMap_nil, List.append_nil]
      exact (Computational.Proofs.WordRAM.Native.BitsWrAux.writeWords_self hW0.words).symm
  obtain ⟨_, hR'⟩ := hRest
  have hPR := detBT_seq hP hR'
    (fun c _ ⟨hc', hX⟩ rfl => by
      obtain ⟨_, _, hxH, hlenEq, _, hcells⟩ := hc'.repr
      refine ⟨c.data.mem (navFrom c.data.mem R π + 1),
        ⟨hc'.wrPre.wpos,
         by simpa [tserListPre, exec, rI, rD, rR, rONE] using hc'.wrPre.one,
         by simpa [tserListPre, exec, rI, rD, rR, rZ] using hc'.wrPre.zero,
         by simpa [tserListPre, exec, rI, rD, rR, rWR] using hc'.wrPre.wr,
         by simpa [tserListPre, exec] using hc'.wrPre.words,
         by simpa [tserListPre, exec, rI, rD, rR, regQ] using hc'.wrPre.len,
         by simpa [tserListPre, exec, rI, rD, rR, rC] using hc'.wrPre.fit⟩,
        by simpa [tserListPre, exec, rI, rD, rR, rC] using hc'.hpLeC,
        by simp [tserListPre, exec, hX, hlenEq],
        by simp [tserListPre, exec, RAMBinOp.eval, hc'.wrPre.one, hX, cellPtr],
        by simpa [tserListPre, exec] using hcells⟩)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ rfl => by simp [tserListPre, exec, rI, rD, rR, rC])
  exact blockTouched_after_navSer regQ_ge13 hnav (by
    simpa [tserList, Nat.add_assoc] using hPR.toBlockExitsTouched)

/-- `fsRecvStTSer` meets `Fig8TSerIT`. -/
theorem fsRecvStTSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) (π : List Bool) :
    Fig8TSerIT (fsRecvStTSer (ℓ := ℓ) (Pt := Pt) w π) :=
  fig8TserProd_t regQ_ge13
    (Computational.Proofs.WordRAM.Compile.Touched.Queries.sessFlatSer_t regQ_ge13 BV256 rfl
      (π ++ [false]))
    (fig8TserProd_t regQ_ge13
      (Computational.Proofs.WordRAM.Compile.Touched.Queries.sessFlatSer_t regQ_ge13 .nat rfl
        ((π ++ [true]) ++ [false]))
      (tserList_t (flatNSer w (.prod .nat BV256) rfl [false])
        (Computational.Proofs.WordRAM.Compile.Touched.Queries.sessFlatSer_t regQ_ge13
          (.prod .nat BV256) rfl [false])
        (flatSer_noWrite_rI (.prod .nat BV256) rfl [false])
        ((π ++ [true]) ++ [true])))

/-- **`optRecvSer` meets `Fig8TSerIT`.** -/
theorem optRecvSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) :
    Fig8TSerIT (optRecvSer (ℓ := ℓ) (Pt := Pt) w) :=
  fig8TserOpt_t regQ_ge13 (fsRecvStTSer_t w [false])

/-! ### 2b.3 `TSer4T`, `tblLookupCode_blockTouched`, `tser4TblPrefixRest_t`, & `fig8SmRTSer_t` -/

/-- Touched-address sidecar predicate for `Fig8PhaseCodecs.TSer4`: touches strictly below
`c.data.regs rC + wordsFor w (acc.length + (A.bits v).length)` under `NSerPre4` (since scratch
words `[H, H + 4)` satisfy `H + 4 ≤ c.data.regs rC`). -/
@[expose] def TSer4T {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (A : TSer4 w enc lenR t π) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool),
    BlockAt p o (A.code o) →
    BlockTouched (spec := spec) w M p o A.len
      (NSerPre4 w enc lenR hb H R t v π acc (A.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v).length))

theorem TSer4T.detBT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {A : TSer4 w enc lenR t π} (hT : TSer4T A)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool) (hc : BlockAt p o (A.code o)) :
    ∃ g, DetBT (spec := spec) w M p o A.len
      (NSerPre4 w enc lenR hb H R t v π acc (A.bits v).length) g
      (TWrPost4 w H lenR acc (A.bits v)) (A.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v).length)) := by
  obtain ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v acc hc
  exact ⟨g, DetBT.of_detB_blockTouched hg (hT M p o hb H R v acc hc)⟩

private theorem blockTouched_after_navSer4 {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {p : RAMProgram numRegs} (h13 : 13 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc : List Bool} {m o L : Nat} (hnav : BlockAt p o (navCode π))
    (hrest : BlockExitsTouched (spec := spec) w M p (o + (navCode π).length) L
      (fun c => NSerPre4 w enc lenR hb H R t v π acc m c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m))) :
    BlockTouched (spec := spec) w M p o ((navCode π).length + L)
      (NSerPre4 w enc lenR hb H R t v π acc m)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m)) := by
  have hSA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCode π) o hnav).mono'
    (Pre' := NSerPre4 w enc lenR hb H R t v π acc m) (Q' := fun _ _ => True)
    (fun _ hc => navCode_safe w H hc.base.fitsH π _ hc.base.wrPre.one (hc.base.root ▸ hc.base.navIn))
    (fun _ _ _ q => q) le_rfl
  have hTA := simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) (navCode π)
    (Pre := NSerPre4 w enc lenR hb H R t v π acc m)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + m)) hnav
    (Computational.Proofs.WordRAM.Compile.Touched.MacroWord.navCode_isSimpleAll π)
    (fun _ _ hc => Computational.Proofs.WordRAM.Compile.Touched.MacroWord.navCode_instrsTouchedBelow
      π hc.base.wrPre.one (hc.base.root ▸ hc.base.navIn)
      (le_trans hc.base.hpLeC (Nat.le_add_right _ _)))
  refine (blockExitsTouched_seq_of_left hSA hTA hrest (fun _ _ _ => le_rfl) ?_).toBlockTouched
  rintro c _ _ hc _ ⟨rfl, -⟩
  have hd := navCode_data π c hc.base.wrPre.one
  obtain ⟨hb', hX⟩ := nserPre_after_nav h13 hc.base
  refine ⟨⟨⟨hb', by simpa [hd, rX, regHp] using hc.hpEq,
    by simpa [hd, rX, rC] using hc.hp4LeC⟩, hX⟩, ?_⟩
  simp [hd, rX, rC]

theorem ofTSerI_t4 {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {A : TSerI w enc lenR t π}
    (hA : Fig8TSerIT A) :
    TSer4T (ofTSerI A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  exact (hA (spec := spec) M p o hb H R v acc hc).mono (fun _ _ h => h.base) (fun _ _ _ => le_rfl)

theorem ofNSerI_t4 {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {A : NSerI w enc lenR t π} (hA : NSerIT A) :
    TSer4T (ofTSerI (ofNSerI A)) :=
  ofTSerI_t4 (fig8OfNSerI_t hA)

theorem tser4Prod_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [false])} {B : TSer4 w enc lenR u (π ++ [true])}
    (hA : NSerIT A) (hB : TSer4T B) :
    TSer4T (tser4Prod h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
  obtain ⟨_, h1⟩ := hA.detBT (spec := spec) M p o hb H R v.1 acc hb1
  have h1' := h1.mono
    (Pre' := NSerPre4 w enc lenR hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v.1 ++ B.bits v.2).length))
    (fun _ hc' => by
      obtain ⟨_, _, _, hr1, _⟩ := hc'.base.repr
      refine ⟨wrPre_mono hc'.base.wrPre (by simp), hc'.base.root, hc'.base.hpLeC,
        navIn_append _ _ _ _ false hc'.base.navIn (by simp; omega), ?_⟩
      rw [navFrom_append]; simpa using hr1)
    (fun _ _ _ hq => hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _)
    le_rfl
  obtain ⟨_, h2⟩ := hB.detBT (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
  have h12 := detBT_seq h1' h2
    (fun _ _ hc' hq1 => by
      obtain ⟨_, _, _, _, hr2⟩ := hc'.base.repr
      have hlen : (A.bits v.1 ++ B.bits v.2).length = (A.bits v.1).length + (B.bits v.2).length :=
        List.length_append
      have hbase := nserPre_after_post h13 (hlen ▸ hc'.base.wrPre) hc'.base.root hc'.base.hpLeC
        (navIn_append _ _ _ _ true hc'.base.navIn (by simp; omega))
        (by rw [navFrom_append]; simpa using hr2) hq1
      have hrHp := hq1.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm
      have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm
      exact ⟨hbase, hrHp.trans hc'.hpEq, hrC ▸ hc'.hp4LeC⟩)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by
      have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm
      rw [hrC]
      exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
  exact h12.toBlockTouched

theorem tser4Opt_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : TSer4 w enc lenR t (π ++ [false])} (hA : TSer4T A) :
    TSer4T (tser4Opt h13 A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hite⟩ := blockAt_app hc rfl
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hELen : (wrConst lenR true (o + (navCode π).length + 1) ++
      A.code (o + (navCode π).length + 1 + 12)).length = 12 + A.len := by
    simp [wrConst_length, A.code_length]
  have hTLen : (wrConst lenR false
      (o + (navCode π).length + (wrConst lenR true (o + (navCode π).length + 1) ++
        A.code (o + (navCode π).length + 1 + 12)).length + 2)).length = 12 :=
    wrConst_length _ _ _
  cases v with
  | none =>
      obtain ⟨_, h00⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR false acc _
        h13 hT
      have h0' := DetBT.len_eq (DetBT.of_detB_blockTouched h00
        (wrConst_blockTouched lenR h13 false acc _ hT)) hTLen
      have hI := detBT_ite_true (.eq rX rZ)
        (Pre := fun c => NSerPre4 w enc lenR hb H R (.opt t) none π acc 1 c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + 1))
        hbr hj h0'
        (fun c _ ⟨hc', hX⟩ => by
          have hrep : navFrom c.data.mem R π = 0 := hc'.base.repr
          simp [condHolds, hX, hrep, hc'.base.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => wrPre_goto _ hc'.base.wrPre)
        (fun _ _ _ => le_rfl)
      exact blockTouched_after_navSer4 h13 hnav
        (DetBT.len_eq hI (by simp [wrConst_length, A.code_length])).toBlockExitsTouched
  | some a =>
      obtain ⟨hE1, hE2⟩ := blockAt_app hE (wrConst_length lenR true _)
      obtain ⟨_, h10⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR true acc _
        h13 hE1
      have h1' := (DetBT.len_eq (DetBT.of_detB_blockTouched h10
        (wrConst_blockTouched lenR h13 true acc _ hE1)) (wrConst_length _ _ _)).mono
        (Pre' := NSerPre4 w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length))
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        (fun _ hc' => wrPre_mono hc'.base.wrPre (by omega))
        (fun _ _ _ hq => hq)
        (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by omega)) _)
        le_rfl
      obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p _ hb H R a (acc ++ [true]) hE2
      have h12 := detBT_seq h1' h2
        (fun c _ hc' hq1 => by
          obtain ⟨_, _, _, hr⟩ := hc'.base.repr
          have hbase := nserPre_after_post h13
            (show WrPre w lenR acc ([true].length + (A.bits a).length) c from hc'.base.wrPre)
            hc'.base.root hc'.base.hpLeC
            (navIn_append _ _ _ _ false hc'.base.navIn (by simp; omega))
            (by rw [navFrom_append]; simpa using hr) hq1
          have hrHp := hq1.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm
          have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm
          exact ⟨hbase, hrHp.trans hc'.hpEq, hrC ▸ hc'.hp4LeC⟩)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ hq1 => by
          have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm
          rw [hrC]
          exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
      have h12' := DetBT.len_eq h12 hELen.symm
      have hI := detBT_ite_false (.eq rX rZ)
        (Pre := fun c => NSerPre4 w enc lenR hb H R (.opt t) (some a) π acc
            (1 + (A.bits a).length) c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        hbr hj h12'
        (fun c _ ⟨hc', hX⟩ => by
          have hpos : 0 < navFrom c.data.mem R π := hc'.base.repr.1
          simp only [condHolds, decide_eq_false_iff_not, hX, hc'.base.wrPre.zero]; omega)
        (fun _ _ ⟨hc', _⟩ => ⟨hc'.base.goto_pc _, hc'.hpEq, hc'.hp4LeC⟩)
        (fun _ _ _ => le_rfl)
      exact blockTouched_after_navSer4 h13 hnav (by
        simpa [tser4Opt, Nat.add_comm 1] using
          (DetBT.len_eq hI (len' := 12 + A.len + 2 + 12)
            (by simp [wrConst_length, A.code_length])).toBlockExitsTouched)

theorem tser4UntaggedSum_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : TSer4 w enc lenR t (π ++ [true])} {B : TSer4 w enc lenR u (π ++ [true])}
    (hA : TSer4T A) (hB : TSer4T B) :
    TSer4T (tser4UntaggedSum h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hL, hite⟩ := blockAt_app
    (show BlockAt p (o + (navCode π).length)
      ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1)
        (fun o' => B.code o') (fun o' => A.code o')) from hrest) rfl
  rw [Nat.add_assoc] at hite
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  rw [B.code_length, A.code_length] at hj
  rw [B.code_length] at hbr hT
  set mBits : Nat := match v with | .inl a => (A.bits a).length | .inr b => (B.bits b).length
  have hLoad := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.load rT rX] _
    (Pre := fun c => NSerPre4 w enc lenR hb H R (.sum t u) v π acc mBits c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hL
    (fun _ _ => by simp [SafeAll, Safe])
    (fun c ⟨hc', hX⟩ => by
      have hxH : navFrom c.data.mem R π + 2 ≤ H := by
        cases v <;> exact hc'.base.repr.2.2.1
      have hHC := hc'.hp4LeC
      simp [InstrsTouchedBelow, InstrTouchedBelow, hX]; omega)) (rfl : _ = 1)
  have hLoadPre : ∀ c,
      NSerPre4 w enc lenR hb H R (.sum t u) v π acc mBits c →
      c.data.regs rX = navFrom c.data.mem R π →
      NSerPre4 w enc lenR hb H R (.sum t u) v π acc mBits (execs [RAMInstr.load rT rX] c) ∧
      (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R π) := by
    intro c hc' hX
    have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
    exact ⟨⟨⟨⟨hc'.base.wrPre.wpos, by simp [exec, hc'.base.wrPre.one],
      by simp [exec, hc'.base.wrPre.zero], by simp [exec, hc'.base.wrPre.wr],
      by simpa [exec] using hc'.base.wrPre.words,
      by simp [exec, hneL, hc'.base.wrPre.len],
      by simpa [exec] using hc'.base.wrPre.fit⟩,
      by simp [exec, hc'.base.root], by simpa [exec] using hc'.base.hpLeC,
      by simpa [exec] using hc'.base.navIn, by simpa [exec] using hc'.base.repr⟩,
      by simpa [exec, rT, regHp] using hc'.hpEq,
      by simpa [exec, rT, rC] using hc'.hp4LeC⟩,
      by simp [exec, hX]⟩
  cases v with
  | inl a =>
      obtain ⟨_, hA0⟩ := hA.detBT (spec := spec) M p _ hb H R a acc hT
      have hI := detBT_ite_true (.eq rT rZ)
        (Pre := fun c => NSerPre4 w enc lenR hb H R (.sum t u) (.inl a) π acc (A.bits a).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits a).length))
        hbr hj hA0
        (fun c _ ⟨hc', hT0⟩ => by
          have htag : c.data.mem (navFrom c.data.mem R π) = 0 := hc'.base.repr.2.2.2.1
          simp [condHolds, hT0, htag, hc'.base.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => by
          obtain ⟨_, _, _, _, hr⟩ := hc'.base.repr
          refine ⟨⟨wrPre_goto _ hc'.base.wrPre, hc'.base.root, hc'.base.hpLeC,
            navIn_append _ _ _ _ true hc'.base.navIn (by simp; omega), ?_⟩,
            hc'.hpEq, hc'.hp4LeC⟩
          rw [navFrom_append]; simpa using hr)
        (fun _ _ _ => le_rfl)
      have hLI := detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec, mBits])
      exact blockTouched_after_navSer4 h13 hnav (by
        simpa [tser4UntaggedSum, mBits] using
          (DetBT.len_eq hLI (len' := 1 + (B.len + 2 + A.len)) rfl).toBlockExitsTouched)
  | inr b =>
      obtain ⟨_, hB0⟩ := hB.detBT (spec := spec) M p _ hb H R b acc hE
      have hI := detBT_ite_false (.eq rT rZ)
        (Pre := fun c => NSerPre4 w enc lenR hb H R (.sum t u) (.inr b) π acc (B.bits b).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (B.bits b).length))
        hbr hj hB0
        (fun c _ ⟨hc', hT0⟩ => by
          have htag : c.data.mem (navFrom c.data.mem R π) = 1 := hc'.base.repr.2.2.2.1
          simp [condHolds, hT0, htag, hc'.base.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => by
          obtain ⟨_, _, _, _, hr⟩ := hc'.base.repr
          refine ⟨⟨wrPre_goto _ hc'.base.wrPre, hc'.base.root, hc'.base.hpLeC,
            navIn_append _ _ _ _ true hc'.base.navIn (by simp; omega), ?_⟩,
            hc'.hpEq, hc'.hp4LeC⟩
          rw [navFrom_append]; simpa using hr)
        (fun _ _ _ => le_rfl)
      have hLI := detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec, mBits])
      exact blockTouched_after_navSer4 h13 hnav (by
        simpa [tser4UntaggedSum, mBits] using
          (DetBT.len_eq hLI (len' := 1 + (B.len + 2 + A.len)) rfl).toBlockExitsTouched)

/-- **`tblLookupCode` touches strictly `< H`** (`triePathBelow` keeps every loaded trie node `< H`
and `0` stores occur). -/
private theorem tblTrieStep_safe_34 (w : Nat) (c : RAMCfg numRegs) (k p idx : Nat)
    (hN : c.data.regs rN = k + 1) (h1 : c.data.regs rONE = 1) (hT : c.data.regs rT = p)
    (hSB : c.data.regs rSB = idx) (hk : k < 2 ^ w) (hp1 : p + 1 < 2 ^ w) (hi : idx < 2 ^ w)
    (hw2 : 2 ≤ 2 ^ w) (hnf : c.data.mem (p + ((idx >>> k) &&& 1)) * (p / p) < 2 ^ w) :
    SafeAll w tblTrieStep c := by
  simp only [rN, rONE, rT, rSB] at hN h1 hT hSB
  rw [Nat.and_one_is_mod] at hnf
  have h2 := Nat.mod_lt (idx >>> k) (by decide : 2 > 0)
  have hpp := Nat.div_le_self p p
  simp [tblTrieStep, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
    rN, rD, rSB, rONE, rT, rI, Fits, hN, h1, hT, hSB]
  exact ⟨hk, lt_of_le_of_lt (Nat.shiftRight_le _ _) hi, by omega, by omega, by omega, hnf⟩

private theorem tblTrieStep_touched_34 (c : RAMCfg numRegs) (k p idx H : Nat)
    (hN : c.data.regs rN = k + 1) (h1 : c.data.regs rONE = 1) (hT : c.data.regs rT = p)
    (hSB : c.data.regs rSB = idx) (hpH : p + 1 < H) :
    InstrsTouchedBelow H tblTrieStep c := by
  simp only [rN, rONE, rT, rSB] at hN h1 hT hSB
  have h2 := Nat.mod_lt (idx >>> k) (by decide : 2 > 0)
  have hltH : p + (idx >>> k) % 2 < H := by omega
  simpa [tblTrieStep, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
    Function.update, RAMBinOp.eval, rN, rD, rSB, rONE, rT, rI, hN, h1, hT, hSB,
    Nat.and_one_is_mod] using hltH

private theorem tblLookupFin_safe_34 (w : Nat) (c : RAMCfg numRegs) (x p : Nat)
    (h1 : c.data.regs rONE = 1) (hX : c.data.regs rX = x) (hT : c.data.regs rT = p)
    (hx : x + 1 < 2 ^ w) (hp : p + 1 < 2 ^ w) :
    SafeAll w tblLookupFin c := by
  simp only [rONE, rX, rT] at h1 hX hT
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simp [tblLookupFin, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
      rI, rT, rONE, rX, rR, Fits, h1, hX, hT]
    exact ⟨by rintro rfl; simp at hx, by omega⟩
  · simp [tblLookupFin, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
      rI, rT, rONE, rX, rR, Fits, h1, hX, hT, Nat.div_self hp0]
    exact ⟨by rintro rfl; simp at hx, by omega⟩

private theorem tblLookupFin_touched_34 (c : RAMCfg numRegs) (x p H : Nat)
    (h1 : c.data.regs rONE = 1) (hX : c.data.regs rX = x) (hT : c.data.regs rT = p)
    (hxH : x < H) (hpH : 0 < p → p < H) :
    InstrsTouchedBelow H tblLookupFin c := by
  simp only [rONE, rX, rT] at h1 hX hT
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simpa [tblLookupFin, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
      Function.update, RAMBinOp.eval, rI, rT, rONE, rX, rR, h1, hX, hT] using hxH
  · simpa [tblLookupFin, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
      Function.update, RAMBinOp.eval, rI, rT, rONE, rX, rR, h1, hX, hT,
      Nat.div_self hp0] using hpH hp0

theorem tblLookupCode_blockTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs} {o hb H : Nat}
    (hc : BlockAt p o (tblLookupCode o)) :
    BlockTouched (spec := spec) w M p o 17
      (fun c =>
        c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
        H + 1 < 2 ^ w ∧ c.data.regs rX + 2 ≤ H ∧ c.data.regs rSB < 2 ^ w ∧
        triePathBelow c.data.mem hb H w (c.data.mem (c.data.regs rX + 1)) (c.data.regs rSB))
      (fun _ => H) := by
  obtain ⟨hpre, hrest⟩ := blockAt_app hc (rfl : tblLookupPre.length = 3)
  obtain ⟨hloop, hfin⟩ := blockAt_app hrest
    (rfl : (loopC (.eq rN rZ) (o + 3) (fun _ => tblTrieStep)).length = 9)
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop
  have hbLen : tblTrieStep.length = 7 := rfl
  rw [hbLen] at hbr hj
  have hw2 : 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have hP : ∃ g, DetBT (spec := spec) w M p o 17
      (fun c =>
        c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
        H + 1 < 2 ^ w ∧ c.data.regs rX + 2 ≤ H ∧ c.data.regs rSB < 2 ^ w ∧
        triePathBelow c.data.mem hb H w (c.data.mem (c.data.regs rX + 1)) (c.data.regs rSB))
      g (fun _ _ => True) (9 * w + 9) (fun _ => H) := by
    refine detBT_param _ (fun c => (c.data.mem, c.data.regs))
      (fun mr c => (c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
        H + 1 < 2 ^ w ∧ c.data.regs rX + 2 ≤ H ∧ c.data.regs rSB < 2 ^ w ∧
        triePathBelow c.data.mem hb H w (c.data.mem (c.data.regs rX + 1)) (c.data.regs rSB)) ∧
        (c.data.mem, c.data.regs) = mr)
      (fun _ _ => True) (fun _ => H) (fun _ h => ⟨h, rfl⟩) ?_
    rintro ⟨m0, r0⟩
    set x0 := r0 rX
    set idx := r0 rSB
    have h1pre := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      tblLookupPre o
      (Pre := fun c => (c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
        H + 1 < 2 ^ w ∧ c.data.regs rX + 2 ≤ H ∧ c.data.regs rSB < 2 ^ w ∧
        triePathBelow c.data.mem hb H w (c.data.mem (c.data.regs rX + 1)) (c.data.regs rSB)) ∧
        (c.data.mem, c.data.regs) = (m0, r0))
      (B := fun _ => H) hpre
      (fun c ⟨⟨h1, _, _, hH1, hxH, _, _⟩, _⟩ => by
        have hf : Fits w (c.data.regs rX + 1) := by unfold Fits; omega
        simp [tblLookupPre, SafeAll, Safe, RAMBinOp.eval, h1, hf])
      (fun c ⟨⟨h1, _, _, _, hxH, _, _⟩, _⟩ => by
        have hx1 : c.data.regs rX + 1 < H := by omega
        simpa [tblLookupPre, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
          RAMBinOp.eval, h1] using hx1)) (rfl : _ = 3)).mono
      (Q' := fun c c' => c' = execs tblLookupPre c) (t' := 3)
      (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) (by decide)
    let Inv : Nat → RAMCfg numRegs → Prop := fun k d =>
      k ≤ w ∧ H + 1 < 2 ^ w ∧ x0 + 2 ≤ H ∧ idx < 2 ^ w ∧
      d.data.mem = m0 ∧ d.data.regs rN = k ∧
      trieFind m0 k (d.data.regs rT) idx = trieFind m0 w (m0 (x0 + 1)) idx ∧
      triePathBelow m0 hb H k (d.data.regs rT) idx ∧
      d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
      (∀ i, i ≠ rD → i ≠ rT → i ≠ rN → i ≠ rI → d.data.regs i = r0 i)
    have hBody : ∀ k, DetBT (spec := spec) w M p (o + 3 + 1) 7
        (Inv (k + 1)) (execs tblTrieStep) (fun _ d' => Inv k d') 7 (fun _ => H) := by
      intro k
      exact (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        tblTrieStep (o + 3 + 1) (Pre := Inv (k + 1)) (B := fun _ => H) hbody
        (fun d ⟨hkw, hH1', hxH', hidx', hm, hNk, _, htp, h1', _, hfr⟩ => by
          have hk2 : k < 2 ^ w := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := w)).le
          have htp' := triePathBelow_step m0 hb H k (d.data.regs rT) idx htp
          have hle0 := triePathBelow_le htp
          have hle1 := triePathBelow_le htp'
          have hSB : d.data.regs rSB = idx := hfr rSB (by decide) (by decide) (by decide) (by decide)
          rw [← hm] at hle1
          exact tblTrieStep_safe_34 w d k (d.data.regs rT) idx hNk h1' rfl hSB hk2
            (by omega) hidx' hw2 (by omega))
        (fun d ⟨_, _, hxH', _, _, hNk, _, htp, h1', _, hfr⟩ => by
          have hpH : d.data.regs rT + 1 < H := by
            rcases Nat.eq_zero_or_pos (d.data.regs rT) with hp0 | hp0
            · omega
            · simp only [triePathBelow] at htp
              have := (htp (Nat.pos_iff_ne_zero.mp hp0)).2.1
              omega
          have hSB : d.data.regs rSB = idx := hfr rSB (by decide) (by decide) (by decide) (by decide)
          exact tblTrieStep_touched_34 d k (d.data.regs rT) idx H hNk h1' rfl hSB hpH))
        hbLen).mono
        (fun _ h => h)
        (fun d _ ⟨hkw, hH1', hxH', hidx', hm, hNk, htf, htp, h1', hZ', hfr⟩ _ => by
          have hSB : d.data.regs rSB = idx := hfr rSB (by decide) (by decide) (by decide) (by decide)
          have htp' := triePathBelow_step m0 hb H k (d.data.regs rT) idx htp
          have htf' : trieFind m0 k (m0 (d.data.regs rT + ((idx >>> k) &&& 1)) *
              (d.data.regs rT / d.data.regs rT)) idx = trieFind m0 w (m0 (x0 + 1)) idx := by
            rw [← trieFind_step m0 k (d.data.regs rT) idx]; exact htf
          have heM : (execs tblTrieStep d).data.mem = m0 := by simpa [tblTrieStep, exec] using hm
          have heN : (execs tblTrieStep d).data.regs rN = k := by
            simp [tblTrieStep, exec, RAMData.set, RAMBinOp.eval, rN, rD, rI, rT, rONE, hNk, h1']
          have heT : (execs tblTrieStep d).data.regs rT =
              m0 (d.data.regs rT + ((idx >>> k) &&& 1)) * (d.data.regs rT / d.data.regs rT) := by
            simp [tblTrieStep, exec, RAMData.set, RAMBinOp.eval, rN, rD, rI, rT, rSB, rONE,
              hm, hNk, h1', hSB]
          refine ⟨by omega, hH1', hxH', hidx', heM, heN, heT ▸ htf', heT ▸ htp',
            by simpa [tblTrieStep, exec, rN, rD, rI, rT, rONE] using h1',
            by simpa [tblTrieStep, exec, rN, rD, rI, rT, rZ] using hZ',
            fun i i1 i2 i3 i4 => ?_⟩
          have heI : (execs tblTrieStep d).data.regs i = d.data.regs i := by
            simp [tblTrieStep, exec, i1, i2, i3, i4]
          exact heI.trans (hfr i i1 i2 i3 i4))
        (fun _ _ _ => le_rfl) (by decide)
    obtain ⟨_, hLoop⟩ := detBT_loop (spec := spec) (w := w) (M := M) (p := p) (o := o + 3)
      (lb := 7) (.eq rN rZ) Inv H (gB := execs tblTrieStep)
      hbr hj
      (fun _ _ _ h => h)
      (fun _ _ ⟨_, _, _, _, _, hN0, _, _, _, hZ0, _⟩ => by simp [condHolds, hN0, hZ0])
      (fun _ _ _ ⟨_, _, _, _, _, hNS, _, _, _, hZ0, _⟩ => by simp [condHolds, hNS, hZ0])
      hBody w
    have hF := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      tblLookupFin (o + 3 + 9) (Pre := Inv 0) (B := fun _ => H) hfin
      (fun e ⟨_, hH1', hxH', _, _, _, _, htp, h1', _, hfr⟩ => by
        have hle := triePathBelow_le htp
        have hX : e.data.regs rX = x0 := hfr rX (by decide) (by decide) (by decide) (by decide)
        exact tblLookupFin_safe_34 w e x0 (e.data.regs rT) h1' hX rfl (by omega) (by omega))
      (fun e ⟨_, _, hxH', _, _, _, _, htp, h1', _, hfr⟩ => by
        have hpH : 0 < e.data.regs rT → e.data.regs rT < H := fun hp0 => by
          simp only [triePathBelow] at htp
          have := htp (Nat.pos_iff_ne_zero.mp hp0)
          omega
        have hX : e.data.regs rX = x0 := hfr rX (by decide) (by decide) (by decide) (by decide)
        exact tblLookupFin_touched_34 e x0 (e.data.regs rT) H h1' hX rfl (by omega) hpH))
      (rfl : _ = 5)).mono
      (Q' := fun _ _ => True) (t' := 5)
      (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (by decide)
    have hPL := detBT_seq h1pre hLoop
      (fun c _ ⟨⟨h1, hZ, hWR, hH1, hxH, hidx, htp0⟩, hmr⟩ rfl => by
        have hm0 : c.data.mem = m0 := congrArg Prod.fst hmr
        have hr0 : c.data.regs = r0 := congrArg Prod.snd hmr
        subst hm0; subst hr0
        refine ⟨le_rfl, hH1, hxH, hidx, by simp [tblLookupPre, exec], ?_, ?_, ?_,
          by simpa [tblLookupPre, exec, rD, rT, rN, rONE] using h1,
          by simpa [tblLookupPre, exec, rD, rT, rN, rZ] using hZ,
          fun i i1 i2 i3 _ => by simp [tblLookupPre, exec, i1, i2, i3]⟩
        · simp [tblLookupPre, exec, RAMData.set, rD, rT, rN, rWR, hWR]
        · simp [tblLookupPre, exec, RAMData.set, RAMBinOp.eval, rD, rT, rN, rX, rONE, x0, h1]
        · simpa [tblLookupPre, exec, RAMData.set, RAMBinOp.eval, rD, rT, rN, rX, rONE, x0, h1]
            using htp0)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hPLF := detBT_seq hPL hF (fun _ _ _ ⟨_, hInv0⟩ => hInv0)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    exact ⟨_, DetBT.len_eq (hPLF.mono (fun _ e => e) (fun _ _ _ _ => fun _ => trivial)
      (fun _ _ _ => le_rfl) (by omega)) (by omega)⟩
  obtain ⟨_, hP'⟩ := hP
  exact hP'.toBlockTouched

/-- **`tser4TblPrefixRest Sopt Srest π` meets `TSer4T`** whenever `Fig8TSerIT Sopt` and
`NSerIT Srest`. -/
theorem tser4TblPrefixRest_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {u tA tB : Ty S} {Sopt : TSerI w enc regQ u []}
    {Srest : NSerI w enc regQ (.prod tA (.prod tB .nat)) []}
    (hSopt : Fig8TSerIT Sopt) (hSrest : NSerIT Srest) (π : List Bool) :
    TSer4T (tser4TblPrefixRest Sopt Srest π) := by
  intro ι spec _ _ M p o hb H R v acc hc
  rcases v with ⟨vrTbl, γv, cur?, (tc : Nat)⟩
  let l := (List.range (tc + 1)).map vrTbl
  let lb := 42 + Sopt.len
  set oL := o + (navCode π).length + 15
  set oF := oL + (lb + 2)
  obtain ⟨hnav, hr0⟩ := blockAt_app hc rfl
  obtain ⟨hsetup, hr1⟩ := blockAt_app hr0 fig8TailSetup_length
  have hloopLen : (loopC (.eq rI rZ) oL (tblPrefixStep Sopt)).length = lb + 2 := by
    simp [loopC_length, tblPrefixStep_length, lb]
  obtain ⟨hloop, hr2⟩ := blockAt_app hr1 hloopLen
  have hloop' : BlockAt p oL (loopC (.eq rI rZ) oL (tblPrefixStep Sopt)) := hloop
  have hr2' : BlockAt p oF
      (wrConst regQ false oF ++ ([.load rR regHp] ++ Srest.code (oF + 13))) := hr2
  obtain ⟨hnil, hr3⟩ := blockAt_app hr2' (wrConst_length regQ false oF)
  obtain ⟨hloadR, hSrestB⟩ := blockAt_app hr3 (rfl : ([RAMInstr.load rR regHp]).length = 1)
  have hSrest' : BlockAt p (oF + 13) (Srest.code (oF + 13)) := hSrestB
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop'
  have hbodyLen : (tblPrefixStep Sopt (oL + 1)).length = lb := tblPrefixStep_length Sopt (oL + 1)
  rw [hbodyLen] at hbr hj
  obtain ⟨hb1, hbr1⟩ := blockAt_app hbody (wrConst_length regQ true (oL + 1))
  obtain ⟨hb2, hbr2⟩ := blockAt_app hbr1 (rfl : fig8TblLoadIdx.length = 4)
  rw [show oL + 1 + 12 + 4 = (oL + 1) + 16 by omega] at hbr2
  obtain ⟨hb3, hbr3⟩ := blockAt_app hbr2 (tblLookupCode_length ((oL + 1) + 16))
  rw [show (oL + 1) + 16 + 17 = (oL + 1) + 33 by omega] at hbr3
  obtain ⟨hb4, hb5⟩ := blockAt_app hbr3 (Sopt.code_length ((oL + 1) + 33))
  let totalBits := encodeListBits Sopt.bits l ++ Srest.bits (γv, (cur?, tc))
  have hgtL : ∀ xs : List u.denote, xs.length < (encodeListBits Sopt.bits xs).length := by
    intro xs
    induction xs with
    | nil => simp [encodeListBits]
    | cons _ tl ih => simp only [encodeListBits, List.length_cons, List.length_append]; omega
  have htc1Lt : tc + 1 < totalBits.length := by
    have hgt := hgtL l
    have hlenL : l.length = tc + 1 := by simp [l]
    have htot : totalBits.length =
        (encodeListBits Sopt.bits l).length + (Srest.bits (γv, (cur?, tc))).length :=
      List.length_append
    omega
  have hSetupBT := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    fig8TailSetup (o + (navCode π).length)
    (Pre := fun c => NSerPre4 w enc regQ hb H R (.prod (.tbl u) (.prod tA (.prod tB .nat)))
        (vrTbl, (γv, (cur?, tc))) π acc totalBits.length c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + totalBits.length))
    hsetup
    (fun c ⟨hc', hX⟩ => by
      obtain ⟨_, _, hxH, _, _, _, hprH, _, _, _, hpctH, _, htcEq0, _⟩ := hc'.base.repr
      have hH4 : H + 4 ≤ c.data.regs rC := hc'.hp4LeC
      have hfAll : Fits w (c.data.regs rC + acc.length + totalBits.length) := hc'.base.wrPre.fit
      have hfH3 : Fits w (H + 3) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfAll
      have hfH2 : Fits w (H + 2) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfH3
      have hfH1 : Fits w (H + 1) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfH2
      have hfx1 : Fits w (c.data.regs rX + 1) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by rw [hX]; omega) hfH1
      have hfpr1 : Fits w (c.data.mem (c.data.regs rX + 1) + 1) :=
        Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by rw [hX]; omega) hfH1
      have hfpct1 : Fits w (c.data.mem (c.data.mem (c.data.regs rX + 1) + 1) + 1) :=
        Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by rw [hX]; omega) hfH1
      have htcEq : c.data.mem (c.data.mem (c.data.mem (c.data.regs rX + 1) + 1) + 1) = tc := by
        rw [hX]; exact htcEq0
      have hftc1 : Fits w (tc + 1) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfAll
      simp only [rX] at hfx1 hfpr1 hfpct1 htcEq
      rw [← hc'.hpEq] at hfH1 hfH2 hfH3
      simp only [regHp] at hfH1 hfH2 hfH3
      simp [fig8TailSetup, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
        regHp, rX, rT, rD, rI, rN, rSB, rONE, rZ, hc'.base.wrPre.one, hc'.base.wrPre.zero,
        hfH1, hfH2, hfH3, hfx1, hfpr1, hfpct1, htcEq, hftc1])
    (fun c ⟨hc', hX⟩ => by
      obtain ⟨_, _, hxH, _, _, _, hprH, _, _, _, hpctH, _, _, _⟩ := hc'.base.repr
      have hH4 : H + 4 ≤ c.data.regs rC := hc'.hp4LeC
      have hprH' : c.data.mem (c.data.regs rX + 1) + 2 ≤ H := by rwa [hX]
      have hpctH' : c.data.mem (c.data.mem (c.data.regs rX + 1) + 1) + 2 ≤ H := by rwa [hX]
      have hxH' : c.data.regs rX + 2 ≤ H := by rwa [hX]
      have hhp' := hc'.hpEq
      have h1' := hc'.base.wrPre.one
      simp only [rX] at hxH' hprH' hpctH'
      simp only [regHp, rONE] at hhp' h1'
      simp [fig8TailSetup, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
        Function.update, RAMBinOp.eval, regHp, rX, rT, rD, rI, rN, rSB, rONE, rZ, hhp', h1']
      omega)) fig8TailSetup_length).mono
    (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) le_rfl
  let PreTail : RAMCfg numRegs → Prop := fun d => ∃ x_tbl p_rest : Nat,
    WrPre w regQ acc totalBits.length d ∧
    d.data.regs regHp = H ∧
    H + 4 ≤ d.data.regs rC ∧
    d.data.mem H = p_rest ∧
    d.data.mem (H + 1) = x_tbl ∧
    d.data.mem (H + 2) = 0 ∧
    d.data.mem (H + 3) = tc + 1 ∧
    d.data.regs rI = tc + 1 ∧
    Repr w enc hb H d.data.mem (.tbl u) vrTbl x_tbl ∧
    Repr w enc hb H d.data.mem (.prod tA (.prod tB .nat)) (γv, (cur?, tc)) p_rest
  let tBk : Nat → Nat := fun k =>
    if hk : k + 1 ≤ l.length then
      9 * w + 38 + Sopt.time (l.get ⟨l.length - (k + 1), by omega⟩)
    else 9 * w + 38
  have hRest : ∃ gRest, DetBT (spec := spec) w M p oL (((lb + 2) + 12) + 1 + Srest.len)
      PreTail gRest (fun _ _ => True)
      (loopT tBk l.length + 16 + 1 + Srest.time (γv, (cur?, tc)))
      (fun d => d.data.regs rC + wordsFor w (acc.length + totalBits.length)) := by
    refine detBT_param PreTail (fun d => (d.data.mem, d.data.regs))
      (fun mr d => PreTail d ∧ (d.data.mem, d.data.regs) = mr)
      (fun _ _ => True)
      (fun d => d.data.regs rC + wordsFor w (acc.length + totalBits.length))
      (fun _ h => ⟨h, rfl⟩) ?_
    rintro ⟨m0, r0⟩
    by_cases hw0 : 0 < w
    swap
    · exact ⟨id, (detBT_vac (spec := spec) (w := w) (M := M) (p := p) oL
        (((lb + 2) + 12) + 1 + Srest.len)
        (loopT tBk l.length + 16 + 1 + Srest.time (γv, (cur?, tc))) id
        (fun _ _ => True)
        (fun d => d.data.regs rC + wordsFor w (acc.length + totalBits.length))).mono
        (fun _ ⟨⟨_, _, hW, _⟩, _⟩ => absurd hW.wpos hw0)
        (fun _ _ _ _ => fun _ => trivial) (fun _ _ _ => le_rfl) le_rfl⟩
    set B₀ := r0 rC + wordsFor w (acc.length + totalBits.length) with hB₀
    let preBits : Nat → List Bool := fun k =>
      (l.take (l.length - k)).flatMap (fun x => true :: Sopt.bits x)
    let remBits : Nat → List Bool := fun k =>
      encodeListBits Sopt.bits (l.drop (l.length - k)) ++ Srest.bits (γv, (cur?, tc))
    have hSplitBits : ∀ k, k ≤ l.length → preBits k ++ remBits k = totalBits := by
      intro k _
      have htd : l.take (l.length - k) ++ l.drop (l.length - k) = l := List.take_append_drop _ _
      dsimp only [preBits, remBits, totalBits]
      rw [← List.append_assoc]
      congr 1
      conv_rhs => rw [← htd]
      clear htd
      induction (l.take (l.length - k)) with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.flatMap_cons, List.cons_append, encodeListBits, List.append_assoc]
          rw [ih]
    let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
      ∃ x_tbl p_rest : Nat,
        k ≤ l.length ∧
        WrPre w regQ (acc ++ preBits k) (remBits k).length c ∧
        r0 regHp = H ∧
        H + 4 ≤ r0 rC ∧
        (∀ a, (a < H ∨ r0 rC ≤ a) →
          c.data.mem a = writeWords m0 (r0 rC) (packBits w (acc ++ preBits k)) a) ∧
        c.data.mem H = p_rest ∧
        c.data.mem (H + 1) = x_tbl ∧
        c.data.mem (H + 2) = l.length - k ∧
        c.data.mem (H + 3) = k ∧
        c.data.regs rI = k ∧
        (∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ regQ →
          c.data.regs i = r0 i) ∧
        Repr w enc hb H m0 (.tbl u) vrTbl x_tbl ∧
        Repr w enc hb H m0 (.prod tA (.prod tB .nat)) (γv, (cur?, tc)) p_rest
    have hBodyAll : ∀ k, ∃ gBk,
        DetBT (spec := spec) w M p (oL + 1) lb
          (Inv (k + 1)) gBk (fun _ c' => Inv k c') (tBk k) (fun _ => B₀) := by
      intro k
      by_cases hkLe : k + 1 ≤ l.length
      · have hk : l.length - (k + 1) < l.length := by omega
        let idx := l.length - (k + 1)
        let elem := l.get ⟨idx, hk⟩
        let accK := acc ++ preBits (k + 1)
        have helemEq : elem = vrTbl idx := by dsimp only [elem, l]; simp
        have hremDrop : l.drop (l.length - (k + 1)) = elem :: l.drop (l.length - k) := by
          have h1l : l.length - k = (l.length - (k + 1)) + 1 := by omega
          rw [h1l, ← List.cons_getElem_drop_succ (h := hk)]
          rfl
        have hremLen : (remBits (k + 1)).length =
            1 + (Sopt.bits elem).length + (remBits k).length := by
          dsimp only [remBits]
          rw [hremDrop, encodeListBits, List.cons_append, List.length_cons, List.append_assoc,
            List.length_append, List.length_append]
          omega
        have hpreStep : preBits k = preBits (k + 1) ++ (true :: Sopt.bits elem) := by
          dsimp only [preBits]
          have h1l : l.length - k = idx + 1 := by omega
          rw [h1l, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
            List.flatMap_append, List.flatMap_singleton]
          rfl
        obtain ⟨g1, h10⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) regQ true
          accK (oL + 1) regQ_ge13 hb1
        have h1' := (DetBT.len_eq (DetBT.of_detB_blockTouched h10
          (wrConst_blockTouched regQ regQ_ge13 true accK (oL + 1) hb1))
          (wrConst_length regQ true (oL + 1))).mono
          (Pre' := Inv (k + 1))
          (Q' := fun c c1 => Inv (k + 1) c ∧ WrPost w regQ accK [true] c c1)
          (B' := fun _ => B₀)
          (fun _ ⟨_, _, _, hW, _⟩ => wrPre_mono hW (by omega))
          (fun _ _ hcI hq => ⟨hcI, hq⟩)
          (fun c _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, hfr, _, _⟩ => by
            have hrC0 : c.data.regs rC = r0 rC :=
              hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)
            have heqL : accK.length + 1 ≤ acc.length + totalBits.length := by
              rw [← hSplitBits (k + 1) hkLe, List.length_append]
              rw [List.length_append, hremLen]
              omega
            rw [hrC0, hB₀]
            exact Nat.add_le_add_left (wordsFor_mono heqL) _)
          le_rfl
        have h2 := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
          fig8TblLoadIdx (oL + 1 + 12)
          (Pre := fun c1 => c1.data.regs regHp = H ∧ c1.data.regs rONE = 1 ∧ Fits w (H + 2) ∧
            H + 4 ≤ r0 rC)
          (B := fun _ => B₀) hb2
          (fun c1 ⟨hhp, h1o, hfH2, _⟩ => by
            have hfH1 : Fits w (H + 1) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfH2
            rw [← hhp] at hfH1 hfH2
            simp only [regHp] at hfH1 hfH2
            simp [fig8TblLoadIdx, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
              regHp, rD, rX, rSB, rONE, h1o, hfH1, hfH2])
          (fun c1 ⟨hhp, h1o, _, hHC⟩ => by
            simp only [regHp, rONE] at hhp h1o
            simp [fig8TblLoadIdx, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
              RAMBinOp.eval, regHp, rD, rX, rSB, rONE, hhp, h1o, hB₀]
            omega)) (rfl : _ = 4)).mono
          (Q' := fun c1 c2 => c2 = execs fig8TblLoadIdx c1) (t' := 4)
          (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) (by decide)
        obtain ⟨g3, h30⟩ := tblLookupCode_ok (spec := spec) hw0 (M := M) (p := p)
          (hb := hb) (H := H) hb3
        have h3 := (DetBT.of_detB_blockTouched h30
          (tblLookupCode_blockTouched (spec := spec) hw0 (M := M) (p := p) (hb := hb) (H := H) hb3)).mono
          (Q' := fun c c' => c'.data.mem = c.data.mem ∧
            c'.data.regs rR = tblWord w c.data.mem (c.data.regs rX) (c.data.regs rSB) ∧
            ∀ i, i ≠ rD → i ≠ rT → i ≠ rN → i ≠ rI → i ≠ rR → c'.data.regs i = c.data.regs i)
          (B' := fun _ => H) (fun _ h => h) (fun _ _ _ h => h)
          (fun _ _ _ => le_rfl) le_rfl
        obtain ⟨g4, h4⟩ := Computational.Proofs.WordRAM.Compile.Touched.MacroWord.detBT_param
          (spec := spec) (w := w) (M := M) (p := p)
          (o := (oL + 1) + 33) (len := Sopt.len) (t := Sopt.time elem)
          (fun c3 => NSerPre w enc regQ hb H (c3.data.regs rR) u elem []
            (accK ++ [true]) (Sopt.bits elem).length c3)
          (fun c3 => c3.data.regs rR)
          (fun Rcur c3 => NSerPre w enc regQ hb H Rcur u elem []
            (accK ++ [true]) (Sopt.bits elem).length c3 ∧ c3.data.regs rR = Rcur)
          (TWrPost w regQ (accK ++ [true]) (Sopt.bits elem))
          (fun c3 => c3.data.regs rC + wordsFor w ((accK ++ [true]).length + (Sopt.bits elem).length))
          (fun _ h => ⟨h, rfl⟩)
          (fun Rcur => by
            obtain ⟨gO, hO⟩ := hSopt.detBT (spec := spec) M p ((oL + 1) + 33) hb H Rcur elem
              (accK ++ [true]) hb4
            exact ⟨gO, hO.mono (fun _ h => h.1) (fun _ _ _ hq _ => hq) (fun _ _ _ => le_rfl) le_rfl⟩)
        have ho5 : ((oL + 1) + 33) + Sopt.len = (oL + 1) + (33 + Sopt.len) :=
          Nat.add_assoc (oL + 1) 33 Sopt.len
        have h5' := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
          fig8TblStepPost ((oL + 1) + (33 + Sopt.len))
          (Pre := fun c4 => c4.data.regs regHp = H ∧ c4.data.regs rONE = 1 ∧
            Fits w (H + 3) ∧ c4.data.mem (H + 2) = idx ∧ Fits w (idx + 1) ∧
            c4.data.mem (H + 3) = k + 1 ∧ Fits w k ∧ H + 4 ≤ r0 rC)
          (B := fun _ => B₀) (ho5 ▸ hb5)
          (fun c4 ⟨hhp, h1o, hfH3, hm2, hfidx, hm3, hfk, _⟩ => by
            have hfH2 : Fits w (H + 2) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfH3
            have hfH1 : Fits w (H + 1) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfH2
            rw [← hhp] at hfH1 hfH2 hfH3 hm2 hm3
            simp only [regHp] at hfH1 hfH2 hfH3 hm2 hm3
            simp [fig8TblStepPost, SafeAll, Safe, exec, RAMData.set, Function.update,
              RAMBinOp.eval, regHp, rD, rT, rI, rONE, h1o, hfH1, hfH2, hfH3, hm2, hfidx,
              hm3, hfk])
          (fun c4 ⟨hhp, h1o, _, _, _, _, _, hHC⟩ => by
            simp only [regHp, rONE] at hhp h1o
            simp [fig8TblStepPost, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
              Function.update, RAMBinOp.eval, regHp, rD, rT, rI, rONE, hhp, h1o, hB₀]
            omega)) (rfl : _ = 9)).mono
          (Q' := fun c4 c5 => c5 = execs fig8TblStepPost c4) (t' := 9)
          (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) (by decide)
        have h12 := detBT_seq h1' h2
          (fun c _ _ ⟨⟨_, _, _, hW, hHp0, hHC, _, _, _, _, _, _, hfr, _, _⟩, hq1⟩ => by
            set c1 := g1 c
            have hhp1 : c1.data.regs regHp = H := by
              rw [hq1.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide), hfr regHp (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide), hHp0]
            have hrC0 : c.data.regs rC = r0 rC :=
              hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)
            have hr1_1 : c1.data.regs rONE = 1 :=
              (hq1.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)).trans hW.one
            exact ⟨hhp1, hr1_1, Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hW.fit, hHC⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        have h123 := detBT_seq (DetBT.len_eq h12 (rfl : 12 + 4 = 16)) h3
          (fun c _ _ ⟨⟨⟨x_tbl, p_rest, _, hW, hHp0, hHC, hmA,
            _, hmH1, hmH2, _, _, hfr, hRtbl, _⟩, hq1⟩, rfl⟩ => by
            set c1 := g1 c
            set c2 := execs fig8TblLoadIdx c1
            have hrC0 : c.data.regs rC = r0 rC :=
              hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)
            have hhp1 : c1.data.regs regHp = H := by
              rw [hq1.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide), hfr regHp (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide), hHp0]
            have hm1_H1 : c1.data.mem (H + 1) = x_tbl := by
              rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH1]
            have hm1_H2 : c1.data.mem (H + 2) = idx := by
              rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH2]
            have hag2 : AgreeOn hb H m0 c2.data.mem := fun a _ ha => by
              have hc2m : c2.data.mem = c1.data.mem := rfl
              rw [hc2m, hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmA a (Or.inl ha),
                writeWords_below _ _ _ (by omega)]
            have hRtbl2 := Repr_stable w enc hag2 (.tbl u) vrTbl x_tbl hRtbl
            have hr1_1 : c1.data.regs rONE = 1 :=
              (hq1.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)).trans hW.one
            have hrZ_1 : c1.data.regs rZ = 0 :=
              (hq1.2.2 rZ (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)).trans hW.zero
            have hrWR_1 : c1.data.regs rWR = w :=
              (hq1.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)).trans hW.wr
            have hH1lt : H + 1 < 2 ^ w := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hW.fit
            have hidxLt : idx < 2 ^ w := by
              have hfitAll := hW.fit
              have heqL : (acc ++ preBits (k + 1)).length + (remBits (k + 1)).length =
                  acc.length + totalBits.length := by
                rw [← List.length_append, List.append_assoc, hSplitBits (k + 1) hkLe,
                  List.length_append]
              have hlEq : l.length = tc + 1 := by simp [l]
              dsimp only [idx]
              exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfitAll
            have hc2X : c2.data.regs rX = x_tbl := by
              have hhp1' := hhp1; have hr1' := hr1_1
              simp only [regHp, rONE] at hhp1' hr1'
              simp [c2, fig8TblLoadIdx, exec, RAMData.set, RAMBinOp.eval,
                regHp, rD, rX, rSB, rONE, hhp1', hr1', hm1_H1]
            have hc2SB : c2.data.regs rSB = idx := by
              have hhp1' := hhp1; have hr1' := hr1_1
              simp only [regHp, rONE] at hhp1' hr1'
              simp [c2, fig8TblLoadIdx, exec, RAMData.set, RAMBinOp.eval,
                regHp, rD, rX, rSB, rONE, hhp1', hr1', hm1_H2]
            refine ⟨by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rONE] using hr1_1,
              by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rZ] using hrZ_1,
              by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rWR] using hrWR_1,
              hH1lt, by rw [hc2X]; exact hRtbl2.2.2.1, by rw [hc2SB]; exact hidxLt, ?_⟩
            rw [hc2X, hc2SB]
            exact (hRtbl2.2.2.2 idx hidxLt).1)
          (fun _ _ _ => le_rfl)
          (fun _ _ _ ⟨⟨⟨_, _, _, _, _, hHC, _⟩, _⟩, _⟩ => by rw [hB₀]; omega)
        have h1234 := detBT_seq (DetBT.len_eq h123 (rfl : 16 + 17 = 33)) h4
          (fun c _ _ ⟨⟨⟨⟨x_tbl, p_rest, _, hW, hHp0, hHC, hmA,
            _, hmH1, hmH2, _, _, hfr, hRtbl, _⟩, hq1⟩, rfl⟩, hq3⟩ => by
            set c1 := g1 c
            set c2 := execs fig8TblLoadIdx c1
            set c3 := g3 c2
            have hW1 : WrPre w regQ (accK ++ [true]) ((Sopt.bits elem).length + (remBits k).length) c1 :=
              wrPre_after_post regQ_ge13
                (show WrPre w regQ accK (([true]).length + ((Sopt.bits elem).length + (remBits k).length)) c by
                  simpa [accK, hremLen, Nat.add_assoc] using hW) hq1
            have hrC0 : c.data.regs rC = r0 rC :=
              hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)
            have hhp1 : c1.data.regs regHp = H := by
              rw [hq1.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide), hfr regHp (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide), hHp0]
            have hrC1 : c1.data.regs rC = r0 rC :=
              (hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)).trans hrC0
            have hm1_H1 : c1.data.mem (H + 1) = x_tbl := by
              rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH1]
            have hm1_H2 : c1.data.mem (H + 2) = idx := by
              rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH2]
            have hc2X : c2.data.regs rX = x_tbl := by
              have hhp1' := hhp1; have hr1' := hW1.one
              simp only [regHp, rONE] at hhp1' hr1'
              simp [c2, fig8TblLoadIdx, exec, RAMData.set, RAMBinOp.eval,
                regHp, rD, rX, rSB, rONE, hhp1', hr1', hm1_H1]
            have hc2SB : c2.data.regs rSB = idx := by
              have hhp1' := hhp1; have hr1' := hW1.one
              simp only [regHp, rONE] at hhp1' hr1'
              simp [c2, fig8TblLoadIdx, exec, RAMData.set, RAMBinOp.eval,
                regHp, rD, rX, rSB, rONE, hhp1', hr1', hm1_H2]
            have hrC3 : c3.data.regs rC = r0 rC :=
              (hq3.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rC] using hrC1)
            have hm3 : c3.data.mem = c1.data.mem := hq3.1
            have hag3 : AgreeOn hb H m0 c3.data.mem := fun a _ ha => by
              rw [hm3, hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmA a (Or.inl ha),
                writeWords_below _ _ _ (by omega)]
            have hRtbl3 := Repr_stable w enc hag3 (.tbl u) vrTbl x_tbl hRtbl
            have hidxLt : idx < 2 ^ w := by
              have hfitAll := hW.fit
              have heqL : (acc ++ preBits (k + 1)).length + (remBits (k + 1)).length =
                  acc.length + totalBits.length := by
                rw [← List.length_append, List.append_assoc, hSplitBits (k + 1) hkLe,
                  List.length_append]
              have hlEq : l.length = tc + 1 := by simp [l]
              dsimp only [idx]
              exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfitAll
            have hrR3 : c3.data.regs rR = tblWord w c3.data.mem x_tbl idx := by
              rw [hq3.2.1, hc2X, hc2SB]
              have hc2m : c2.data.mem = c1.data.mem := rfl
              rw [hc2m, hm3]
            refine ⟨⟨hw0,
              (hq3.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rONE] using hW1.one),
              (hq3.2.2 rZ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rZ] using hW1.zero),
              (hq3.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rWR] using hW1.wr),
              by rw [hm3, hrC3, ← hrC1]; exact hW1.words,
              (hq3.2.2 regQ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, regQ] using hW1.len),
              by rw [hrC3, ← hrC1]; exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hW1.fit⟩,
              rfl, by rw [hrC3]; omega, trivial, ?_⟩
            simp only [navFrom, hrR3, helemEq]
            exact (hRtbl3.2.2.2 idx hidxLt).2)
          (fun _ _ _ => le_rfl)
          (fun c _ _ ⟨⟨⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, hfr, _, _⟩, hq1⟩, rfl⟩, hq3⟩ => by
            set c1 := g1 c
            set c2 := execs fig8TblLoadIdx c1
            set c3 := g3 c2
            have hrC0 : c.data.regs rC = r0 rC :=
              hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)
            have hrC1 : c1.data.regs rC = r0 rC :=
              (hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)).trans hrC0
            have hrC3 : c3.data.regs rC = r0 rC :=
              (hq3.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rC] using hrC1)
            have heqL : (accK ++ [true]).length + (Sopt.bits elem).length ≤
                acc.length + totalBits.length := by
              rw [← hSplitBits (k + 1) hkLe, List.length_append]
              rw [List.length_append, List.length_append, hremLen]
              simp only [List.length_singleton]; omega
            rw [hrC3, hB₀]
            exact Nat.add_le_add_left (wordsFor_mono heqL) _)
        have h12345 := detBT_seq (DetBT.len_eq (len' := 33 + Sopt.len) h1234 rfl) h5'
          (fun c _ _ ⟨⟨⟨⟨⟨_, _, _, hW, hHp0, hHC, _,
            _, _, hmH2, hmH3, _, hfr, _, _⟩, hq1⟩, rfl⟩, hq3⟩, hq4⟩ => by
            set c1 := g1 c
            set c2 := execs fig8TblLoadIdx c1
            set c3 := g3 c2
            set c4 := g4 c3
            have hrC0 : c.data.regs rC = r0 rC :=
              hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)
            have hhp1 : c1.data.regs regHp = H := by
              rw [hq1.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide), hfr regHp (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide), hHp0]
            have hrC1 : c1.data.regs rC = r0 rC :=
              (hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)).trans hrC0
            have hrC3 : c3.data.regs rC = r0 rC :=
              (hq3.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rC] using hrC1)
            have hhp4 : c4.data.regs regHp = H :=
              (hq4.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)).trans
                ((hq3.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, regHp] using hhp1))
            have hr1_4 : c4.data.regs rONE = 1 :=
              (hq4.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)).trans
                ((hq3.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rONE] using
                    ((hq1.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide)).trans hW.one)))
            have hm4_H2 : c4.data.mem (H + 2) = idx := by
              rw [hq4.2.1, hrC3, writeWords_below _ _ _ (by omega), hq3.1]
              change c1.data.mem (H + 2) = idx
              rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH2]
            have hm4_H3 : c4.data.mem (H + 3) = k + 1 := by
              rw [hq4.2.1, hrC3, writeWords_below _ _ _ (by omega), hq3.1]
              change c1.data.mem (H + 3) = k + 1
              rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH3]
            have hfitAll := hW.fit
            have heqL : (acc ++ preBits (k + 1)).length + (remBits (k + 1)).length =
                acc.length + totalBits.length := by
              rw [← List.length_append, List.append_assoc, hSplitBits (k + 1) hkLe,
                List.length_append]
            have hlEq : l.length = tc + 1 := by simp [l]
            exact ⟨hhp4, hr1_4, Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfitAll, hm4_H2,
              Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by dsimp only [idx]; omega) hfitAll, hm4_H3,
              Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hfitAll, hHC⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        refine ⟨_, (DetBT.len_eq h12345 (by dsimp only [lb]; omega)).mono
          (fun _ h => h)
          (fun c _ _ ⟨⟨⟨⟨⟨⟨x_tbl, p_rest, _, hW, hHp0, hHC, hmA, hmH0, hmH1, hmH2, hmH3, _,
              hfr, hRtbl, hRrest⟩, hq1⟩, rfl⟩, hq3⟩, hq4⟩, rfl⟩ => ?_)
          (fun _ _ _ => le_rfl)
          (by dsimp only [tBk, elem, idx]; simp only [hkLe, ↓reduceDIte]; omega)⟩
        set c1 := g1 c
        set c2 := execs fig8TblLoadIdx c1
        set c3 := g3 c2
        set c4 := g4 c3
        set c5 := execs fig8TblStepPost c4
        have hrC0 : c.data.regs rC = r0 rC :=
          hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)
        have hhp1 : c1.data.regs regHp = H := by
          rw [hq1.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), hfr regHp (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), hHp0]
        have hrC1 : c1.data.regs rC = r0 rC :=
          (hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hrC0
        have hrC3 : c3.data.regs rC = r0 rC :=
          (hq3.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rC] using hrC1)
        have hrC4 : c4.data.regs rC = r0 rC :=
          (hq4.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hrC3
        have hhp4 : c4.data.regs regHp = H :=
          (hq4.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans
            ((hq3.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, regHp] using hhp1))
        have hr1_4 : c4.data.regs rONE = 1 :=
          (hq4.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans
            ((hq3.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rONE] using
                ((hq1.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)).trans hW.one)))
        have hrZ_4 : c4.data.regs rZ = 0 :=
          (hq4.2.2 rZ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans
            ((hq3.2.2 rZ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rZ] using
                ((hq1.2.2 rZ (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)).trans hW.zero)))
        have hrWR_4 : c4.data.regs rWR = w :=
          (hq4.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans
            ((hq3.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rWR] using
                ((hq1.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide)).trans hW.wr)))
        have hm4_H0 : c4.data.mem H = p_rest := by
          rw [hq4.2.1, hrC3, writeWords_below _ _ _ (by omega), hq3.1]
          change c1.data.mem H = p_rest
          rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH0]
        have hm4_H1 : c4.data.mem (H + 1) = x_tbl := by
          rw [hq4.2.1, hrC3, writeWords_below _ _ _ (by omega), hq3.1]
          change c1.data.mem (H + 1) = x_tbl
          rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH1]
        have hm4_H2 : c4.data.mem (H + 2) = idx := by
          rw [hq4.2.1, hrC3, writeWords_below _ _ _ (by omega), hq3.1]
          change c1.data.mem (H + 2) = idx
          rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH2]
        have hm4_H3 : c4.data.mem (H + 3) = k + 1 := by
          rw [hq4.2.1, hrC3, writeWords_below _ _ _ (by omega), hq3.1]
          change c1.data.mem (H + 3) = k + 1
          rw [hq1.2.1, hrC0, writeWords_below _ _ _ (by omega), hmH3]
        have hm4_out : ∀ a, (a < H ∨ r0 rC ≤ a) →
            c4.data.mem a = writeWords m0 (r0 rC) (packBits w (acc ++ preBits k)) a := by
          intro a ha
          rw [hq4.2.1, hrC3, hq3.1]
          change writeWords c1.data.mem (r0 rC) (packBits w ((accK ++ [true]) ++ Sopt.bits elem)) a = _
          have heqB : (accK ++ [true]) ++ Sopt.bits elem = acc ++ preBits k := by
            simp [accK, hpreStep, List.append_assoc]
          rw [heqB]
          rcases ha with haH | haC
          · rw [writeWords_below _ _ _ (by omega), hq1.2.1, hrC0,
              writeWords_below _ _ _ (by omega), hmA a (Or.inl haH),
              writeWords_below _ _ _ (by omega), writeWords_below _ _ _ (by omega)]
          · have hle0 : (packBits w (acc ++ preBits (k + 1))).length ≤
                (packBits w (acc ++ preBits k)).length := by
              rw [← heqB]
              exact packBits_length_mono hw0 (by simp [accK, List.append_assoc])
            have hle1 : (packBits w (accK ++ [true])).length ≤
                (packBits w (acc ++ preBits k)).length := by
              rw [← heqB]
              exact packBits_length_mono hw0 (by simp)
            by_cases hin : a < r0 rC + (packBits w (acc ++ preBits k)).length
            · have hi : a - r0 rC < (packBits w (acc ++ preBits k)).length := by omega
              have heqA : r0 rC + (a - r0 rC) = a := by omega
              rw [← heqA, writeWords_in _ _ _ _ hi, writeWords_in _ _ _ _ hi]
            · rw [writeWords_out _ _ _ _ (Or.inr (by omega)), hq1.2.1, hrC0,
                writeWords_out _ _ _ _ (Or.inr (by omega)), hmA a (Or.inr haC),
                writeWords_out _ _ _ _ (Or.inr (by omega)),
                writeWords_out _ _ _ _ (Or.inr (by omega))]
        have hhp4' := hhp4; have hr1_4' := hr1_4
        simp only [regHp, rONE] at hhp4' hr1_4'
        have hm5_eq : ∀ a, a ≠ H + 2 → a ≠ H + 3 → c5.data.mem a = c4.data.mem a := by
          intro a ha2 ha3
          simp [c5, fig8TblStepPost, exec, RAMData.set, Function.update, RAMBinOp.eval,
            regHp, rD, rT, rI, rONE, hhp4', hr1_4', Nat.add_assoc, ha2, ha3]
        have hW4_words : WordsAt c5.data.mem (r0 rC) (packBits w (acc ++ preBits k)) := by
          intro j hj
          rw [hm5_eq (r0 rC + j) (by omega) (by omega), hm4_out (r0 rC + j) (Or.inr (by omega)),
            writeWords_in _ _ _ _ hj]
        have hc5_len : c5.data.regs regQ = (acc ++ preBits k).length := by
          have h5q : c5.data.regs regQ = c4.data.regs regQ := by
            simp [c5, fig8TblStepPost, exec, rD, rT, rI, regQ]
          rw [h5q, hq4.1]
          simp [accK, hpreStep, List.append_assoc]
        have hc5_rC : c5.data.regs rC = r0 rC := by
          have h5c : c5.data.regs rC = c4.data.regs rC := by
            simp [c5, fig8TblStepPost, exec, rD, rT, rI, rC]
          exact h5c.trans hrC4
        have heqFit : c5.data.regs rC + (acc ++ preBits k).length + (remBits k).length =
            c.data.regs rC + (acc ++ preBits (k + 1)).length + (remBits (k + 1)).length := by
          simp only [hc5_rC, hrC0, Nat.add_assoc, ← List.length_append, List.append_assoc,
            hSplitBits k (by omega), hSplitBits (k + 1) hkLe]
        exact ⟨x_tbl, p_rest, by omega,
          ⟨hw0,
           by simpa [c5, fig8TblStepPost, exec, rD, rT, rI, rONE] using hr1_4,
           by simpa [c5, fig8TblStepPost, exec, rD, rT, rI, rZ] using hrZ_4,
           by simpa [c5, fig8TblStepPost, exec, rD, rT, rI, rWR] using hrWR_4,
           by rwa [hc5_rC],
           hc5_len,
           by rw [heqFit]; exact hW.fit⟩,
          hHp0, hHC,
          fun a ha => by rw [hm5_eq a (by omega) (by omega)]; exact hm4_out a ha,
          by rw [hm5_eq H (by omega) (by omega), hm4_H0],
          by rw [hm5_eq (H + 1) (by omega) (by omega), hm4_H1],
          by
            have h1l : l.length - k = idx + 1 := by omega
            rw [h1l]
            simp [c5, fig8TblStepPost, exec, RAMData.set, RAMBinOp.eval,
              regHp, rD, rT, rI, rONE, hhp4', hr1_4', Nat.add_assoc, hm4_H2],
          by simp [c5, fig8TblStepPost, exec, RAMData.set, RAMBinOp.eval,
              regHp, rD, rT, rI, rONE, hhp4', hr1_4', Nat.add_assoc, hm4_H3],
          by simp [c5, fig8TblStepPost, exec, RAMData.set, RAMBinOp.eval,
              regHp, rD, rT, rI, rONE, hhp4', hr1_4', Nat.add_assoc, hm4_H3],
          fun i i1 i2 i3 i4 i5 i6 i7 i8 => by
            have he5 : c5.data.regs i = c4.data.regs i := by
              simp [c5, fig8TblStepPost, exec, i2, i3, i4]
            have he2 : c2.data.regs i = c1.data.regs i := by
              simp [c2, fig8TblLoadIdx, exec, i1, i4, i6]
            rw [he5, hq4.2.2 i i1 i2 i3 i4 i5 i6 i7 i8, hq3.2.2 i i4 i2 i5 i3 i7,
              he2, hq1.2.2 i i1 i2 i3 i4 i5 i6 i8, hfr i i1 i2 i3 i4 i5 i6 i7 i8],
          hRtbl, hRrest⟩
      · exact ⟨id, (detBT_vac (spec := spec) (w := w) (M := M) (p := p)
          (oL + 1) lb (tBk k) id (fun _ c' => Inv k c') (fun _ => B₀)).mono
          (fun _ ⟨_, _, hkLe', _⟩ => absurd hkLe' hkLe) (fun _ _ _ h => h)
          (fun _ _ _ => le_rfl) le_rfl⟩
    obtain ⟨gLoop, hLoop⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p)
      (o := oL) (lb := lb) tBk (.eq rI rZ) Inv (fun c => c.data.regs rI) B₀
      hbr hj
      (fun _ _ pc' ⟨x_tbl, p_rest, hk, hW, hHp0, hHC, hm, hm0', hm1', hm2', hm3', hI, hfr,
          hRt, hRr⟩ =>
        ⟨x_tbl, p_rest, hk, wrPre_goto pc' hW, hHp0, hHC, hm, hm0', hm1', hm2', hm3', hI,
          hfr, hRt, hRr⟩)
      (fun _ _ ⟨_, _, _, hW, _, _, _, _, _, _, _, hI0, _⟩ => by simp [condHolds, hI0, hW.zero])
      (fun _ _ _ ⟨_, _, _, hW, _, _, _, _, _, _, _, hIS, _⟩ => by simp [condHolds, hIS, hW.zero])
      (fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, hIS, _⟩ => hIS)
      hBodyAll l.length
    let accEnd := acc ++ preBits 0
    obtain ⟨gNil, hNil0⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) regQ false
      accEnd oF regQ_ge13 hnil
    have hNil := (DetBT.len_eq (DetBT.of_detB_blockTouched hNil0
      (wrConst_blockTouched regQ regQ_ge13 false accEnd oF hnil))
      (wrConst_length regQ false oF)).mono
      (Pre' := Inv 0)
      (Q' := fun e e1 => Inv 0 e ∧ WrPost w regQ accEnd [false] e e1)
      (B' := fun _ => B₀)
      (fun _ ⟨_, _, _, hW, _⟩ =>
        wrPre_mono (by simpa [accEnd, remBits, Nat.sub_zero, List.drop_length,
          encodeListBits] using hW) (by simp))
      (fun _ _ he hq => ⟨he, hq⟩)
      (fun c _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, hfr, _, _⟩ => by
        have hrC0 : c.data.regs rC = r0 rC :=
          hfr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)
        have heqL : accEnd.length + 1 ≤ acc.length + totalBits.length := by
          have hs0 := hSplitBits 0 (Nat.zero_le _)
          dsimp only [remBits] at hs0
          simp only [Nat.sub_zero, List.drop_length, encodeListBits, List.cons_append] at hs0
          dsimp only [accEnd]
          rw [List.length_append, ← hs0, List.length_append, List.length_cons]
          omega
        rw [hrC0, hB₀]
        exact Nat.add_le_add_left (wordsFor_mono heqL) _)
      le_rfl
    have hLoadR := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [.load rR regHp] (oF + 12)
      (Pre := fun e1 => e1.data.regs regHp = H ∧ H + 4 ≤ r0 rC)
      (B := fun _ => B₀) hloadR
      (fun _ _ => by simp [SafeAll, Safe])
      (fun e1 ⟨hhp, hHC⟩ => by
        simp [InstrsTouchedBelow, InstrTouchedBelow, hhp, hB₀]; omega)) (rfl : _ = 1)).mono
      (Q' := fun e1 e2 => e2 = execs [.load rR regHp] e1) (t' := 1)
      (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) (by decide)
    obtain ⟨gSR, hSR⟩ := Computational.Proofs.WordRAM.Compile.Touched.MacroWord.detBT_param
      (spec := spec) (w := w) (M := M) (p := p)
      (o := oL + ((lb + 2) + 12 + 1)) (len := Srest.len) (t := Srest.time (γv, (cur?, tc)))
      (fun e => NSerPre w enc regQ hb H (e.data.regs rR) (.prod tA (.prod tB .nat))
        (γv, (cur?, tc)) [] (accEnd ++ [false]) (Srest.bits (γv, (cur?, tc))).length e)
      (fun e => e.data.regs rR)
      (fun Rcur e => NSerPre w enc regQ hb H Rcur (.prod tA (.prod tB .nat))
        (γv, (cur?, tc)) [] (accEnd ++ [false]) (Srest.bits (γv, (cur?, tc))).length e ∧
        e.data.regs rR = Rcur)
      (WrPost w regQ (accEnd ++ [false]) (Srest.bits (γv, (cur?, tc))))
      (fun e => e.data.regs rC + wordsFor w ((accEnd ++ [false]).length +
        (Srest.bits (γv, (cur?, tc))).length))
      (fun _ h => ⟨h, rfl⟩)
      (fun Rcur => by
        have hoF13 : oF + 13 = oL + ((lb + 2) + 12 + 1) := by dsimp only [oF]; omega
        obtain ⟨gS, hS⟩ := hSrest.detBT (spec := spec) M p (oL + ((lb + 2) + 12 + 1)) hb H Rcur
          (γv, (cur?, tc)) (accEnd ++ [false]) (hoF13 ▸ hSrest')
        exact ⟨gS, hS.mono (fun _ h => h.1) (fun _ _ _ hq _ => hq) (fun _ _ _ => le_rfl) le_rfl⟩)
    have hLN := detBT_seq hLoop hNil (fun _ _ _ h => h)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hLNL := detBT_seq hLN hLoadR
      (fun _ _ _ ⟨_, ⟨_, _, _, _, hHp0, hHC, _, _, _, _, _, _, hfrL, _, _⟩, hqN⟩ =>
        ⟨(hqN.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans
          ((hfrL regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hHp0), hHC⟩)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hAll := detBT_seq (DetBT.len_eq hLNL (by omega : lb + 2 + 12 + 1 = (lb + 2) + 12 + 1)) hSR
      (fun _ _ _ ⟨⟨_, ⟨_, p_rest, _, hW0, hHp0, hHC, hm0',
          hmH0, _, _, _, _, hfrL, _, hRrest⟩, hqN⟩, rfl⟩ => by
        set e0 := gLoop _
        set e1 := gNil e0
        set e2 := execs [.load rR regHp] e1
        have hrC_L : e0.data.regs rC = r0 rC :=
          hfrL rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)
        have hhp_L : e0.data.regs regHp = H :=
          (hfrL regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hHp0
        have hWN : WrPre w regQ (accEnd ++ [false]) (Srest.bits (γv, (cur?, tc))).length e1 :=
          wrPre_after_post regQ_ge13
            (wrPre_mono hW0 (by
              dsimp only [remBits]
              simp [List.drop_length, encodeListBits]; omega))
            hqN
        have hhp_1 : e1.data.regs regHp = H :=
          (hqN.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hhp_L
        have hrC_1 : e1.data.regs rC = r0 rC :=
          (hqN.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hrC_L
        have hm1_H0 : e1.data.mem H = p_rest := by
          rw [hqN.2.1, hrC_L, writeWords_below _ _ _ (by omega), hmH0]
        have hag2 : AgreeOn hb H m0 e2.data.mem := fun a _ ha => by
          change e1.data.mem a = m0 a
          rw [hqN.2.1, hrC_L, writeWords_below _ _ _ (by omega), hm0' a (Or.inl ha),
            writeWords_below _ _ _ (by omega)]
        have hrR_2 : e2.data.regs rR = p_rest := by
          change e1.data.mem (e1.data.regs regHp) = p_rest
          rw [hhp_1, hm1_H0]
        refine ⟨⟨hw0,
          by simpa [e2, exec, rR, rONE] using hWN.one,
          by simpa [e2, exec, rR, rZ] using hWN.zero,
          by simpa [e2, exec, rR, rWR] using hWN.wr,
          by simpa [e2, exec, rR, rC] using hWN.words,
          by simpa [e2, exec, rR, regQ] using hWN.len,
          by simpa [e2, exec, rR, rC] using hWN.fit⟩,
          rfl, by simpa [e2, exec, rR, regHp, rC, hhp_1, hrC_1] using (show H ≤ r0 rC by omega),
          trivial, ?_⟩
        simp only [navFrom, hrR_2]
        exact Repr_stable w enc hag2 (.prod tA (.prod tB .nat)) (γv, (cur?, tc)) p_rest hRrest)
      (fun _ _ _ => le_rfl)
      (fun _ _ _ ⟨⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, hfrL, _, _⟩, hqN⟩, rfl⟩ => by
        set e0 := gLoop _
        set e1 := gNil e0
        have hrC_L : e0.data.regs rC = r0 rC :=
          hfrL rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)
        have hrC_1 : e1.data.regs rC = r0 rC :=
          (hqN.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hrC_L
        have hrC_2 : (execs [.load rR regHp] e1).data.regs rC = r0 rC := by
          simpa [exec, rR, rC] using hrC_1
        have heqL : (accEnd ++ [false]).length + (Srest.bits (γv, (cur?, tc))).length =
            acc.length + totalBits.length := by
          have hs0 := hSplitBits 0 (Nat.zero_le _)
          dsimp only [remBits] at hs0
          simp only [Nat.sub_zero, List.drop_length, encodeListBits, List.cons_append,
            List.nil_append] at hs0
          dsimp only [accEnd]
          rw [List.length_append, List.length_append, List.length_singleton, ← hs0,
            List.length_append, List.length_cons]
          omega
        rw [hrC_2, heqL, hB₀])
    refine ⟨_, (DetBT.len_eq hAll (by omega)).mono
      (fun d ⟨⟨x_tbl0, p_rest0, hW_d0, hHp_d0, hHC_d0, hm0_d0, hm1_d0, hm2_d0, hm3_d0, hI_d0,
        hRt_d0, hRr_d0⟩, hmr⟩ => ?_)
      (fun _ _ _ _ => fun _ => trivial)
      (fun d _ ⟨_, hmr⟩ => by
        have hr0 : d.data.regs = r0 := congrArg Prod.snd hmr
        rw [hr0, hB₀])
      (by omega)⟩
    have hm0 : d.data.mem = m0 := congrArg Prod.fst hmr
    have hr0 : d.data.regs = r0 := congrArg Prod.snd hmr
    subst hm0; subst hr0
    have hlEq : l.length = tc + 1 := by simp [l]
    refine ⟨x_tbl0, p_rest0, le_rfl, ?_, hHp_d0, hHC_d0, ?_, hm0_d0, hm1_d0,
      by rw [Nat.sub_self]; exact hm2_d0, by rw [hlEq]; exact hm3_d0, by rw [hlEq]; exact hI_d0,
      fun _ _ _ _ _ _ _ _ _ => rfl, hRt_d0, hRr_d0⟩
    · simpa [preBits, remBits, totalBits, Nat.sub_self] using hW_d0
    · intro a _
      simp only [preBits, Nat.sub_self, List.take_zero, List.flatMap_nil, List.append_nil]
      exact congrFun (writeWords_self hW_d0.words).symm a
  obtain ⟨_, hR'⟩ := hRest
  have hSetupRegs : ∀ (c : RAMCfg numRegs) (i : Fin numRegs),
      i ≠ rT → i ≠ rD → i ≠ rI → i ≠ rN → i ≠ rSB →
      (execs fig8TailSetup c).data.regs i = c.data.regs i := by
    intro c i h1 h2 h3 h4 h5
    simp [fig8TailSetup, exec, RAMData.set, h1, h2, h3, h4, h5]
  have hSetupMem : ∀ (c : RAMCfg numRegs),
      c.data.regs regHp = H → c.data.regs rONE = 1 → c.data.regs rZ = 0 →
      c.data.regs rX = navFrom c.data.mem R π →
      (execs fig8TailSetup c).data.mem =
        Function.update
          (Function.update
            (Function.update
              (Function.update c.data.mem H (c.data.mem (navFrom c.data.mem R π + 1)))
              (H + 1) (c.data.mem (navFrom c.data.mem R π)))
            (H + 2) 0)
          (H + 3)
          (c.data.mem (c.data.mem (c.data.mem (navFrom c.data.mem R π + 1) + 1) + 1) + 1) := by
    intro c hhp h1o hZ0 hX
    simp only [regHp, rONE, rZ, rX] at hhp h1o hZ0 hX
    simp [fig8TailSetup, exec, RAMData.set, RAMBinOp.eval,
      regHp, rX, rT, rD, rI, rN, rSB, rONE, rZ, hhp, h1o, hZ0, hX, Nat.add_assoc]
  have hSetupBT' := hSetupBT.mono (Q' := fun c c' => c' = execs fig8TailSetup c)
    (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) le_rfl
  have hSR_seq := detBT_seq hSetupBT' hR'
    (fun c _ ⟨hc', hX⟩ rfl => by
      obtain ⟨_, _, hxH, hRtbl, hRrest⟩ := hc'.base.repr
      have htcEq : c.data.mem (c.data.mem (c.data.mem (navFrom c.data.mem R π + 1) + 1) + 1) =
          tc := hRrest.2.2.2.2.2.2.2.2.1
      set d := execs fig8TailSetup c
      set p_tail := navFrom c.data.mem R π
      have hhp : c.data.regs regHp = H := hc'.hpEq
      have h1o : c.data.regs rONE = 1 := hc'.base.wrPre.one
      have hZ0 : c.data.regs rZ = 0 := hc'.base.wrPre.zero
      have hH4 : H + 4 ≤ c.data.regs rC := hc'.hp4LeC
      have hdMem := hSetupMem c hhp h1o hZ0 hX
      have hdrHp : d.data.regs regHp = c.data.regs regHp :=
        hSetupRegs c regHp (by decide) (by decide) (by decide) (by decide) (by decide)
      have hdrC : d.data.regs rC = c.data.regs rC :=
        hSetupRegs c rC (by decide) (by decide) (by decide) (by decide) (by decide)
      have hdr1 : d.data.regs rONE = c.data.regs rONE :=
        hSetupRegs c rONE (by decide) (by decide) (by decide) (by decide) (by decide)
      have hdrZ : d.data.regs rZ = c.data.regs rZ :=
        hSetupRegs c rZ (by decide) (by decide) (by decide) (by decide) (by decide)
      have hdrWR : d.data.regs rWR = c.data.regs rWR :=
        hSetupRegs c rWR (by decide) (by decide) (by decide) (by decide) (by decide)
      have hdrQ : d.data.regs regQ = c.data.regs regQ :=
        hSetupRegs c regQ (by decide) (by decide) (by decide) (by decide) (by decide)
      have hdm_out : ∀ a, (a < H ∨ c.data.regs rC ≤ a) → d.data.mem a = c.data.mem a := by
        intro a ha
        rw [hdMem,
          Function.update_of_ne (by omega),
          Function.update_of_ne (by omega),
          Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      have hag : AgreeOn hb H c.data.mem d.data.mem :=
        fun a _ ha => hdm_out a (Or.inl ha)
      refine ⟨c.data.mem p_tail, c.data.mem (p_tail + 1), ?_,
        hdrHp.trans hhp,
        hdrC ▸ hH4,
        ?_, ?_, ?_, ?_, ?_,
        Repr_stable w enc hag (.tbl u) vrTbl _ hRtbl,
        Repr_stable w enc hag (.prod tA (.prod tB .nat)) (γv, (cur?, tc)) _ hRrest⟩
      · obtain ⟨hw0, ho0, hz0, hwr0, hwd0, hl0, hf0⟩ := hc'.base.wrPre
        refine ⟨hw0, hdr1.trans ho0, hdrZ.trans hz0, hdrWR.trans hwr0, fun j hj => ?_,
          hdrQ.trans hl0, hdrC ▸ hf0⟩
        rw [hdrC, hdm_out (c.data.regs rC + j) (Or.inr (Nat.le_add_right _ _))]
        exact hwd0 j hj
      · rw [hdMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]
      · rw [hdMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · rw [hdMem, Function.update_of_ne (by omega), Function.update_self]
      · rw [hdMem, Function.update_self, htcEq]
      · simp only [rONE, rX] at h1o hX
        simp [d, fig8TailSetup, exec, RAMData.set, Function.update, RAMBinOp.eval,
          regHp, rX, rT, rD, rI, rN, rSB, rONE, rZ, h1o, hX, htcEq])
    (fun _ _ _ => le_rfl)
    (fun c _ _ rfl => by
      rw [hSetupRegs c rC (by decide) (by decide) (by decide) (by decide) (by decide)])
  have hSR_seq' := DetBT.len_eq hSR_seq (show 15 + (lb + 2 + 12 + 1 + Srest.len) =
      15 + ((42 + Sopt.len + 2) + (12 + (1 + Srest.len))) by dsimp only [lb]; omega)
  exact blockTouched_after_navSer4 regQ_ge13 hnav (by
    simpa [tser4TblPrefixRest, totalBits, l, List.length_append] using hSR_seq'.toBlockExitsTouched)

/-- `fig8StTailSer` meets `TSer4T`. -/
theorem fig8StTailSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) (π : List Bool) :
    TSer4T (fig8StTailSer (ℓ := ℓ) (Pt := Pt) w π) :=
  tser4TblPrefixRest_t (optRecvSer_t w)
    (Computational.Proofs.WordRAM.Compile.Touched.Queries.sessFlatSer_t regQ_ge13
      (fig8StRestT ℓ Pt) rfl []) π

/-- `fig8StSer` (`PartyState`) meets `TSer4T`. -/
theorem fig8StSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) (π : List Bool) :
    TSer4T (fig8StSer (ℓ := ℓ) (Pt := Pt) w π) :=
  tser4Prod_t regQ_ge13
    (Computational.Proofs.WordRAM.Compile.Touched.Queries.sessFlatSer_t regQ_ge13 .bool rfl
      (π ++ [false]))
    (tser4Prod_t regQ_ge13
      (Computational.Proofs.WordRAM.Compile.Touched.Queries.sessFlatSer_t regQ_ge13 BV256 rfl
        ((π ++ [true]) ++ [false]))
      (tser4Prod_t regQ_ge13
        (Computational.Proofs.WordRAM.Compile.Touched.Queries.sessFlatSer_t regQ_ge13
          (.opt fsSendStT) rfl (((π ++ [true]) ++ [true]) ++ [false]))
        (fig8StTailSer_t w (((π ++ [true]) ++ [true]) ++ [true]))))

/-- **`fig8SmRTSer` meets `TSer4T`!** -/
theorem fig8SmRTSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) :
    TSer4T (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w) :=
  tser4UntaggedSum_t regQ_ge13
    (ofNSerI_t4 (Computational.Proofs.WordRAM.Compile.Touched.Queries.sessFlatSer_t regQ_ge13
      (.opt fig8CtT) rfl [true]))
    (tser4UntaggedSum_t regQ_ge13
      (ofNSerI_t4 (Computational.Proofs.WordRAM.Compile.Touched.Queries.sessFlatSer_t regQ_ge13
        (.opt (smRrT (.prod lpubT PlainT))) rfl ([true] ++ [true])))
      (tser4Opt_t regQ_ge13 (fig8StSer_t w (([true] ++ [true]) ++ [false]))))

/-! ### 2b.4 `SerNatOKPOutT`, `serNatOKPT_of_nwTSer4Code`, `fig8SmRSerCode_serNatOKPT_split`, & `nativeRC_handle_touched_lt_out` -/

/-- Generalization of `NativePhase.SerNatOKPT` allowing `regOut` to shift into `[regHp, regHp + tS)`
(such as `fig8SerShiftPre` setting `regOut := regHp + 4`) while bounding the halt output window by
`c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ c.data.regs regHp + tS` and touched words
strictly below `c.data.regs regHp + tS`. -/
@[expose] def SerNatOKPOutT {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len HB Hmax tS : Nat) (t : Ty S)
    (P : t.denote → Prop) (Extra : RAMCfg numRegs → Prop)
    (Out : List Bool → t.denote → Prop) : Prop :=
  ∃ tS' hw : Nat, tS' + hw ≤ tS ∧
    (∀ v : t.denote, P v → ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o len (SerNatPre w enc HB Hmax tS t v Extra)
        (fun c c' => SerNatPost w hw Out v c c' ∧
          c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ c.data.regs regHp + tS)
        tS' (fun c => pure (some (g c)))) ∧
    ∀ v : t.denote, P v →
      BlockTouched (spec := spec) w M p o len (SerNatPre w enc HB Hmax tS t v Extra)
        (fun c => c.data.regs regHp + tS)

theorem SerNatOKPOutT.toSerNatOKP {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len HB Hmax tS : Nat} {t : Ty S}
    {P : t.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    {Out : List Bool → t.denote → Prop}
    (h : SerNatOKPOutT (spec := spec) w M enc p o len HB Hmax tS t P Extra Out) :
    SerNatOKP (spec := spec) w M enc p o len HB Hmax tS t P Extra Out := by
  obtain ⟨tS', hw, hsum, h1, _⟩ := h
  exact ⟨tS', hw, hsum, fun v hv => by
    obtain ⟨g, hg⟩ := h1 v hv
    exact ⟨g, block_mono hg (fun _ _ hp => hp) (fun _ _ _ _ _ hp => hp.1) le_rfl⟩⟩

/-- **`nwTSer4Code S0 regX o` (`hS0 : TSer4T S0`) meets `SerNatOKPOutT`!** -/
theorem serNatOKPT_of_nwTSer4Code {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (S0 : TSer4 w enc regQ t []) (hS0 : TSer4T S0)
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : t.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (11 + S0.time v) ≤ tS)
    (hc : BlockAt p o (nwTSer4Code S0 regX o)) :
    SerNatOKPOutT (spec := spec) w M enc p o (11 + S0.len) HB Hmax tS t P Extra
      (fun bs v => bs = S0.bits v) := by
  refine ⟨tS / 2, tS / 2, by omega, fun v hvP => ?_, fun v hvP => ?_⟩
  · have hvtS := htS v hvP
    have hbt := S0.bits_le_time v
    obtain ⟨hShift, hrest⟩ := blockAt_app hc fig8SerShiftPre_length
    obtain ⟨hbP, hbS⟩ := blockAt_app hrest (nwSerPre_length w regX regQ)
    rw [show o + 6 + 5 = o + 11 by omega] at hbS
    have h1fit : Fits w 1 := fits_one hw
    have hS1 : DetB (spec := spec) w M p o 6
        (SerNatPre w enc HB Hmax tS t v Extra)
        (execs fig8SerShiftPre) (fun c c' => c' = execs fig8SerShiftPre c) 6 :=
      (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p) fig8SerShiftPre o hShift)
        fig8SerShiftPre_length).mono'
        (fun c ⟨_, _, _, _, hHm, hFit, _⟩ => by
          have hf4 : Fits w (c.data.regs regHp + 4) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hFit
          have hf3 : Fits w (c.data.regs regHp + 3) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hf4
          have hf2 : Fits w (c.data.regs regHp + 2) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hf4
          have hf1 : Fits w (c.data.regs regHp + 1) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hf4
          simp only [regHp] at hf1 hf2 hf3 hf4
          simp [fig8SerShiftPre, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
            regHp, regOut, regC, rT, h1fit, hf1, hf2, hf3, hf4])
        (fun _ _ _ _ => rfl) le_rfl
    have hS2 : DetB (spec := spec) w M p (o + 6) 5
        (fun _ => True)
        (execs (nwSerPre w regX regQ)) (fun d d' => d' = execs (nwSerPre w regX regQ) d) 5 :=
      (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
        (nwSerPre w regX regQ) (o + 6) hbP) (nwSerPre_length w regX regQ)).mono'
        (fun d _ => nwSerPre_safe hw regX regQ d)
        (fun _ _ _ _ => rfl) le_rfl
    obtain ⟨gMid, hMid⟩ := det_param (spec := spec) (w := w) (M := M) (p := p)
      (o := o + 11) (len := S0.len) (t := S0.time v)
      (fun d => NSerPre4 w enc regQ HB (d.data.regs regHp) (d.data.regs rR) t v [] []
        (S0.bits v).length d)
      (fun d => (d.data.regs regHp, d.data.regs rR))
      (fun hr d => NSerPre4 w enc regQ HB hr.1 hr.2 t v [] [] (S0.bits v).length d ∧
        (d.data.regs regHp, d.data.regs rR) = hr)
      (fun d c' => TWrPost4 w (d.data.regs regHp) regQ [] (S0.bits v) d c')
      (fun _ h => ⟨h, rfl⟩)
      (fun hr => by
        obtain ⟨g, hg⟩ := S0.ok (spec := spec) M p (o + 11) HB hr.1 hr.2 v [] hbS
        exact ⟨g, hg.mono' (fun _ h => h.1) (fun d _ ⟨_, hEq⟩ hq _ => by
          have hHp : d.data.regs regHp = hr.1 := congrArg Prod.fst hEq
          rwa [hHp]) le_rfl⟩)
    have h12 := DetB.len_eq (len' := 11) (det_seq hS1 hS2 (fun _ _ _ _ => trivial)) rfl
    have h123 := det_seq h12 hMid (fun c _ ⟨hR, _, _, _, hHm, hFit, _⟩ ⟨rfl, rfl⟩ => by
      set d0 := execs fig8SerShiftPre c
      set d1 := execs (nwSerPre w regX regQ) d0
      have hd0_mem : d0.data.mem = c.data.mem := rfl
      have hd0_hp : d0.data.regs regHp = c.data.regs regHp := by
        simp [d0, fig8SerShiftPre, exec, RAMData.set, regHp, regOut, regC, rT]
      have hd0_X : d0.data.regs regX = c.data.regs regX := by
        simp [d0, fig8SerShiftPre, exec, RAMData.set, regX, regOut, regC, rT]
      have hd0_C : d0.data.regs rC = c.data.regs regHp + 4 := by
        simp [d0, fig8SerShiftPre, exec, RAMData.set, RAMBinOp.eval, rC, regC, regOut, regHp, rT]
      obtain ⟨m1, rR1, rONE1, rZ1, rWR1, rL1, ro1⟩ := nwSerPre_facts w regX regQ regQ_ge13 d0
      have rHp1 : d1.data.regs regHp = c.data.regs regHp :=
        (ro1 regHp (by decide) (by decide) (by decide) (by decide)
          (lenR_ne regQ_ge13 (by decide)).symm).trans hd0_hp
      have rC1 : d1.data.regs rC = c.data.regs regHp + 4 :=
        (ro1 rC (by decide) (by decide) (by decide) (by decide)
          (lenR_ne regQ_ge13 (by decide)).symm).trans hd0_C
      have hW0 : WordsAt d1.data.mem (d1.data.regs rC) (packBits w []) := by
        intro _ hk
        have h0 : wordsFor w 0 = 0 := by
          simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
        have hk' : _ < wordsFor w ([] : List Bool).length := packBits_length hw [] ▸ hk
        simp [h0] at hk'
      refine ⟨⟨⟨hw, rONE1, rZ1, rWR1, hW0, rL1, ?_⟩, rfl, ?_, trivial, ?_⟩, rfl, ?_⟩
      · rw [rC1, List.length_nil]; exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hFit
      · rw [rHp1, rC1]; omega
      · rw [rHp1, m1, hd0_mem, rR1, hd0_X]; exact hR
      · rw [rHp1, rC1])
    refine ⟨_, h123.mono (fun _ h => h) ?_ (by omega)⟩
    rintro c c2 ⟨_, _, _, _, _, hHm, hFit, _⟩ ⟨hpc', -, -, hq⟩
    set d0 := execs fig8SerShiftPre c
    set d1 := execs (nwSerPre w regX regQ) d0
    have hd0_mem : d0.data.mem = c.data.mem := rfl
    have hd0_hp : d0.data.regs regHp = c.data.regs regHp := by
      simp [d0, fig8SerShiftPre, exec, RAMData.set, regHp, regOut, regC, rT]
    have hd0_fp : d0.data.regs regFp = c.data.regs regFp := by
      simp [d0, fig8SerShiftPre, exec, RAMData.set, regFp, regOut, regC, rT]
    have hd0_st : d0.data.regs regSt = c.data.regs regSt := by
      simp [d0, fig8SerShiftPre, exec, RAMData.set, regSt, regOut, regC, rT]
    have hd0_Out : d0.data.regs regOut = c.data.regs regHp + 4 := by
      simp [d0, fig8SerShiftPre, exec, RAMData.set, RAMBinOp.eval, regOut, regHp, regC, rT]
    have hd0_C : d0.data.regs rC = c.data.regs regHp + 4 := by
      simp [d0, fig8SerShiftPre, exec, RAMData.set, RAMBinOp.eval, rC, regC, regOut, regHp, rT]
    obtain ⟨m1, _, _, _, _, _, ro1⟩ := nwSerPre_facts w regX regQ regQ_ge13 d0
    have rHp1 : d1.data.regs regHp = c.data.regs regHp :=
      (ro1 regHp (by decide) (by decide) (by decide) (by decide)
        (lenR_ne regQ_ge13 (by decide)).symm).trans hd0_hp
    have rFp1 : d1.data.regs regFp = c.data.regs regFp :=
      (ro1 regFp (by decide) (by decide) (by decide) (by decide)
        (lenR_ne regQ_ge13 (by decide)).symm).trans hd0_fp
    have rSt1 : d1.data.regs regSt = c.data.regs regSt :=
      (ro1 regSt (by decide) (by decide) (by decide) (by decide)
        (by decide : regQ ≠ regSt).symm).trans hd0_st
    have rOut1 : d1.data.regs regOut = c.data.regs regHp + 4 :=
      (ro1 regOut (by decide) (by decide) (by decide) (by decide)
        (by decide : regQ ≠ regOut).symm).trans hd0_Out
    have rC1 : d1.data.regs rC = c.data.regs regHp + 4 :=
      (ro1 rC (by decide) (by decide) (by decide) (by decide)
        (lenR_ne regQ_ge13 (by decide)).symm).trans hd0_C
    have rOut2 : c2.data.regs regOut = c.data.regs regHp + 4 :=
      (hq.2.2 regOut (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans rOut1
    have rHp2 : c2.data.regs regHp = c.data.regs regHp :=
      (hq.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans rHp1
    have rFp2 : c2.data.regs regFp = c.data.regs regFp :=
      (hq.2.2 regFp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans rFp1
    have rSt2 : c2.data.regs regSt = c.data.regs regSt :=
      (hq.2.2 regSt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans rSt1
    have rLen2 : c2.data.regs regLen = (S0.bits v).length := by
      rw [regLen_eq_regQ, hq.1, List.nil_append]
    have hwfLe : wordsFor w (S0.bits v).length ≤ (S0.bits v).length :=
      wordsFor_le_self w (S0.bits v).length
    refine ⟨hpc', ⟨?_, ?_, ?_, rHp2, rFp2, rSt2, fun a ha => ?_⟩, ?_⟩
    · simp only [haltOut]
      rw [rOut2, rLen2]
      have hcongr : unpackWords w c2.data.mem (c.data.regs regHp + 4) (S0.bits v).length =
          unpackWords w (writeWords c.data.mem (c.data.regs regHp + 4) (packBits w (S0.bits v)))
            (c.data.regs regHp + 4) (S0.bits v).length := by
        unfold unpackWords
        congr 2
        funext i
        have hm := hq.2.1 (c.data.regs regHp + 4 + i) (Or.inr (by rw [rC1]; omega))
        rw [List.nil_append, m1, hd0_mem, rC1] at hm
        exact congrArg (wordBits w) hm
      rw [hcongr]
      exact unpackWords_writeWords_packBits hw c.data.mem (c.data.regs regHp + 4) (S0.bits v)
    · rw [rOut2, rLen2]; exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hFit
    · rw [rLen2]; omega
    · have hm := hq.2.1 a (Or.inl (by rwa [rHp1]))
      rw [hm, List.nil_append, m1, hd0_mem, rC1, writeWords_below _ _ _ (by omega)]
    · rw [rOut2, rLen2]; omega
  · have hvtS := htS v hvP
    have hbt := S0.bits_le_time v
    have hwfLe : wordsFor w (S0.bits v).length ≤ (S0.bits v).length :=
      wordsFor_le_self w (S0.bits v).length
    obtain ⟨hShift, hrest⟩ := blockAt_app hc fig8SerShiftPre_length
    obtain ⟨hbP, hbS⟩ := blockAt_app hrest (nwSerPre_length w regX regQ)
    rw [show o + 6 + 5 = o + 11 by omega] at hbS
    have h1fit : Fits w 1 := fits_one hw
    have hP : ∃ g, DetBT (spec := spec) w M p o (11 + S0.len)
        (SerNatPre w enc HB Hmax tS t v Extra) g (fun _ _ => True)
        (11 + S0.time v) (fun c => c.data.regs regHp + tS) := by
      refine detBT_point _ _ _ (fun c0 _ ⟨hR, _, _, _, hHm, hFit, _⟩ => ?_)
      set B₀ := c0.data.regs regHp + tS with hB₀
      have hS1 := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        fig8SerShiftPre o (Pre := fun c => c = c0) (B := fun _ => B₀) hShift
        (fun c ec => by
          subst c
          have hf4 : Fits w (c0.data.regs regHp + 4) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hFit
          have hf3 : Fits w (c0.data.regs regHp + 3) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hf4
          have hf2 : Fits w (c0.data.regs regHp + 2) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hf4
          have hf1 : Fits w (c0.data.regs regHp + 1) := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hf4
          simp only [regHp] at hf1 hf2 hf3 hf4
          simp [fig8SerShiftPre, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
            regHp, regOut, regC, rT, h1fit, hf1, hf2, hf3, hf4])
        (fun c ec => by subst c; simp [fig8SerShiftPre, InstrsTouchedBelow, InstrTouchedBelow]))
        fig8SerShiftPre_length).mono
        (fun _ e => e) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) le_rfl
      have hS2 := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        (nwSerPre w regX regQ) (o + 6) (Pre := fun _ => True) (B := fun _ => B₀) hbP
        (fun d _ => nwSerPre_safe hw regX regQ d)
        (fun _ _ => by simp [nwSerPre, InstrsTouchedBelow, InstrTouchedBelow]))
        (nwSerPre_length w regX regQ)).mono
        (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) le_rfl
      set d0 := execs fig8SerShiftPre c0
      set d1 := execs (nwSerPre w regX regQ) d0
      obtain ⟨_, hMid⟩ := hS0.detBT (spec := spec) M p (o + 11) HB (c0.data.regs regHp)
        (c0.data.regs regX) v [] hbS
      have h12 := DetBT.len_eq (detBT_seq hS1 hS2 (fun _ _ _ _ => trivial)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (rfl : 6 + 5 = 11)
      have h123 := detBT_seq h12 hMid
        (fun c _ ec _ => by
          subst c
          have hd0_mem : d0.data.mem = c0.data.mem := rfl
          have hd0_hp : d0.data.regs regHp = c0.data.regs regHp := by
            simp [d0, fig8SerShiftPre, exec, RAMData.set, regHp, regOut, regC, rT]
          have hd0_X : d0.data.regs regX = c0.data.regs regX := by
            simp [d0, fig8SerShiftPre, exec, RAMData.set, regX, regOut, regC, rT]
          have hd0_C : d0.data.regs rC = c0.data.regs regHp + 4 := by
            simp [d0, fig8SerShiftPre, exec, RAMData.set, RAMBinOp.eval, rC, regC, regOut, regHp, rT]
          obtain ⟨m1, rR1, rONE1, rZ1, rWR1, rL1, ro1⟩ := nwSerPre_facts w regX regQ regQ_ge13 d0
          have rHp1 : d1.data.regs regHp = c0.data.regs regHp :=
            (ro1 regHp (by decide) (by decide) (by decide) (by decide)
              (lenR_ne regQ_ge13 (by decide)).symm).trans hd0_hp
          have rC1 : d1.data.regs rC = c0.data.regs regHp + 4 :=
            (ro1 rC (by decide) (by decide) (by decide) (by decide)
              (lenR_ne regQ_ge13 (by decide)).symm).trans hd0_C
          have hW0 : WordsAt d1.data.mem (d1.data.regs rC) (packBits w []) := by
            intro _ hk
            have h0 : wordsFor w 0 = 0 := by
              simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
            have hk' : _ < wordsFor w ([] : List Bool).length := packBits_length hw [] ▸ hk
            simp [h0] at hk'
          refine ⟨⟨⟨hw, rONE1, rZ1, rWR1, hW0, rL1, ?_⟩, ?_, ?_, trivial, ?_⟩, rHp1, ?_⟩
          · rw [rC1, List.length_nil]; exact Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hFit
          · exact rR1.trans hd0_X
          · rw [rC1]; omega
          · dsimp only [navFrom]; rw [m1, hd0_mem]; exact hR
          · exact rC1 ▸ Nat.le_refl _)
        (fun _ _ _ => le_rfl)
        (fun c _ ec _ => by
          subst c
          have hd0_C : d0.data.regs rC = c0.data.regs regHp + 4 := by
            simp [d0, fig8SerShiftPre, exec, RAMData.set, RAMBinOp.eval, rC, regC, regOut, regHp, rT]
          obtain ⟨_, _, _, _, _, _, ro1⟩ := nwSerPre_facts w regX regQ regQ_ge13 d0
          have rC1 : d1.data.regs rC = c0.data.regs regHp + 4 :=
            (ro1 rC (by decide) (by decide) (by decide) (by decide)
              (lenR_ne regQ_ge13 (by decide)).symm).trans hd0_C
          rw [rC1, List.length_nil, Nat.zero_add, hB₀]
          omega)
      exact ⟨_, h123.mono (fun _ e => e) (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl⟩
    obtain ⟨_, hP'⟩ := hP
    exact hP'.toBlockTouched

/-- **Arm-split `SerNatOKPOutT` for `fig8SmRSerCode`** (`96 * |bits r|` on arms 0/1,
`(18 * w + 320) * |bits r|` only on `.cr` arm 2). -/
theorem fig8SmRSerCode_serNatOKPT_split {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros}
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : (fig8SmCodec ℓ Pt).R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ r, P r → fig8SmRTSerBound (ℓ := ℓ) (Pt := Pt) w r ≤ tS)
    (hc : BlockAt p o (fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w o)) :
    SerNatOKPOutT (spec := spec) w M (aEnc ℓ Pt) p o (fig8SmRSerLen (ℓ := ℓ) (Pt := Pt) w)
      HB Hmax tS (fig8SmCodec ℓ Pt).R P Extra
      (fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r) :=
  serNatOKPT_of_nwTSer4Code (spec := spec) hw (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w)
    (fig8SmRTSer_t w)
    (fun r hr => by
      have hb := htS r hr
      rcases r with ct? | (rr? | st?)
      · have h0 := Computational.Proofs.WordRAM.Session.Fig8TightCodecs.fig8SmRTSer_time_le_arm0
          (ℓ := ℓ) (Pt := Pt) w ct?
        dsimp only [fig8SmRTSerBound] at hb
        omega
      · have h1 := Computational.Proofs.WordRAM.Session.Fig8TightCodecs.fig8SmRTSer_time_le_arm1
          (ℓ := ℓ) (Pt := Pt) w rr?
        dsimp only [fig8SmRTSerBound] at hb
        omega
      · have h2 := fig8SmRTSer_time_le (ℓ := ℓ) (Pt := Pt) w (.inr (.inr st?))
        dsimp only [fig8SmRTSerBound] at hb
        omega)
    hc

/-- **`192 * n`-slope `SerNatOKPOutT` for `fig8SmRSerCode` under `Fig8ROutBound`.** -/
theorem fig8SmRSerCode_serNatOKPT_outBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w n q : ℕ} (hw : 0 < w) {M : RAMMacros}
    {p : RAMProgram numRegs} {o HB Hmax tS : ℕ}
    {P : (fig8SmCodec ℓ Pt).R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (hOut : ∀ r, P r → Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
    (htS : fig8StepTS ℓ w n q ≤ tS)
    (hc : BlockAt p o (fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w o)) :
    SerNatOKPOutT (spec := spec) w M (aEnc ℓ Pt) p o (fig8SmRSerLen (ℓ := ℓ) (Pt := Pt) w)
      HB Hmax tS (fig8SmCodec ℓ Pt).R P Extra
      (fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r) :=
  fig8SmRSerCode_serNatOKPT_split (spec := spec) hw
    (fun r hr => (hOut r hr).tSerBound_le.trans htS) hc

/-- `serPreCode ++ ser` under `SerNatOKPOutT` satisfies `BlockSpec` (halt-window `≤ B`) +
`BlockTouched` (`< B`). -/
theorem serNatHaltOutT_spec {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o lS HB Hm tS B : Nat} (hB : Hm + tS ≤ B)
    {St : Ty S} {Pser : St.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    {Out : List Bool → St.denote → Prop}
    (hExtra : ∀ c, Extra c → Extra (execs serPreCode c))
    (hpre : BlockAt p o serPreCode)
    (hser : SerNatOKPOutT (spec := spec) w M enc p (o + 2) lS HB Hm tS St Pser Extra Out) :
    ∃ (tSH' : Nat) (gH : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p o (2 + lS)
        (fun c => ∃ u, Pser u ∧ Repr w enc HB (c.data.regs regHp) c.data.mem St u
            (c.data.regs regX) ∧
          HB ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS) ∧ Extra c)
        (fun _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B) tSH'
        (fun c => pure (some (gH c))) ∧
      BlockTouched (spec := spec) w M p o (2 + lS)
        (fun c => ∃ u, Pser u ∧ Repr w enc HB (c.data.regs regHp) c.data.mem St u
            (c.data.regs regX) ∧
          HB ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS) ∧ Extra c)
        (fun _ => B) := by
  obtain ⟨tS', hw', hsum, hser_sp, hser_tch⟩ := hser
  let PreV : { u : St.denote // Pser u } → RAMCfg numRegs → Prop := fun up c =>
    Repr w enc HB (c.data.regs regHp) c.data.mem St up.1 (c.data.regs regX) ∧
      HB ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS) ∧ Extra c
  obtain ⟨gH, hgH⟩ := blockSpec_choose (spec := spec) (w := w) (M := M) (p := p)
      (V := { u : St.denote // Pser u }) (o := o) (len := 2 + lS) (t := 2 + tS')
      (Pre := PreV)
      (Post := fun _ _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B)
      (fun ⟨u, huP⟩ => by
        obtain ⟨gS, hS⟩ := hser_sp u huP
        have h1 : BlockSpec (spec := spec) w M p o 2 (PreV ⟨u, huP⟩)
            (fun c c' => c' = execs serPreCode c) 2 (fun c => pure (some (execs serPreCode c))) :=
          block_mono (straight_spec (spec := spec) w M p serPreCode o hpre)
            (fun c _ _ => serPreCode_safe w c) (fun _ _ _ _ _ h => h) le_rfl
        have h12 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h1 hS (by
          rintro c - ⟨hr, hb, hH, hF, hEx⟩ - -
          obtain ⟨e1, e2, e3, _, _, e6, e7⟩ := serPreCode_exec c
          exact ⟨by rw [e3, e6, e7]; exact hr, by rw [e1, e3], by rw [e2, e3],
            by rw [e3]; exact hb, by rw [e3]; exact hH, hF, hExtra c hEx⟩)
        refine ⟨_, block_mono h12 (fun _ _ h => h) ?_ le_rfl⟩
        rintro c c'' - ⟨_, _, hH, _, _⟩ - ⟨_, -, _, hOutLe⟩
        obtain ⟨_, _, e3, _, _, _, _⟩ := serPreCode_exec c
        rw [e3] at hOutLe
        omega)
  have hS1 : BlockSpec (spec := spec) w M p o 2
      (fun c => ∃ up : { u : St.denote // Pser u }, PreV up c)
      (fun c c' => c' = execs serPreCode c) 2 (fun c => pure (some (execs serPreCode c))) :=
    block_mono (straight_spec (spec := spec) w M p serPreCode o hpre)
      (fun c _ _ => serPreCode_safe w c) (fun _ _ _ _ _ h => h) le_rfl
  have hT1 : BlockTouched (spec := spec) w M p o 2
      (fun c => ∃ up : { u : St.denote // Pser u }, PreV up c) (fun _ => B) :=
    (simple_blockExitsTouched serPreCode hpre rfl
      (fun _ _ _ => ⟨trivial, trivial, trivial⟩)).toBlockTouched
  have hT2 : BlockExitsTouched (spec := spec) w M p (o + 2) lS
      (fun d => ∃ u, Pser u ∧ SerNatPre w enc HB Hm tS St u Extra d) (fun _ => B) := by
    intro T' d c' hpc ⟨u, huP, hpreU⟩ hm
    obtain ⟨gSu, hSu⟩ := hser_sp u huP
    have hEx := blockExitsTouched_of_blockSpec hSu
      (fun _ _ hpc₁ hpreB hc₂ => touchedBelow_of_blockSpec hSu (hser_tch u huP) hpc₁ hpreB hc₂)
    obtain ⟨hpc', ht⟩ := hEx T' d c' hpc hpreU hm
    exact ⟨hpc', ht.mono (show d.data.regs regHp + tS ≤ B by have := hpreU.2.2.2.2.1; omega)⟩
  have hT12 := (blockExitsTouched_seq_of_left hS1 hT1 hT2 (fun _ _ _ => le_rfl) (by
    rintro c _ _ ⟨⟨u, huP⟩, hr, hb, hH, hF, hEx⟩ _ h'
    rw [h']
    obtain ⟨e1, e2, e3, _, _, e6, e7⟩ := serPreCode_exec c
    exact ⟨⟨u, huP, by rw [e3, e6, e7]; exact hr, by rw [e1, e3], by rw [e2, e3],
      by rw [e3]; exact hb, by rw [e3]; exact hH, hF, hExtra c hEx⟩, le_rfl⟩)).toBlockTouched
  exact ⟨2 + tS', gH,
    block_mono hgH (fun _ _ ⟨u, huP, hp⟩ => ⟨⟨u, huP⟩, hp⟩)
      (fun _ _ _ ⟨u, huP, hp⟩ _ hpost => hpost ⟨u, huP⟩ hp) le_rfl,
    hT12.mono (fun _ _ ⟨u, huP, hp⟩ => ⟨⟨u, huP⟩, hp⟩) (fun _ _ _ => le_rfl)⟩

/-- **`handlePCN` phase touched bound under `SerNatOKPOutT`.** -/
theorem handlePCN_touched_where_out {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} (cc : CodecCode S) (FB HB dst room Hm xMax lB tB : Nat)
    (hB : Hm + cc.tS ≤ B)
    {σ Qt Rt : Ty S} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Qt] (.prod Rt σ))
    {s : σ.denote} {q : Qt.denote} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {β : Type} {m : (Ty.prod Rt σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (handlePCN cc FB dst room xMax lB Qt Rt)
      (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body) lB tB
      snap bs cm (.cons s (.cons q .nil)) m Rel)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hWH : Fits w (Hm + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hHp_snap : HB ≤ snap.data.regs regHp) (hΔ : snap.data.regs regHp + cc.tD + tB ≤ Hm)
    (hin : InOK w HB bs)
    {InD : List Bool → Qt.denote → Prop} (hq : InD bs q)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body) 0 (cc.desLen Qt) HB cc.tD Qt InD)
    {Pser : Rt.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    {Out : List Bool → Rt.denote → Prop}
    (hExtra_pre : ∀ c, Extra c → Extra (execs serPreCode c))
    (hExtra_load : ∀ c, Repr w enc HB (c.data.regs regHp) c.data.mem Qt q (c.data.mem (FB + 1)) →
      HB ≤ c.data.regs regHp → Extra (execs (pairLoadCode dst) c))
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))), Pser v.1)
    (hser : SerNatOKPOutT (spec := wireSpec I) w M enc
      (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body)
      (cc.desLen Qt + 5 + lB + 7 + 2) (cc.serLen Rt) 0 Hm cc.tS Rt Pser Extra Out)
    {time : Env [σ, Qt] → Nat} (htime : time (.cons s (.cons q .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil)))
    (hok : CompOKGHT P w M enc Ans (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body)
      (handlePCN cc FB dst room xMax lB Qt Rt).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) (hdstB : FB + dst < B := by omega) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  set pc := handlePCN cc FB dst room xMax lB Qt Rt with hpcDef
  set Pprog := phaseProg pc body with hPdef
  set lD := cc.desLen Qt with hlD
  set lS := cc.serLen Rt with hlS
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  have hFm : Fits w Hm := Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hWH
  have h0 : BlockAt Pprog 0 (cc.des Qt 0 ++ (stStoreCode FB ++ (body ++ (pairLoadCode dst ++
      (serPreCode ++ (cc.ser Rt (lD + 5 + lB + 7 + 2) ++ [.halt regOut regLen])))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, handlePCN, List.append_assoc]; exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := lD) (by simp [hlD, cc.des_length])
  have h2 := blockAt_cons_right h1 (o' := lD + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := lD + 5 + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := lD + 5 + lB + 7) (by simp [pairLoadCode])
  have hpl : pc.pre.length = lD + 5 := by simp [hpcDef, handlePCN, hlD, cc.des_length, stStoreCode]
  have hsl : pc.suf.length = 7 + (2 + lS) := by
    simp [hpcDef, handlePCN, hlS, cc.ser_length, pairLoadCode, serPreCode]; omega
  obtain ⟨tSH', gH, hH_sp, hH_tch⟩ :=
    serNatHaltOutT_spec (B := B) hB hExtra_pre h4.left (by simpa [Nat.add_assoc] using hser)
  exact desSerOKG_touched_where P (B := B) hlB hDS htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm ∧
      Repr w enc HB (c₁.data.regs regHp) c₁.data.mem Qt q (c₁.data.mem (FB + 1)))
    (FB := FB)
    (fun c₀ hload => by
      have hload0 := ramLoad_eq w HB snap bs hin (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hFm)
      rw [hload0, Option.some.injEq] at hload; subst hload
      have hDpre : DesPre w HB cc.tD bs (loadCfg w snap bs) :=
        ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, hHp_snap,
          Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by show snap.data.regs regHp + cc.tD ≤ Hm + cc.tS; omega) hWH⟩
      exact desStore_prefix_spec_touched (Hm := Hm) (B := B) hpl rfl hDes h1.left
        (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hFm) (by omega) hq hDpre hΔ (by omega))
    (by
      rw [hpl]
      refine glue_suf_spec_touched hsl (pairLoadCode dst) rfl (pairLoadCode_isSimpleAll dst)
        h3.left
        (PreL := fun c => Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧
          c.data.regs regFp + dst < B ∧
          Repr w enc HB (c.data.regs regHp) c.data.mem Qt q (c.data.mem (FB + 1)) ∧
          HB ≤ c.data.regs regHp ∧
          ∃ v : (Ty.prod Rt σ).denote, Pser v.1 ∧
            Repr w enc 0 (c.data.regs regHp) c.data.mem (.prod Rt σ) v
              (c.data.mem (c.data.regs regFp + dst)) ∧
            c.data.regs regHp ≤ Hm ∧ Fits w (Hm + cc.tS))
        (fun c ⟨hd1, hd2, hdB, hqR, hHB', v, hvP, hr, hhp, hF⟩ => ?_) hH_sp hH_tch
      have hpb := repr_prod_bounds hr
      obtain ⟨e1, _, e3, _, e5⟩ := pairLoadCode_exec dst c
      exact ⟨pairLoadCode_safe w dst c hd1 (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hF) (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hF),
        pairLoadCode_instrsTouchedBelow dst B c (by omega) (by omega),
        ⟨v.1, hvP, by rw [e1, e3, e5]; exact hpb.2.2.2.1, Nat.zero_le _,
          by rw [e3]; exact hhp, hF, hExtra_load c hqR hHB'⟩⟩)
    (fun hb c₁ v c₂ hfp _ ⟨hHB1, hHm1, hq1⟩ _ _ ⟨d1, d2, d3, d4, d5⟩ hv => by
      have hpcDst : pc.dst = dst := by rw [hpcDef]; rfl
      have hpcRoom : pc.room = room := by rw [hpcDef]; rfl
      have hag : AgreeOn HB (c₁.data.regs regHp) c₁.data.mem c₂.data.mem :=
        fun a ha1 ha2 => d5 a ha2 (Or.inr (by rw [hfp, hpcDst, hpcRoom]; omega))
      have hFB1_eq : c₂.data.mem (FB + 1) = c₁.data.mem (FB + 1) :=
        d5 (FB + 1) (by omega) (Or.inl (by rw [hfp, hpcDst]; omega))
      have hq2 : Repr w enc HB (c₂.data.regs regHp) c₂.data.mem Qt q (c₂.data.mem (FB + 1)) := by
        rw [hFB1_eq]; exact Repr_transfer w enc hag d2 Qt q _ hq1
      exact ⟨Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hFm, by rw [d1, hfp]; omega, by rw [d1, hfp]; exact hdstB,
        hq2, by omega, v, hPG v hv,
        by rw [d1, ← hpcDst]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩)
    fuel

/-- **Challenger-level `< B` touched bound for `(compileRedB B_mul w E EC R (nativeRC ...)).handleP`**
under `SerNatOKPOutT` (covering `fig8SmRSerCode`). -/
theorem nativeRC_handle_touched_lt_out {S₀ : Sig} {O : Ops S₀} {ι ιW κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {W_chal : OracleSpec ιW}
    {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (e : WireIso (wireSpec I) W_chal) (ansW : W_chal.Domain → ℕ)
    {B_mul B w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀)
    (FB HB dst xI xS xF Δ qFuel : ℕ)
    (hB : Hmax HB Δ qFuel + cc.tS ≤ B)
    (hWH : Fits w (Hmax HB Δ qFuel + cc.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R.handle))
    (hΔ : cc.tD + (B_mul * R.handle.cost + xS) ≤ Δ)
    {n : ℕ} (hn : n < qFuel) {q : Cd.Q.denote} {snap : RAMSnapshot numRegs} {s : R.σ.denote}
    (hinvT : InvSessT w enc HB Δ qFuel B R.σ (n + 1) snap s)
    {bs : List Bool} {β : Type} {mapOut : (Ty.prod Cd.R R.σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (nativeRC E EC R cc FB HB dst xI xS xF).step
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle)
      (compLen E EC R.handle) (B_mul * R.handle.cost + xS)
      snap bs R.handle (.cons s (.cons q .nil)) mapOut Rel)
    (hin : InOK w HB bs)
    {InD : List Bool → Cd.Q.denote → Prop} (hq : InD bs q)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle) 0
      (cc.desLen Cd.Q) HB cc.tD Cd.Q InD)
    {Pser : Cd.R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    {Out : List Bool → Cd.R.denote → Prop}
    (hExtra_pre : ∀ c, Extra c → Extra (execs serPreCode c))
    (hExtra_load : ∀ c, Repr w enc HB (c.data.regs regHp) c.data.mem Cd.Q q (c.data.mem (FB + 1)) →
      HB ≤ c.data.regs regHp → Extra (execs (pairLoadCode dst) c))
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R.handle (.cons s (.cons q .nil))), Pser v.1)
    (hser : SerNatOKPOutT (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle)
      (cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2) (cc.serLen Cd.R) 0
      (Hmax HB Δ qFuel) cc.tS Cd.R Pser Extra Out)
    {XS : Env [R.σ, Cd.Q] → ℕ} (hXS : XS (.cons s (.cons q .nil)) ≤ xS)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R.handle) (compLen E EC R.handle) (compReq E EC R.handle) XS R.handle)
    (hfits : compFitsW w enc Ans R.handle (.cons s (.cons q .nil)))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M
          (compileRedB B_mul w E EC R (nativeRC E EC R cc FB HB dst xI xS xF)).handleP
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro outBits c_end hmem
  change some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
    (ramRunPhase (spec := W_chal) w M
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle)
      fuel snap bs) at hmem
  apply touched_wireIso_sess e ansW ?_ hmem
  intro out' c' hmem'
  obtain ⟨hlB, time, htime, hok⟩ :=
    compilePhase_compOKGHT_of_genOKCHT_sess (nativeRC E EC R cc FB HB dst xI xS xF).step hgen le_rfl
  obtain ⟨⟨hHp1, hHp2, _⟩, hsnap_tch⟩ := hinvT
  have hk1 : (qFuel - (n + 1) + 1) * Δ + Δ ≤ (qFuel + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hHm : HB + (qFuel + 2) * Δ = Hmax HB Δ qFuel := rfl
  have htB : time (.cons s (.cons q .nil)) ≤ B_mul * R.handle.cost + xS :=
    (htime (.cons s (.cons q .nil))).trans (Nat.add_le_add_left hXS _)
  exact handlePCN_touched_where_out (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) cc FB HB dst
    (compReq E EC R.handle) (Hmax HB Δ qFuel) xS (compLen E EC R.handle)
    (B_mul * R.handle.cost + xS) hB _ hlB R.handle hDS hsnap_tch hWH hL hHp1 (by omega) hin hq
    hDes hExtra_pre hExtra_load hPG hser htB hfits hok fuel hdstB hmem'

/-! ### 2b.5 Closed `DesOKT` & `SerNatOKPT` / `SerNatOKPOutT` for `fig8SmCodecCode` and `dynFig8SmCodecCode` -/

/-- Closed `DesOKT` for `Fig8PhaseCodecs.phaseDesCode` on any `adm` type `t` (no `layNoNatTag`
restriction!). -/
theorem phaseDesCode_desOKT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) t v ∧
      4 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length ≤ T)
    (hT3 : 3 ≤ T)
    (hc : BlockAt p o (phaseDesCode w hw t (adm_noTbl t ha) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o (phaseDesLen w hw t (adm_noTbl t ha)) hb T t In := by
  obtain ⟨hpro, hrest⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  change BlockAt p (o + 3) _ at hrest
  obtain ⟨h0, hdes⟩ := blockAt_app hrest (rfl : ([RAMInstr.const regQ 0]).length = 1)
  change BlockAt p (o + 4) _ at hdes
  have hFNT : DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p (o + 4)
      (sLayPtDesLen w hw t (adm_noTbl t ha)) hb regC regQ regT regX (· = regSt) t
      (ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w) In :=
    ndes_desFOKNT' (sLayPt ℓ Pt t (adm_noTbl t ha)) (sLayPt_layW w t (adm_noTbl t ha)) hw M p
      (o + 4) hb regC regQ regT regX (· = regSt) In nwRegs_regC_regQ regX_ne_regHp keep_regSt
      (fun bs v hv =>
        let ⟨hbs, hvf, _⟩ := hIn bs v hv
        ⟨hbs, sLayPt_layOK hPt t (adm_noTbl t ha) ha v, hvf⟩) hdes
  have hF := desFOKT_of_constZero_desFOKNT (spec := spec) hw h0 hFNT (by decide)
  have hOut := desOKT_of_desFOKT (spec := spec) (T := T) hpro hF rfl hT3
    (fun bs v hv => by have := (hIn bs v hv).2.2; omega)
  simpa only [phaseDesLen, show 3 + (1 + sLayPtDesLen w hw t (adm_noTbl t ha)) =
    4 + sLayPtDesLen w hw t (adm_noTbl t ha) by omega] using hOut

theorem phaseDesCode_bool_desOKT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (hT : w + 72 ≤ T)
    (hc : BlockAt p o (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .bool trivial o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .bool trivial) hb T .bool
      (fun bs v => bs = BitCodec.encode v) :=
  phaseDesCode_desOKT (spec := spec) hw hPt .bool rfl M p o hb T _
    (fun bs v hbs => by
      subst hbs
      have h1 : (BitCodec.encode v).length = 1 := encode_bool_length v
      refine ⟨(sLayPt_layEnc .bool trivial v).symm, trivial, ?_⟩
      rw [h1]
      change 4 + ((25 + 1) * (1 + 1) + w + 16) ≤ T
      omega)
    (by omega) hc

/-- Closed `DesOKT` for `phaseDesCode w hw (dynInTy .unit)` (`w + 2 ^ 25 ≤ T`). -/
theorem phaseDesCode_dynInUnit_desOKT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w) (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (hT : w + 2 ^ 25 ≤ T)
    (hc : BlockAt p o (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit)
      ⟨⟨trivial, trivial⟩, trivial⟩ o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) hb T
      (dynInTy (ℓ := ℓ) (Pt := Pt) .unit)
      (fun bs v => bs = BitCodec.encode v) :=
  phaseDesCode_desOKT (spec := spec) hw hPt (dynInTy .unit) rfl M p o hb T _
    (fun bs ⟨(idA, idB), u⟩ hbs => by
      cases u; subst hbs
      have hlen : (BitCodec.encode ((idA, idB), ())).length = 512 := by
        rw [encode_pair_length, encode_idKeyPair_length, encode_unit_length]
        rfl
      have hidFit (k : IdentityKey) : Fits w (aEnc ℓ Pt .idKey k).length := by
        have hp := encode_idKeyPair_length (k, k)
        rw [encode_pair_length] at hp
        unfold dynIdsBitLen at hp
        have hk256 : (aEnc ℓ Pt .idKey k).length = 256 := by
          change (BitCodec.encode k).length = 256
          omega
        rw [hk256]
        exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
      refine ⟨(sLayPt_layEnc (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ ((idA, idB), ())).symm,
        ⟨⟨hidFit idA, hidFit idB⟩, trivial⟩, ?_⟩
      rw [hlen]
      have hk : layK (sLayPt ℓ Pt (dynInTy .unit) (adm_noTbl _ rfl)) ≤ 400 := by
        simp [dynInTy, sLayPt, Computational.Proofs.WordRAM.Native.SessLayPt.aFramePt,
          Option.getD, layK, Frame.size]
      dsimp only [ndesTD]
      nlinarith)
    (by omega) hc

theorem spk_assocSumVal_eq {α β γ : Type} (x : (α ⊕ β) ⊕ γ) :
    Computational.Proofs.WordRAM.Session.SpkSessCodec.assocSumVal x = assocSumVal x := by
  rcases x with (a | b) | c <;> rfl

theorem assoc5Val_eq_s34 {α0 α1 α2 α3 α4 : Type}
    (x : ((((α0 ⊕ α1) ⊕ α2) ⊕ α3) ⊕ α4)) :
    assocSumVal (assocSumVal (assocSumVal x)) = assoc5Val x := by
  rcases x with (((q0 | q1) | q2) | q3) | q4 <;> rfl

/-- Tight `DesOKT` for `phaseDesAssoc5Code` on list-free `sumL5`. -/
theorem phaseDesAssoc5Code_desOKT65 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (Q0 Q1 Q2 Q3 Q4 : Ty (atomicSig ℓ Pt))
    (ha : adm ℓ Pt (sumL5 Q0 Q1 Q2 Q3 Q4) = true)
    (hnl : tyNoList (sumL5 Q0 Q1 Q2 Q3 Q4) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (In : List Bool → (sumR5 Q0 Q1 Q2 Q3 Q4).denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ vL : (sumL5 Q0 Q1 Q2 Q3 Q4).denote,
      assoc5Val vL = vR ∧
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sumL5 Q0 Q1 Q2 Q3 Q4) (adm_noTbl _ ha)) vL ∧
      ValFitsW w (aEnc ℓ Pt) (sumL5 Q0 Q1 Q2 Q3 Q4) vL ∧
      4 + ndesTD65 (sLayPt ℓ Pt (sumL5 Q0 Q1 Q2 Q3 Q4) (adm_noTbl _ ha)) w bs.length + 78 ≤ T)
    (hT3 : 3 ≤ T)
    (hc : BlockAt p o (phaseDesAssoc5Code w hw Q0 Q1 Q2 Q3 Q4 (adm_noTbl _ ha) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      (phaseDesAssoc5Len w hw Q0 Q1 Q2 Q3 Q4 (adm_noTbl _ ha)) hb T
      (sumR5 Q0 Q1 Q2 Q3 Q4) In := by
  let lD := sLayPtDesLen w hw (sumL5 Q0 Q1 Q2 Q3 Q4) (adm_noTbl _ ha)
  obtain ⟨hpro, hrest1⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  change BlockAt p (o + 3) _ at hrest1
  obtain ⟨h0, hrest2⟩ := blockAt_app hrest1 (rfl : ([RAMInstr.const regQ 0]).length = 1)
  change BlockAt p (o + 4) _ at hrest2
  obtain ⟨hdes, haAll⟩ := blockAt_app hrest2
    (sLayPtDesCode_length w hw (sumL5 Q0 Q1 Q2 Q3 Q4) (adm_noTbl _ ha) (o + 4))
  obtain ⟨ha1, ha23⟩ := blockAt_app haAll (assocSumCode_length _)
  obtain ⟨ha2, ha3⟩ := blockAt_app ha23 (assocSumCode_length _)
  have hF0 := desFOKT_of_constZero_desFOKNT (spec := spec) hw h0
    (sLayPt_desFOKNT_st65 (spec := spec) hw hPt (sumL5 Q0 Q1 Q2 Q3 Q4) ha hnl M p (o + 4) hb
      hdes)
    (by decide)
  let In0 : List Bool → (sumL5 Q0 Q1 Q2 Q3 Q4).denote → Prop :=
    fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sumL5 Q0 Q1 Q2 Q3 Q4) (adm_noTbl _ ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) (sumL5 Q0 Q1 Q2 Q3 Q4) v
  let In1 : List Bool → _ → Prop := fun bs v1 => ∃ v0, In0 bs v0 ∧ assocSumVal v0 = v1
  let In2 : List Bool → _ → Prop := fun bs v2 => ∃ v1, In1 bs v1 ∧ assocSumVal v1 = v2
  have hF1 := desFOKT_assocSum (spec := spec) hw (In' := In1) (by omega) rfl hF0 ha1
    (fun _ _ ⟨v0, h0, he⟩ => ⟨v0, h0, (spk_assocSumVal_eq v0).trans he⟩)
  have hF2 := desFOKT_assocSum (spec := spec) hw (In' := In2) (by omega) rfl hF1 ha2
    (fun _ _ ⟨v1, h1, he⟩ => ⟨v1, h1, (spk_assocSumVal_eq v1).trans he⟩)
  have hF3 := desFOKT_assocSum (spec := spec) hw (len' := 1 + lD + 78) (In' := In)
    (by omega) (by omega) hF2 ha3
    (fun bs vR hvR => by
      obtain ⟨vL, hEq, hbs, hvf, -⟩ := hIn bs vR hvR
      refine ⟨assocSumVal (assocSumVal vL),
        ⟨assocSumVal vL, ⟨vL, ⟨hbs, hvf⟩, rfl⟩, rfl⟩, ?_⟩
      rw [spk_assocSumVal_eq, assoc5Val_eq_s34, hEq])
  have hOut := desOKT_of_desFOKT (spec := spec) (T := T) hpro hF3 rfl hT3
    (fun bs vR hvR => by
      obtain ⟨_, -, -, -, hT⟩ := hIn bs vR hvR
      omega)
  simpa only [phaseDesAssoc5Len, show 3 + (1 + lD + 78) = 4 + lD + 78 by omega] using hOut

/-- **Tight `67`-slope `DesOKT` for `(fig8SmCodec ℓ Pt).Q` on `fig8SmCodecCode`.** -/
theorem fig8SmCodecCode_step_desOKT65 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb tD tS : Nat) (Q_in : (Fig8G Pt ℓ).Domain → Prop)
    (hQ : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
      Fits w (BitCodec.encode t).length ∧
      67 * (BitCodec.encode t).length + w + 2098 ≤ tD)
    (htD3 : 3 ≤ tD)
    (hc : BlockAt p o ((fig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).des
      (fig8SmCodec ℓ Pt).Q o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).desLen (fig8SmCodec ℓ Pt).Q) hb tD
      (fig8SmCodec ℓ Pt).Q
      (fun bs vR => ∃ t : (Fig8G Pt ℓ).Domain,
        Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodec ℓ Pt).qenc t) :=
  phaseDesAssoc5Code_desOKT65 (spec := spec) hw hPt _ _ _ _ _ fig8SmQL_adm rfl M p o hb tD _
    (fun bs _ ⟨t, hqt, hbs, hvR⟩ => by
      obtain ⟨hnf, hfit, htBound⟩ := hQ t hqt
      have hlay := (fig8SmQL_layEnc (ℓ := ℓ) (Pt := Pt) t).symm
      have hC := fig8SmQL_layConst65_le (ℓ := ℓ) (Pt := Pt)
      refine ⟨fig8SmQLOfQ t, hvR ▸ assoc5Val_fig8SmQLOfQ t, hbs.trans hlay, ?_, ?_⟩
      · exact valFitsW_of_natLeavesFit_and_len (fig8SmQL ℓ Pt) (adm_noTbl _ fig8SmQL_adm)
          (fig8SmQLOfQ t) (natLeavesFit_fig8SmQLOfQ t hnf) (by rwa [← hlay])
      · dsimp only [ndesTD65]
        dsimp only [fig8SmQL] at hC
        rw [hbs]
        omega)
    htD3 hc

theorem fig8SmSer_unit_serNatOKPT {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros}
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : Unit → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : 20 ≤ tS)
    (hc : BlockAt p o (fig8SmSer (ℓ := ℓ) (Pt := Pt) w .unit o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      (fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w .unit) HB Hmax tS .unit P Extra
      (fun bs v => bs = BitCodec.encode v) := by
  refine serNatOKPT_of_flatSer (spec := spec) (Extra := Extra) hw .unit rfl (fun v _ => ?_) hc
  cases v
  have hc0 : flatTimeConst (Ty.unit (S := atomicSig ℓ Pt)) [] = 0 := rfl
  have hl0 : (((Ty.unit (S := atomicSig ℓ Pt)).bitCodec trivial).encode ()).length = 0 := rfl
  rw [hc0, hl0]
  omega

/-- Closed `SerNatOKPT` for `fig8SmSer w .bool` (`142 ≤ tS`). -/
theorem fig8SmSer_bool_serNatOKPT {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros}
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : Bool → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : 142 ≤ tS)
    (hc : BlockAt p o (fig8SmSer (ℓ := ℓ) (Pt := Pt) w .bool o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      (fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w .bool) HB Hmax tS .bool P Extra
      (fun bs v => bs = BitCodec.encode v) := by
  refine serNatOKPT_of_flatSer (spec := spec) (Extra := Extra) hw .bool rfl (fun v _ => ?_) hc
  have hc0 : flatTimeConst (Ty.bool (S := atomicSig ℓ Pt)) [] = 13 := rfl
  have hl1 : (((Ty.bool (S := atomicSig ℓ Pt)).bitCodec trivial).encode v).length = 1 := by
    cases v <;> rfl
  rw [hc0, hl1]
  omega

/-! ### 2b.6 Concrete 0-Open-Hypothesis Slice `s3` (`Fig8`) 3-Phase `< B` & `RAMPhaseHaltsStepAt` Closers -/

/-- Universal `ShortAnsAt → sessWireAnsA` bridge across any `WireBij W I` and `WireIso`. -/
theorem shortAnsAt_le_sessWireAnsA {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    ∀ {ιC : Type} {W_chal : OracleSpec ιC}
      [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
      (e : WireIso (wireSpec J_re) W_chal) (ansW : W_chal.Domain → ℕ)
      (g : J_re.Tag) (cap : ℕ),
      (∀ x, ansW (e.toQ ⟨g, x⟩) ≤ cap) →
      ∀ x y, ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ) ⟨g, x⟩ y →
        sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hI cap g x y := by
  intro f J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  intro ιC W_chal _ _ e ansW g cap hCap x y hS
  have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hSplitW hI g x y
  unfold ShortAnsAt at hS
  change (BR.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤
    (BR.domCodec.encode ⟨g, x⟩).length + ansW (e.toQ ⟨g, x⟩) at hS
  rw [show BR.pairCodec.encode ⟨⟨g, x⟩, y⟩ =
      (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).pairCodec.encode ⟨⟨g, x⟩, y⟩ from rfl,
    show BR.domCodec.encode ⟨g, x⟩ =
      (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).domCodec.encode ⟨g, x⟩ from rfl,
    hsp, List.length_append] at hS
  exact (Nat.le_of_add_le_add_left hS).trans (hCap x)

theorem inOK_of_len_le_34 {w HB n : ℕ} (hw : 0 < w) {bs : List Bool}
    (hlen : bs.length ≤ n) (hFitN : Fits w n) (hHB : n + 1 ≤ HB) :
    InOK w HB bs := by
  have hp : (packBits w bs).length ≤ n :=
    (packBits_length hw bs).le.trans ((wordsFor_le_self w bs.length).trans hlen)
  exact ⟨Computational.Proofs.WordRAM.Compile.Phase.fits_mono hlen hFitN, by omega⟩

theorem desSerOK_nativeRC_init_34 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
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
    Computational.Proofs.WordRAM.Compile.CompileRed.DesSerOK I w M enc
      (nativeRC E EC R cc FB HB dst xI xS xF).init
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

theorem desSerOKG_nativeRC_handle_34 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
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

theorem desSerOKG_nativeRC_finish_34 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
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

/-- Supported reduction input types (`rIn = .unit` on `fig8SmCodecCode` or `rIn = dynInTy .unit`
on `dynFig8SmCodecCode`). -/
structure Fig8InitDesSpec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw0 : 0 < w) (cc : CodecCode (atomicSig ℓ Pt))
    (rIn : Ty (atomicSig ℓ Pt)) [BitCodec rIn.denote] : Prop where
  desOKT :
    ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
      [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
      (o hb : ℕ),
      BlockAt p o (cc.des rIn o) →
      DesOKT (spec := spec) w M (aEnc ℓ Pt) p o (cc.desLen rIn) hb cc.tD rIn
        (fun bs v => bs = BitCodec.encode v)
  enc_len_le : ∀ x : rIn.denote, (BitCodec.encode x).length ≤ 512

theorem fig8InitDesSpec_dynInUnit {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (htD : w + 2 ^ 25 ≤ tD) :
    Fig8InitDesSpec ℓ Pt w hw0 (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS)
      (dynInTy .unit) where
  desOKT M p o hb hc := phaseDesCode_dynInUnit_desOKT hw0 hw64 hPt M p o hb tD htD hc
  enc_len_le := by
    rintro ⟨⟨idA, idB⟩, ⟨⟩⟩
    rw [encode_pair_length, encode_idKeyPair_length, encode_unit_length]
    decide

theorem transducer_progs_eq_of_eq {T₁ T₂ : OracleRAMTransducer} (h : T₁ = T₂) :
    HEq T₁.initP T₂.initP ∧ HEq T₁.handleP T₂.handleP ∧ HEq T₁.finishP T₂.finishP := by
  subst h
  exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

private theorem mkTransducer_progs_eq_s34 {i₁ h₁ f₁ i₂ h₂ f₂ : RAMProgram numRegs}
    {ti₁ ts₁ tf₁ ti₂ ts₂ tf₂ : ℕ}
    (h : ({ r := numRegs, initP := i₁, handleP := h₁, finishP := f₁,
            tInit := ti₁, tStep := ts₁, tFin := tf₁ } : OracleRAMTransducer) =
          { r := numRegs, initP := i₂, handleP := h₂, finishP := f₂,
            tInit := ti₂, tStep := ts₂, tFin := tf₂ }) :
    i₁ = i₂ ∧ h₁ = h₂ ∧ f₁ = f₂ := by
  injection h with _ hi hh hf
  exact ⟨hi, hh, hf⟩

private theorem exprOps_mono_34 {S : Sig} {O : Ops S} {P Q : O.Op → Prop}
    (hPQ : ∀ o, P o → Q o) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (h : ExprOps P e) : ExprOps Q e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih => exact ⟨hPQ o h.1, ih h.2⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      exact ⟨iha h.1, ihb h.2.1, ihc h.2.2⟩

theorem compOps_mono_34 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P Q : O.Op → Prop} (hPQ : ∀ o, P o → Q o)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (h : CompOps P cm) : CompOps Q cm := by
  induction cm with
  | ret e | sample _ e | query _ e => exact exprOps_mono_34 hPQ e h
  | bind _ _ ihc ihk => exact ⟨ihc h.1, ihk h.2⟩
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      exact ⟨exprOps_mono_34 hPQ b h.1, ihc h.2.1, ihd h.2.2⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      exact ⟨exprOps_mono_34 hPQ e h.1, ih h.2⟩
  | consumeFirstM _ l _ mk ih =>
      exact ⟨exprOps_mono_34 hPQ l h.1, ih h.2.1, exprOps_mono_34 hPQ mk h.2.2⟩
  | foldM _ l z _ ih =>
      exact ⟨exprOps_mono_34 hPQ l h.1, exprOps_mono_34 hPQ z h.2.1, ih h.2.2⟩

/-- **Generic core 3-phase `< B` & `RAMPhaseHaltsStepAt` closer for Slice `s3` (`Fig8G`)**
parameterized by a closed `ExtOKCHaltOn` witness (instantiated unconditionally across all 4
challenger flavours `Cka`, `Prng`, `Fs`, `F8` and both `fig8SmCodecCode` and
`dynFig8SmCodecCode` immediately below). -/
theorem fig8Slice_phases_haltStep_of_ext {ℓ w n qep q tD tS FB HB dst xI xS xF Δ B bankSize : ℕ}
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
      cc.des (fig8SmCodec ℓ Pt).Q = fig8SmQDesCode (ℓ := ℓ) (Pt := Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) ∧
      cc.desLen (fig8SmCodec ℓ Pt).Q = fig8SmQDesLen (ℓ := ℓ) (Pt := Pt) w
        (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) ∧
      cc.ser = fig8SmSer (ℓ := ℓ) (Pt := Pt) w ∧
      cc.serLen = fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w)
    (hrIn : Fig8InitDesSpec ℓ Pt w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) cc rIn)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (x : rIn.denote)
    (Q_in : (Fig8G Pt ℓ).Domain → Prop)
    (hQin : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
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
        (XS : Env [R_re.σ, (fig8SmCodec ℓ Pt).Q] → ℕ)
        (_hXS : CompXB Ans E EC_re R_re.handle XS)
        (_hXS_le : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ xS)
        (XF : Env [R_re.σ, .bool] → ℕ) (_hXF : CompXB Ans E EC_re R_re.finish XF)
        (_hXF_le : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ xF),
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
        Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n qep v.1) →
      compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) →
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
          {bs : List Bool} (_hq : ∃ t : (Fig8G Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t),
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
          (_hq : ∃ t : (Fig8G Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t),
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
    mkTransducer_progs_eq_s34 hTeq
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
    have hDesS0 := fig8SmCodecCode_step_desOKT65 (spec := wireSpec J_re) hw0 hPt
      RAMMacros.none
      (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).step R_re.handle)
      0 HB cc.tD cc.tS Q_in
      (fun t' ht' => by
        obtain ⟨hnf', hl'⟩ := hQin t' ht'
        refine ⟨hnf', Computational.Proofs.WordRAM.Compile.Phase.fits_mono hl' hQMaxFit, ?_⟩
        rw [htDEq]; dsimp only [fig8StepTD] at htD
        have hm := Nat.mul_le_mul_left 67 hl'
        omega)
      (by rw [htDEq]; omega) hblkDS
    have hDesS : DesOKT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).step R_re.handle)
        0 (cc.desLen (fig8SmCodec ℓ Pt).Q) HB cc.tD (fig8SmCodec ℓ Pt).Q
        (fun bs' vR => ∃ t' : (Fig8G Pt ℓ).Domain,
          Q_in t' ∧ bs' = BitCodec.encode t' ∧ vR = (fig8SmCodec ℓ Pt).qenc t') := by
      rw [hdesLenQ]; exact hDesS0
    have hlS := hGenS.1 [0, 1] dst (cc.desLen (fig8SmCodec ℓ Pt).Q + 5)
    have hblkSS := blockAt_stepN_ser w E EC_re R_re cc FB HB dst xI xS xF hlS
    have hserR : cc.ser (fig8SmCodec ℓ Pt).R = fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w := by
      rw [hserEq]; rfl
    have hserLenR : cc.serLen (fig8SmCodec ℓ Pt).R = fig8SmRSerLen (ℓ := ℓ) (Pt := Pt) w := by
      rw [hserLenEq]; rfl
    rw [hserR] at hblkSS
    have hSerS0 : SerNatOKPOutT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).step R_re.handle)
        (cc.desLen (fig8SmCodec ℓ Pt).Q + 5 + compLen E EC_re R_re.handle + 7 + 2)
        (cc.serLen (fig8SmCodec ℓ Pt).R) 0 (Hmax HB Δ q) cc.tS (fig8SmCodec ℓ Pt).R
        (fun r => Fig8RMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n qep r)
        (fun _ => True)
        (fun bs' r => bs' = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r) := by
      rw [hserLenR]
      exact fig8SmRSerCode_serNatOKPT_outBound hw0 (fun _ h => h.2) (htSEq ▸ htS) hblkSS
    have hSerSHB : SerNatOKPOutT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).step R_re.handle)
        (cc.desLen (fig8SmCodec ℓ Pt).Q + 5 + compLen E EC_re R_re.handle + 7 + 2)
        (cc.serLen (fig8SmCodec ℓ Pt).R) HB (Hmax HB Δ q) cc.tS (fig8SmCodec ℓ Pt).R
        (fun r => Fig8RMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n qep r)
        (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem (fig8SmCodec ℓ Pt).Q
          ((fig8SmCodec ℓ Pt).qenc t) (c.data.mem (FB + 1)))
        (fun bs' r => bs' = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r) := by
      rw [hserLenR]
      exact fig8SmRSerCode_serNatOKPT_outBound hw0 (fun _ h => h.2) (htSEq ▸ htS) hblkSS
    have hDSS := desSerOKG_nativeRC_handle_34 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re cc
      FB HB dst xI xS xF Δ q (35 * R_re.handle.cost + xS) hlS
      (fun bs' vR => ∃ t' : (Fig8G Pt ℓ).Domain,
        Q_in t' ∧ bs' = BitCodec.encode t' ∧ vR = (fig8SmCodec ℓ Pt).qenc t')
      ((fig8SmCodec ℓ Pt).rdec t) ((gameOf (Fig8G Pt ℓ)).decR t)
      (fun r => Fig8RMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n qep r)
      (fun bs' r => bs' = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r)
      hWH' hLS (htDEq ▸ hΔS) hDesS.1 k hk snap s hinv (BitCodec.encode t)
      ((fig8SmCodec ℓ Pt).qenc t) hInS ⟨t, ht, rfl, rfl⟩
      (fun v hv => hOutM k t s hk ht hR v hv) hSerSHB.toSerNatOKP
      (fun bs' v hv hbs' => by
        rw [hbs']
        exact fig8SmR_decR_eq_rdec hLaw w t v.1 (hOutM k t s hk ht hR v hv).1)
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

theorem dynFig8SmCodecCode_ccEq {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) :
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    cc.tD = tD ∧ cc.tS = tS ∧
      cc.des .bool = phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ∧
      cc.desLen .bool = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ∧
      cc.des (fig8SmCodec ℓ Pt).Q = fig8SmQDesCode (ℓ := ℓ) (Pt := Pt) w hw0 ∧
      cc.desLen (fig8SmCodec ℓ Pt).Q = fig8SmQDesLen (ℓ := ℓ) (Pt := Pt) w hw0 ∧
      cc.ser = fig8SmSer (ℓ := ℓ) (Pt := Pt) w ∧
      cc.serLen = fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end SliceS3Fig8PhaseCodecs

end Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8
