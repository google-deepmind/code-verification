/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ -- proof-setup: allow-public-import advQuerySitesAux appears in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers -- proof-setup: allow-public-import dynFsCompiledReds, dynFsPubCC, dynFsSlotCC appear in public signatures
import Computational.Proofs.ReductionDsl.FSAEAD.PubCosted
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Proofs.WordRAM.Session.FsSimSlotBase
import Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst

/-!
# Shared Compiler, Code-Size, Canon, & Fuel-Monotonicity Infrastructure for Slice `s2` 1-Stage Adapters (`BankedSessionSpecsS2Adv1Base`)

**Not trusted.** Provides the reusable proof infrastructure for the 5 1-stage `D.fs` transducers of
`BankedSessionSpecs.SessionRedsPhaseSpecs` (`pubRed`, `slotSaltRed`, `lSaltRed`, `slotWireRed`,
`lWireRed`):

1. **Code-Size, Register-Count, Query-Sites, & `descBits ≤ 2 ^ 38` (`§1`)**:
   * `ExtL 4225`, `ExtR 7`, and `ExtWOp (2 ^ 192) (fsOpW_K ℓ Pt)` for `fsEMF0` and `fsEMF`.
   * `fsPadSmallTag` congruence onto `clampQueryCode` + `QueryW (2 ^ 192)`, `QueryL 4225`, and
     `QueryR 7` for `fsaeadPubQC`, `slotOtccaQC`, `saltPrfQC`, and `wireOtccaQC`, plus
     `CodecSmall _ (2 ^ 192)` and `desLen + serLen + 15 ≤ 4500` on `dynFsPubCC` and `dynFsSlotCC`.
   * Tight `compNodes`, `CompLitsLt (2 ^ 192)`, and `CompOps` bounds across both active and fallback
     parameter branches of all 5 dynamic 1-stage `Fs` transducers, closing `R.r = 16`,
     `(advQuerySitesAux 0 P).length < 2 ^ 64`, and `R.descBits ≤ 2 ^ 38`.
2. **Fuel- & `qBufOK`-Polymorphic `GenCanonC` & `QueryCodeClampOKOn` (`§2`)**:
   * `fsCovPrimCode_canonClamp_adv`, `fsaeadPubQC_clampOKOn`, `fsaeadPubQC_canonOn`,
     `slotOtccaQC_canonOn`, `saltPrfQC_canonOn`, and site-relativized `wireOtccaQC_canonAt`.
   * `genCanon_iter_sum` + `asmCompileComp_canonSum_on` (`CompXBSum → GenCanonC`),
     `genCanon_queryOn` + `genCanon_bind_queryOn` + `asmCompileComp_canonOn_at`
     (`CompSafeAt → GenCanonC`), and `stageQBufOK_of_fsPad`.
3. **`sessAllPrimCap` Dominance & Fuel-Anti-Monotone `StagePhaseQBound` (`§3`)**:
   * `sessAllPrimCap_le_fsPrimAnsCap` and `stagePhaseQBound_mono_fuel`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E.RAM (FsG FsPubG SaltPrfG SlotG WireG fsQ)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec
  RAMCond RAMCfg RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep ansBudgetSum evalRAMPhase
  natToBits packBits ramInstrPreCost ramLoad ramProgramBits ramRunPhase ramRunWithin ramStep
  ramStepWithin restrictAnsAt ShortAnsAt unpackWords wordsFor writeWords)
open _root_.ReductionDsl (AtomicPureOp AtomicSort AtomicSymOp B BV128 BV256 Comp CostedReduction
  Env Expr FSAEADTag GameCodec Iface OTCCATag Ops PK PlainT PtT Sig Ty U32 U64 U8 Var
  atomicFsOps atomicPureOps atomicSig bits derivedMsgKeysT emptyOps fig8HdrT fig8PubAdT
  fsRecvStT fsRrT fsSendStT fsaeadPubCodec fsaeadPubTargetIface iterM lctT liftRen lpubT
  saltPrfTargetIface signalParsedT slotAdT slotOtccaCodec slotOtccaTargetIface wireOtccaTargetIface
  wireSaltCtT wireSignalHdrT)
open SessionPrim (SessOp curveOpList grpOpList instBitCodecSessCod sessPrimSpec spqrOpList symOpList)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsBoundedWitness fsLSaltRedAtomic
  fsLWireRedAtomic fsPubRedAtomic fsSlotSaltRedAtomic fsSlotWireRedAtomic lSaltMacroBundle
  lWireMacroBundle pubMacroBundle slotSwMacroBundle swBaseTy swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle castHandle compWkTop1
  compilePureComp compilePureExpr compilePureRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr chainGenExpr clampedProtoSignalCodec eqFig8PubAdExpr eqLpubExpr eqPlainExpr
  eqSaltExpr eqSlotAdExpr eqWireSaltCtExpr eqWireSignalHdrExpr exprWkTop1 fitPlainExpr
  idKeyLitExpr lHeaderExpr lIdsExpr lPubOfExpr opPtEncPk opPure opSym optBytesEqExpr optPtEqExpr
  pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleMsgKeyComp sampleU64Comp
  signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl SampQTbl TEmbed WireBij guardQ
  inlRed liftC liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padPrimBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPost)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes fmax
  wideBits wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL SmallF SmallP smallP_append
  wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps
  compileComp_genW_op compOpW exprOpW redOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR bits_le_of_lt_two_pow compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueriesIn.mono queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompIter (codeIter fits_iter iterDec iterDec_length
  iterInit iterInit_length wireEval_iter)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compEMF_extL compEMF_extR
  compEMF_extWOp_K compLitK compMFOpB compMFTbl compMFTbl_bnd_K compSz loopBase_extR')
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase
  compilePhase_length phaseProg ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head Mid pre_of_mid straight_det)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK blockAt_cast codeLet
  compileExpr exprExtra exprLen exprReq gen_leaf loopX)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode QueryL QueryR
  QueryW SampCode SampCodeOK asmExtCodeC concreteCompMapCfmCode concreteExtCodeC
  concreteExtCodeC_extLC concreteExtCodeC_extRC concreteExtCodeC_extWC)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  atomicSignalMsgParseTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extL withInlineE_extWOp)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline Slots ValFitsW
  exprFitsW guardRun gsupp numRegs regFp regHp wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardOK)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps
  compOps_inlR compOps_liftC compOps_renameM exprOps_renameM queriesIn_liftC queriesIn_renameM
  redOps_inlRed redOps_liftRed redQueriesIn_inlRed redQueriesIn_liftRed)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extL loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navStep navSteps
  rC rD rI rN rONE rR rSB rT rWR rX rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Compile.Phase (Repr_valFitsW regC regLen regOut regSt regT regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length
  sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.Prims (execs loadSlot storeSlot straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (TailPre envHead envHead_cons
  framePre_head qEnc qSeg1 qSeg1_exec qSeg1_length qSeg1_safe queryCfg_regs_ne
  queryCfg_regs_outLen regD regQ runIn_none_of_block unpackWords_writeWords_take
  wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN codeQueryN_length qSeg3N
  queryTailN)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK CompOKG CompOKGAt CompOKG_ret JSpec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (bind_keyC bind_keyK fits_bind)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fsPubG_domain
  lawful_primAdd_domain lawful_saltPrfG_domain lawful_slotG_domain lawful_wireG_domain)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.Code (blobLen loopC putBit putBit_length rdBit rdBit_length
  wrConst wrConst_length)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.DesI (NScratch)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nserPrefixed nwSerCode
  nwSerCode_length nwSerPost nwSerPre nwSer_serFOK serKeepN_regFp_regQ wrConstSeq
  wrConstSeq_length)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm saltPrfCod_adm
  sessCodIn sessCodLay sessCodLay_layEnc sessCodTy sessPrimAdd_encode_inl sessPrimAdd_encode_inr
  slotOtccaCod_adm wireOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm vector_bv8_length)
open Computational.Proofs.WordRAM.Native.SessLayPt (layNoNatTag_sLayPt ptBitsOf sLayPt
  sLayPtDesCode sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer fsaeadPubChalSer
  fsaeadPubChalSer_bits_inr layNoNatTag ptEncDomSer regQ_ge13 saltPrfChalSer
  saltPrfChalSer_bits_inr sessDomSer sessDomSer_bits_add sessDomTy sessOpFlat sessOpTagBits
  sessOpTagBits_eq slotOtccaChalSer slotOtccaChalSer_bits_inr symOpDomSer tyFlat
  valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto queryCfg queryOK)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.singleton)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (advQuerySitesAux_length_le)
open Computational.Proofs.WordRAM.Session.DynIdBase (DynIdOp IdsT PureOpLift botVar defaultIdKey
  defaultIdOf dynExtOps dynIdKeyE dynInTy dynLIdsExpr dynPartyIdKeyE elimDynComp elimDynExpr
  elimDynRed liftStaticC liftStaticE prependIdsRed pureOpLiftFs queriesIn_elimDynComp ren2 ren3
  wkBotVar)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFsPubRed dynFsPubRed_redOps)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (aeadKDecExprExt aeadKEncExprExt
  aeadRDecExprExt aeadREncExprExt dynFsLSaltRed dynFsLSaltRedExt dynFsLWireRed dynFsLWireRedExt
  dynFsSlotSaltRed dynFsSlotSaltRedExt dynFsSlotWireRed dynFsSlotWireRedExt fsLSaltRedAtomicExt
  fsLWireRedAtomicExt fsSlotSaltRedAtomicExt fsSlotWireRedAtomicExt lSaltMacroBundleExt
  lWireMacroBundleExt liftStaticRed slotSwMacroBundleExt swOpMacroExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst
  dynFsCompiledReds dynFsPubCC dynFsPubRedR_ops dynFsSlotCC dynOneStageGameCodecCode)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (clampNat clampNat_eq_self
  layEnc_clampNat_length_le natLeavesLt_clampNat sLayPtDesCodeCap sLayPtDesCodeCap_length
  sLayPtDesLenCap sLayPt_desFOKN_clamp valFitsW_clampNat)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode flatSerLen
  flatSer_len_eq initPCN_caps handlePCN_caps finishPCN_caps nativeRC_pcCaps navCode_length navLen
  navStepsLen prefixedFlatSer_len_eq primW_codeQueryN sLayPtCapLen sLayPtDesLenCap_eq
  sLayPtDesLen_eq sLayPtPlainLen sessSmallOp sp_flatSer sp_phaseDesCode sp_prefixedFlatSer
  sp_sLayPtDesCode sp_sLayPtDesCodeCap)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsCovAdv fsLiftRest1 fsPadIface fsPadSurj
  fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (copyBitsFromBlob copyBitsFromBlob_length
  fsCovPrimCode fsDst fsFB fsHB fsOtherTD fsOtherTS fsOtherXMax fsPrimAnsCap fsPubAnsCap fsPubTD
  fsPubTS fsPubXMax fsSlotAnsCap fsWireAnsCap fsaeadPubQC saltPrfQC slotOtccaQC wireByte66Step
  wireByte66Step_length wireBytesVec66SerCode wireBytesVec66SerCode_length wireOtccaChalSerCode
  wireOtccaChalSerCode_length wireOtccaChalSerLen wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (BindQueryVar0 CompSafeAt ExtCode.sumInl
  PrimOKCOn QueryCodeOKAt compileExpr_sumInl_okOn fsAdvSampCode fsAdvSampCode_L fsAdvSampCode_R
  fsAdvSampCode_W fsAdvSampCode_ok35 fsEMF fsEMF0 fsOpB fsOpB0 lWireAd66 lWireAd66_decode_encode
  redOps_compilePureRed redOps_reSampR sumInl_extL sumInl_extR sumInl_extWOp)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI assoc6Code encodeListBits flatNSer
  fsCrOptTSer fsPubQL_adm fsPubRTSer nwTSerCode nwTSerCode_length ofNSerI phaseDesAssoc6Code
  phaseDesAssoc6Len phaseDesCode phaseDesLen slotQ_adm slotRTSer tserList tserListPre
  tserListStep tserOpt tserProd tserUntaggedSum)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn fsaeadPubTargetIfaceR
  fsaeadPubWireSurjR saltPrfTargetIfaceR saltPrfWireSurjR slotOtccaTargetIfaceR
  slotOtccaWireSurjR wireOtccaSurjR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (compNodes_inlR compNodes_reSampC')
open Computational.Proofs.WordRAM.Session.FsSimBase (flatDesConst fsCovPrimAns fsPubG_sigma_split
  fsPubPadA fsPure_extOK35 fsSaltPadA fsSlotPadA fsWirePadA fsaeadPub_ans_layEnc padDomCodec
  padPairCodec padWireAnsA sLayPt_desFOKN_flat saltPrfG_sigma_split saltPrf_ans_layEnc
  slotG_sigma_split slotOtcca_ans_layEnc wireG_sigma_split wireOtccaChalSerCode_serFOK
  wireOtccaChalTSer wireOtccaQC_okAt wireOtcca_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (fsEMF_extR7 fsTbl_postE_nodes)
open Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst (compNodes_liftC_le_tightCN
  exprNoOp exprNodes_renameM' slotSwQB slotSwQueryMacro_tightCN_le slotSwSB
  slotSwSampMacro_tightCN_le srcExprN srcTightCN srcTightEN swOpB swOpMacro_exprNodes_le
  swOpMacro_tightEN_le swOpN tightCN tightCN_compilePureComp_le tightCN_reSampC tightCN_renameM
  tightEN tightENP tightENP_fst_le tightENP_renameM)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fsaeadPubWireBij saltPrfWireBij
  slotOtccaWireBij wireOtccaSurj)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt sessQueryMaxSlot)
open Computational.Proofs.WordRAM.Session.SpkExtCode (finishPCN handlePCN initPCN nativeRC)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj sLiftOfQ_toQ_inr sLiftOfQ_toQ_ptag)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base

/-! ## §1. Code-Size, Register-Count, Query-Sites, & `descBits ≤ 2 ^ 38` -/

section CodeSizeAndDescBits

/-- Cost-light wide-bit charge `6922 + 2 * cost` on pure `.inl` ops (`0` on `.inr`). -/
@[expose] def fsOpW_K (ℓ : ℕ) (Pt : Type) {C : Crypto} {encT : Pt → PublicKey} :
    (atomicFsOps ℓ Pt C encT).Op → ℕ :=
  Sum.elim (fun o => 6922 + 2 * (atomicPureOps ℓ Pt).cost o) (fun _ => 0)

theorem fsEMF0_extR7 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) :
    ExtR 7 (fsEMF0 ℓ Pt C encT w) :=
  sumInl_extR (compEMF_extR ℓ Pt w hw64)

theorem fsEMF0_extL {ℓ w C_L : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w) (hC : 4225 ≤ C_L)
    (C : Crypto) (encT : Pt → PublicKey) :
    ExtL C_L (fsEMF0 ℓ Pt C encT w) :=
  sumInl_extL (compEMF_extL ℓ Pt w hw64 hC)

theorem fsEMF0_extWOp_K {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w)
    (hN : 15 ≤ N) (hwN : w ≤ N) (C : Crypto) (encT : Pt → PublicKey) :
    ExtWOp N (fsOpW_K ℓ Pt) (fsEMF0 ℓ Pt C encT w) :=
  sumInl_extWOp (compEMF_extWOp_K ℓ Pt w hw64 hN hwN)

theorem fsEMF_extL {ℓ w C_L : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w) (hC : 4225 ≤ C_L)
    (C : Crypto) (encT : Pt → PublicKey) :
    ExtL C_L (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) := by
  have hbndParse := atomicSignalMsgParseTbl_bnd (ℓ := ℓ) (Pt := Pt) w hw64 (le_rfl : w ≤ w)
    (compSz ℓ Pt w) (fun _ => le_rfl) (fun _ => le_rfl)
  exact sumInl_extL
    (withInlineE_extL _ _
      (loopBase_extL (atomicPureOps ℓ Pt) (by omega))
      (TblBnd.orElse
        (compMFTbl_bnd_K ℓ Pt w hw64 (N := w) (by omega) le_rfl)
        (hbndParse.mono (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => Nat.zero_le _)))
      (by omega))

theorem fsEMF_extWOp_K {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w)
    (hN : 15 ≤ N) (hwN : w ≤ N) (C : Crypto) (encT : Pt → PublicKey) :
    ExtWOp N (fsOpW_K ℓ Pt) (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) := by
  have hbndParse := atomicSignalMsgParseTbl_bnd (ℓ := ℓ) (Pt := Pt) w hw64 hwN
    (compSz ℓ Pt w) (fun _ => le_rfl) (fun _ => le_rfl)
  exact sumInl_extWOp
    (withInlineE_extWOp _ _
      (loopBase_extWOp (atomicPureOps ℓ Pt) hN _)
      (TblBnd.orElse
        (compMFTbl_bnd_K ℓ Pt w hw64 hN hwN)
        (hbndParse.mono (fun _ _ => le_rfl) le_rfl (by decide) (fun _ => Nat.zero_le _)))
      (fun _ => le_rfl))

/-- Active-tag predicate on `fsPadIface` bounding parametric `.hmacSha256Op m` tags to `m.1 < 2 ^ 32`
and rejecting `.inr` rest tags (all 5 `Fs` 1-stage transducers only ever use `.hmacSha256Op 1`). -/
@[expose] def fsPadSmallTag {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (fsPadIface ℓ Pt C encT W I).Tag → Bool
  | .inl (.inl ⟨.inr (.inr (.hmacSha256Op m)), _⟩) => decide (m.1 < 2 ^ 32)
  | .inl _ => true
  | .inr _ => false

theorem fsPadSmallTag_isLeft {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {g : (fsPadIface ℓ Pt C encT W I).Tag} (h : fsPadSmallTag g = true) :
    g.isLeft = true := by
  cases g with
  | inl _ => rfl
  | inr _ => exact Bool.noConfusion h


/-! ### Discharging `RedQueriesIn fsPadSmallTag`, `RedOps`, `CompLitsLt`, and `compNodes` for the 5 `Fs` 1-Stage Transducers -/

/-- Pre-lift `atomicFsOps` predicate bounding pure `.inl` costs (`≤ 65000` at `ℓ < 10 ^ 6`) and
restricting `.hmacSha256Op m` to `m.1 < 2 ^ 32`. -/
@[expose] def fsPreSmall {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (atomicFsOps ℓ Pt C encT).Op → Prop
  | .inl p => p.cost ℓ ≤ 65000
  | .inr (.inl .ptEncPk) => True
  | .inr (.inr (.hmacSha256Op m)) => m.1 < 2 ^ 32
  | .inr (.inr _) => True

/-- One-shot transfer of `RedOps fsPreSmall` across `reSampR` + `fsLiftRest1` into BOTH
`RedQueriesIn (fsPadSmallTag · = true)` and `RedOps (fsOpW_K ℓ Pt · ≤ 140000)`. -/
theorem fsLiftRest1_reSampR_small_and_ops {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn I)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rIn aIn .bool .bool)
    (hPre : RedOps fsPreSmall R) :
    let RL := fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)
    RedQueriesIn (fun g => fsPadSmallTag g = true) RL ∧
      RedOps (fun o => fsOpW_K ℓ Pt o ≤ 140000) RL := by
  let I_re := reSampI I f
  let R_re := reSampR f R
  have hRe : RedOps fsPreSmall R_re := redOps_reSampR f R hPre
  have hPost : TblPostOps (fun o => fsOpW_K ℓ Pt o ≤ 140000) (fsTblAdv ℓ Pt C encT W) := by
    rintro (p | (⟨⟩ | s)) h
    · exact nomatch h
    · trivial
    · cases s <;> trivial
  have hImpOps : ∀ o : (atomicFsOps ℓ Pt C encT).Op, fsPreSmall o →
      (fsTblAdv ℓ Pt C encT W o).isSome = true ∨ fsOpW_K ℓ Pt o ≤ 140000 := by
    rintro (p | (⟨⟩ | s)) ho
    · have hp : p.cost ℓ ≤ 65000 := ho
      exact Or.inr (by dsimp only [fsOpW_K]; change 6922 + 2 * p.cost ℓ ≤ 140000; omega)
    · exact Or.inl rfl
    · cases s <;> exact Or.inl rfl
  have hImpTag : ∀ o : (atomicFsOps ℓ Pt C encT).Op, fsPreSmall o →
      ∀ (h : (fsTblAdv ℓ Pt C encT W o).isSome = true),
        fsPadSmallTag (I := I_re) (.inl (.inl ⟨o, h⟩)) = true := by
    rintro (p | (⟨⟩ | s)) ho h
    · exact nomatch h
    · rfl
    · cases s with
      | hmacSha256Op m => exact decide_eq_true ho
      | _ => rfl
  refine ⟨redQueriesIn_inlRed _ _ _ (redQueriesIn_liftRed (fun _ hs => nomatch hs) R_re
      ⟨CompOps.mono hImpTag _ hRe.1, CompOps.mono hImpTag _ hRe.2.1,
        CompOps.mono hImpTag _ hRe.2.2⟩
      ⟨QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _),
       QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _),
       QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _)⟩),
    redOps_inlRed _ _ _ (redOps_liftRed hPost R_re
      ⟨CompOps.mono hImpOps _ hRe.1, CompOps.mono hImpOps _ hRe.2.1,
        CompOps.mono hImpOps _ hRe.2.2⟩)⟩

private theorem vecU8_len_local {n : ℕ} (v : List.Vector (BitVec 8) n) :
    (CryptoVerification.E2E.vecU8 v).length = n := by
  change (v.toList.map _).length = n
  rw [List.length_map, v.toList_length]

private theorem exprOps_fsPreSmall_liftStaticE {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ t} (he : ExprOps fsPreSmall e) :
    ExprOps (Sum.elim fsPreSmall (fun _ => True)) (liftStaticE e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op _ _ ih => exact ⟨he.1, ih he.2⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih he
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      exact ⟨ih1 he.1, ih2 he.2.1, ih3 he.2.2⟩

private theorem compOps_fsPreSmall_liftStaticC {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFsOps ℓ Pt C encT) I Γ t} (hc : CompOps fsPreSmall c) :
    CompOps (Sum.elim fsPreSmall (fun _ => True)) (liftStaticC c) := by
  induction c with
  | ret e | sample _ e | query _ e => exact exprOps_fsPreSmall_liftStaticE hc
  | bind _ _ ih1 ih2 => exact ⟨ih1 hc.1, ih2 hc.2⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      exact ⟨exprOps_fsPreSmall_liftStaticE hc.1, ih1 hc.2.1, ih2 hc.2.2⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      exact ⟨exprOps_fsPreSmall_liftStaticE hc.1, ih hc.2⟩
  | consumeFirstM _ l _ mk ih =>
      exact ⟨exprOps_fsPreSmall_liftStaticE hc.1, ih hc.2.1,
        exprOps_fsPreSmall_liftStaticE hc.2.2⟩
  | foldM _ l z _ ih =>
      exact ⟨exprOps_fsPreSmall_liftStaticE hc.1, exprOps_fsPreSmall_liftStaticE hc.2.1,
        ih hc.2.2⟩

private theorem redOps_fsPreSmall_elimDynRed {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I G Cd rIn aIn aOut out)
    (hR : RedOps (Sum.elim fsPreSmall (fun _ => True)) R) :
    RedOps fsPreSmall (elimDynRed (pureOpLiftFs ℓ Pt C encT) R) := by
  refine Computational.Proofs.WordRAM.Session.DynIdBase.redOps_elimDynRed
    (pureOpLiftFs ℓ Pt C encT) ?_ hR
  intro p hp
  rcases hp with rfl | rfl <;>
    exact ⟨by dsimp [fsPreSmall, AtomicPureOp.cost]; omega, trivial⟩

private theorem exprOps_ren_imp {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {Γ Δ : List (Ty S)} {t : Ty S} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {e : Expr O Γ t}
    (h : ExprOps P e) : ExprOps P (e.renameM ξ) :=
  (exprOps_renameM (P := P) e ξ).2 h

private theorem atomicPureOp_cost_mono {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) (p : AtomicPureOp) :
    p.cost ℓ₁ ≤ p.cost ℓ₂ := by
  cases p <;> dsimp only [AtomicPureOp.cost] <;> first | exact le_rfl | omega

private theorem fsPreSmall_pure_of_lt {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    (hℓ : ℓ < 10 ^ 6) (p : AtomicPureOp) (hp : p.cost 1000000 ≤ 65000) :
    fsPreSmall (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (.inl p) :=
  (atomicPureOp_cost_mono (Nat.le_of_lt hℓ) p).trans hp

private theorem fsPreSmall_pure_const {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    (p : AtomicPureOp) (heq : ∀ k, p.cost k = p.cost 0) (hp : p.cost 0 ≤ 65000) :
    fsPreSmall (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (.inl p) := by
  change p.cost ℓ ≤ 65000; rw [heq ℓ]; exact hp

private theorem fsPreSmall_sym1 {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    fsPreSmall (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (.inr (.inr (.hmacSha256Op 1))) := by
  change (1 : ℕ) < 2 ^ 32; decide

private theorem exprOps_pkLit_fsPreSmall {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps fsPreSmall (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) := by
  dsimp only [pkLitExpr, opPure, ExprOps, fsPreSmall, AtomicPureOp.cost]
  simp only [PNat.val_ofNat, vecU8_len_local]
  exact ⟨by omega, by omega, trivial⟩

private theorem exprOps_idKeyLit_fsPreSmall {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps fsPreSmall (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) := by
  dsimp only [idKeyLitExpr, opPure, ExprOps, fsPreSmall, AtomicPureOp.cost]
  simp only [PNat.val_ofNat, vecU8_len_local]
  exact ⟨by omega, by omega, trivial⟩

private theorem exprOps_optBytesEq_fsPreSmall {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} {Γ : List (Ty (atomicSig ℓ Pt))}
    {x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (B 32))}
    (hx : ExprOps fsPreSmall x) (hy : ExprOps fsPreSmall y) :
    ExprOps fsPreSmall (optBytesEqExpr ℓ Pt C encT x y) := by
  dsimp only [optBytesEqExpr, opPure, ExprOps]
  exact ⟨hx, ⟨hy, trivial, trivial⟩, exprOps_ren_imp hy, trivial,
    fsPreSmall_pure_const _ (fun _ => rfl) (by decide), trivial, trivial⟩

private theorem exprOps_optPtEq_fsPreSmall {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} {Γ : List (Ty (atomicSig ℓ Pt))}
    {x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt PtT)}
    (hx : ExprOps fsPreSmall x) (hy : ExprOps fsPreSmall y) :
    ExprOps fsPreSmall (optPtEqExpr ℓ Pt C encT x y) := by
  dsimp only [optPtEqExpr, opPure, opPtEncPk, ExprOps]
  exact ⟨hx, ⟨hy, trivial, trivial⟩, exprOps_ren_imp hy, trivial,
    fsPreSmall_pure_const _ (fun _ => rfl) (by decide), ⟨trivial, trivial⟩,
    trivial, trivial⟩

private theorem exprOps_eqLpub_fsPreSmall {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} {Γ : List (Ty (atomicSig ℓ Pt))}
    {x y : Expr (atomicFsOps ℓ Pt C encT) Γ lpubT}
    (hx : ExprOps fsPreSmall x) (hy : ExprOps fsPreSmall y) :
    ExprOps fsPreSmall (eqLpubExpr ℓ Pt C encT x y) := by
  dsimp only [eqLpubExpr, opPure, ExprOps]
  repeat' first
    | exact hx
    | exact hy
    | exact exprOps_optBytesEq_fsPreSmall trivial trivial
    | exact fsPreSmall_pure_const _ (fun _ => rfl) (by decide)
    | refine ⟨?_, ?_⟩
    | exact True.intro

private theorem exprOps_eqFig8PubAd_fsPreSmall {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} {Γ : List (Ty (atomicSig ℓ Pt))}
    {x y : Expr (atomicFsOps ℓ Pt C encT) Γ fig8PubAdT}
    (hx : ExprOps fsPreSmall x) (hy : ExprOps fsPreSmall y) :
    ExprOps fsPreSmall (eqFig8PubAdExpr ℓ Pt C encT x y) := by
  dsimp only [eqFig8PubAdExpr, opPure, opPtEncPk, ExprOps]
  repeat' first
    | exact hx
    | exact hy
    | exact exprOps_optPtEq_fsPreSmall trivial trivial
    | exact exprOps_optBytesEq_fsPreSmall trivial trivial
    | exact exprOps_eqLpub_fsPreSmall trivial trivial
    | exact fsPreSmall_pure_const _ (fun _ => rfl) (by decide)
    | refine ⟨?_, ?_⟩
    | exact True.intro

private theorem exprOps_eqSlotAd_fsPreSmall {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} {Γ : List (Ty (atomicSig ℓ Pt))}
    {x y : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT}
    (hx : ExprOps fsPreSmall x) (hy : ExprOps fsPreSmall y) :
    ExprOps fsPreSmall (eqSlotAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩, exprOps_eqFig8PubAd_fsPreSmall trivial trivial⟩

private theorem exprOps_lHeader_fsPreSmall {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} {Γ : List (Ty (atomicSig ℓ Pt))}
    {aE : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT} (ha : ExprOps fsPreSmall aE) :
    ExprOps fsPreSmall (lHeaderExpr ℓ Pt C encT aE) := by
  dsimp only [lHeaderExpr, opPure, opPtEncPk, ExprOps]
  refine ⟨ha, ?_⟩
  repeat' first
    | exact exprOps_pkLit_fsPreSmall _
    | exact fsPreSmall_pure_const _ (fun _ => rfl) (by decide)
    | refine ⟨?_, ?_⟩
    | exact True.intro

private theorem exprOps_eqWireSignalHdr_fsPreSmall {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} {Γ : List (Ty (atomicSig ℓ Pt))}
    {x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSignalHdrT}
    (hx : ExprOps fsPreSmall x) (hy : ExprOps fsPreSmall y) :
    ExprOps fsPreSmall (eqWireSignalHdrExpr ℓ Pt C encT x y) := by
  dsimp only [eqWireSignalHdrExpr, opPure, ExprOps]
  repeat' first
    | exact hx
    | exact hy
    | exact exprOps_optBytesEq_fsPreSmall trivial trivial
    | exact fsPreSmall_pure_const _ (fun _ => rfl) (by decide)
    | refine ⟨?_, ?_⟩
    | exact True.intro

private theorem exprOps_signalEncodeSerOnly_fsPreSmall {ℓ : ℕ} {Pt : Type}
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) :
    ExprOps fsPreSmall (signalEncodeSerOnlyExpr ℓ Pt C encT) := by
  dsimp only [signalEncodeSerOnlyExpr, opPure, opSym, ExprOps]
  repeat' first
    | exact exprOps_idKeyLit_fsPreSmall _
    | exact fsPreSmall_pure_of_lt hℓ _ (by decide)
    | refine ⟨?_, ?_⟩
    | exact True.intro

private theorem exprOps_lPubOf_fsPreSmall {ℓ : ℕ} {Pt : Type} (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) (he : ExprOps fsPreSmall e) :
    ExprOps fsPreSmall (lPubOfExpr ℓ Pt C encT e) := by
  dsimp only [lPubOfExpr, opPure, ExprOps]
  refine ⟨he, ?_⟩
  repeat' first
    | exact fsPreSmall_pure_of_lt hℓ _ (by decide)
    | refine ⟨?_, ?_⟩
    | exact True.intro

private theorem compOps_sampleIdeal_fsPreSmall {ℓ : ℕ} {Pt : Type} (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface (atomicSig ℓ Pt) T}
    (draw : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : ReductionDsl.AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hdraw : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : ReductionDsl.AtomicBaseUnif),
      CompOps fsPreSmall (draw (Γ := Γ) b)) :
    CompOps fsPreSmall (sampleIdealComp ℓ Pt C encT draw (I := I)) := by
  dsimp only [sampleIdealComp, sampleU64Comp, exprWkTop1, saltOfSlotAdExpr, opPure, opSym,
    CompOps, ExprOps]
  repeat' first
    | exact hdraw _
    | exact exprOps_lHeader_fsPreSmall trivial
    | exact exprOps_ren_imp (exprOps_signalEncodeSerOnly_fsPreSmall hℓ C encT)
    | exact fsPreSmall_pure_of_lt hℓ _ (by decide)
    | exact fsPreSmall_sym1
    | refine ⟨?_, ?_⟩
    | exact True.intro

private theorem compOps_sampleMsgKey_fsPreSmall {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (encT : Pt → PublicKey) {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface (atomicSig ℓ Pt) T}
    (draw : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : ReductionDsl.AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hdraw : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : ReductionDsl.AtomicBaseUnif),
      CompOps fsPreSmall (draw (Γ := Γ) b))
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    CompOps fsPreSmall (sampleMsgKeyComp ℓ Pt C encT draw (Γ := Γ)) :=
  ⟨hdraw .bv256, hdraw .bv128, hdraw .bv256, ⟨⟨trivial, trivial⟩, trivial⟩⟩

private theorem exprOps_swOpMacroExt_fsPreSmall {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) :
    ∀ o, ExprOps (Sum.elim fsPreSmall (fun _ => True)) (swOpMacroExt (Pt := Pt) ℓ C encT o) := by
  have haKe : ExprOps (Sum.elim fsPreSmall (fun _ => True))
      (aeadKEncExprExt (Pt := Pt) ℓ C encT) := by
    dsimp only [aeadKEncExprExt, dynPartyIdKeyE, dynIdKeyE, saltOfSlotAdExpr, opPure, opSym,
      opPtEncPk, liftStaticE, ExprOps, Sum.elim]
    repeat' first
      | exact exprOps_fsPreSmall_liftStaticE (exprOps_pkLit_fsPreSmall _)
      | exact exprOps_fsPreSmall_liftStaticE (exprOps_lHeader_fsPreSmall trivial)
      | exact exprOps_fsPreSmall_liftStaticE
          (exprOps_ren_imp (exprOps_signalEncodeSerOnly_fsPreSmall hℓ C encT))
      | exact fsPreSmall_pure_of_lt hℓ _ (by decide)
      | exact fsPreSmall_sym1
      | refine ⟨?_, ?_⟩
      | exact True.intro
  have haKd : ExprOps (Sum.elim fsPreSmall (fun _ => True))
      (aeadKDecExprExt (Pt := Pt) ℓ C encT) := by
    dsimp only [aeadKDecExprExt, dynPartyIdKeyE, dynIdKeyE, opPure, opSym, liftStaticE, ExprOps,
      Sum.elim]
    repeat' first
      | exact exprOps_fsPreSmall_liftStaticE
          (exprOps_eqWireSignalHdr_fsPreSmall ⟨trivial, trivial⟩
            (exprOps_lHeader_fsPreSmall trivial))
      | exact fsPreSmall_pure_of_lt hℓ _ (by decide)
      | exact fsPreSmall_sym1
      | refine ⟨?_, ?_⟩
      | exact True.intro
  have haRe : ExprOps (Sum.elim fsPreSmall (fun _ => True))
      (aeadREncExprExt (Pt := Pt) ℓ C encT) := by
    dsimp only [aeadREncExprExt, saltOfSlotAdExpr, opPure, opSym, liftStaticE, ExprOps,
      Sum.elim]
    repeat' first
      | exact exprOps_ren_imp haKe
      | exact fsPreSmall_pure_of_lt hℓ _ (by decide)
      | exact fsPreSmall_sym1
      | refine ⟨?_, ?_⟩
      | exact True.intro
  have haRd : ExprOps (Sum.elim fsPreSmall (fun _ => True))
      (aeadRDecExprExt (Pt := Pt) ℓ C encT) := by
    dsimp only [aeadRDecExprExt, saltOfSlotAdExpr, opPure, opSym, liftStaticE, ExprOps,
      Sum.elim]
    repeat' first
      | exact exprOps_ren_imp haKd
      | exact fsPreSmall_pure_of_lt hℓ _ (by decide)
      | exact fsPreSmall_sym1
      | refine ⟨?_, ?_⟩
      | exact True.intro
  rintro ((_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _)))
  · exact haKe
  · exact haKd
  · exact exprOps_fsPreSmall_liftStaticE trivial
  · exact exprOps_fsPreSmall_liftStaticE (exprOps_eqSlotAd_fsPreSmall trivial trivial)
  · exact exprOps_fsPreSmall_liftStaticE
      ⟨fsPreSmall_pure_of_lt hℓ _ (by decide), trivial, trivial⟩
  · exact exprOps_fsPreSmall_liftStaticE (by
      dsimp only [eqWireSaltCtExpr, opPure, ExprOps]
      repeat' first
        | exact fsPreSmall_pure_const _ (fun _ => rfl) (by decide)
        | refine ⟨?_, ?_⟩
        | exact True.intro)
  · exact exprOps_fsPreSmall_liftStaticE
      ⟨fsPreSmall_pure_const _ (fun _ => rfl) (by decide), trivial, trivial⟩
  · exact haRe
  · exact haRd
  · exact exprOps_fsPreSmall_liftStaticE trivial
  · exact exprOps_fsPreSmall_liftStaticE (exprOps_eqSlotAd_fsPreSmall trivial trivial)
  · exact exprOps_fsPreSmall_liftStaticE
      ⟨fsPreSmall_pure_of_lt hℓ _ (by decide), trivial, trivial⟩
  · exact exprOps_fsPreSmall_liftStaticE (by
      dsimp only [eqWireSaltCtExpr, opPure, ExprOps]
      repeat' first
        | exact fsPreSmall_pure_const _ (fun _ => rfl) (by decide)
        | refine ⟨?_, ?_⟩
        | exact True.intro)
  · exact exprOps_fsPreSmall_liftStaticE
      ⟨fsPreSmall_pure_const _ (fun _ => rfl) (by decide), trivial, trivial⟩
  · dsimp only [swOpMacroExt, dynLIdsExpr, ExprOps, Sum.elim]
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · exact exprOps_fsPreSmall_liftStaticE (exprOps_lHeader_fsPreSmall trivial)
  · exact exprOps_fsPreSmall_liftStaticE (exprOps_eqWireSignalHdr_fsPreSmall trivial trivial)
  · exact exprOps_fsPreSmall_liftStaticE
      ⟨fsPreSmall_pure_of_lt hℓ _ (by decide), trivial⟩

theorem dynFsPubRed_fsPreSmall {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    RedOps fsPreSmall (dynFsPubRed (Pt := Pt) ℓ C encT) := by
  refine dynFsPubRed_redOps ℓ C encT ?_
  split_ifs with hℓ
  · exact redOps_compilePureRed _ _ _ rfl rfl
      (fun _ => exprOps_lPubOf_fsPreSmall hℓ C encT (.snd (.var .zero)) trivial)
      (fun s => nomatch s) (fun g => by cases g <;> trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem dynFsSlotSaltRed_fsPreSmall {ℓ qR m : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    RedOps fsPreSmall (dynFsSlotSaltRed (Pt := Pt) ℓ C encT qR m) := by
  refine redOps_fsPreSmall_elimDynRed _ ?_
  dsimp only [dynFsSlotSaltRedExt]
  split_ifs with hcond
  · refine redOps_compilePureRed _ _ _ rfl rfl
      (exprOps_swOpMacroExt_fsPreSmall hcond.1 C encT) ?_
      (fun g => by cases g <;> trivial)
    rintro (⟨⟩ | (_ | _ | (_ | _)))
    · dsimp only [slotSwMacroBundleExt, slotSwMacroBundle]
      exact compOps_fsPreSmall_liftStaticC
        (compOps_sampleIdeal_fsPreSmall hcond.1 C encT _ (fun {_} _ => trivial))
    · trivial
    · trivial
    · dsimp only [slotSwMacroBundleExt, slotSwMacroBundle]
      exact compOps_fsPreSmall_liftStaticC
        (compOps_sampleMsgKey_fsPreSmall C encT
          (fun {_} b => Comp.sample (I := slotOtccaTargetIface ℓ Pt)
            (ReductionDsl.UniformSamplerTag.base b) .unit) (fun {_} _ => trivial))
    · trivial
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem dynFsLSaltRed_fsPreSmall {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    RedOps fsPreSmall (dynFsLSaltRed (Pt := Pt) ℓ C encT) := by
  refine redOps_fsPreSmall_elimDynRed _ ?_
  dsimp only [dynFsLSaltRedExt]
  split_ifs with hℓ
  · refine redOps_compilePureRed _ _ _ rfl rfl
      (exprOps_swOpMacroExt_fsPreSmall hℓ C encT) ?_
      (fun _ => trivial)
    rintro ((e | ⟨⟩) | (_ | _ | e))
    · exact nomatch e
    · dsimp only [lSaltMacroBundleExt, lSaltMacroBundle]
      exact compOps_fsPreSmall_liftStaticC
        (compOps_sampleIdeal_fsPreSmall hℓ C encT _ (fun {_} _ => trivial))
    · trivial
    · trivial
    · exact nomatch e
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem dynFsSlotWireRed_fsPreSmall {ℓ qR m : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    RedOps fsPreSmall (dynFsSlotWireRed (Pt := Pt) ℓ C encT qR m) := by
  refine redOps_fsPreSmall_elimDynRed _ ?_
  dsimp only [dynFsSlotWireRedExt]
  split_ifs with hcond
  · refine redOps_compilePureRed _ _ _ rfl rfl
      (exprOps_swOpMacroExt_fsPreSmall hcond.1 C encT) ?_
      (fun g => by cases g <;> trivial)
    rintro (⟨⟩ | (_ | _ | (_ | _)))
    · dsimp only [slotSwMacroBundleExt, slotSwMacroBundle]
      exact compOps_fsPreSmall_liftStaticC
        (compOps_sampleIdeal_fsPreSmall hcond.1 C encT _ (fun {_} _ => trivial))
    · trivial
    · trivial
    · dsimp only [slotSwMacroBundleExt, slotSwMacroBundle]
      exact compOps_fsPreSmall_liftStaticC
        (compOps_sampleMsgKey_fsPreSmall C encT
          (fun {_} b => Comp.sample (I := slotOtccaTargetIface ℓ Pt)
            (ReductionDsl.UniformSamplerTag.base b) .unit) (fun {_} _ => trivial))
    · trivial
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem dynFsLWireRed_fsPreSmall {ℓ qR : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    RedOps fsPreSmall (dynFsLWireRed (Pt := Pt) ℓ C encT qR) := by
  refine redOps_fsPreSmall_elimDynRed _ ?_
  dsimp only [dynFsLWireRedExt]
  split_ifs with hℓ
  · refine redOps_compilePureRed _ _ _ rfl rfl
      (exprOps_swOpMacroExt_fsPreSmall hℓ C encT) ?_
      (fun g => by cases g <;> trivial)
    rintro (e | (_ | _ | e))
    · exact nomatch e
    · trivial
    · trivial
    · exact nomatch e
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩


end CodeSizeAndDescBits

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base
