/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorem type
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFsCompiledReds appears in exported theorem type
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget  -- proof-setup: allow-public-import SessChainBudget / Red1StaticCap / Red2StaticCap appear in exported theorem type
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizePhase
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.TightAdviceAstBridge
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceMacro
import Computational.Proofs.WordRAM.Session.TightAdviceQC

/-!
# Tight Static Advice Caps for All 9 `fs` Reductions (`TightAdviceS2`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Proves `dynFsCompiledReds_tight36`: all 9 fields of `DynIdsTransducers.dynFsCompiledReds` satisfy
their `SessChainBudget.tight36` tiers:
* **XS** (`B ≤ 100M`, `L ≤ 140k`): `pubRed`, `slotSaltRed`, `lSaltRed`, `slotWireRed`, `lWireRed`.
* **S** (`B ≤ 180M`, `L ≤ 300k`): `prgRedZero`, `multiRed`, `prgRedAuth`, `multiRedAuth`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (idsOf ratchetCostBudgetN)
open CryptoVerification.E2E.RAM (FsPubG SaltPrfG SlotG WireG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (fsRatchetCostBudget ratchetCostBudget
  ratchetFsAdapterBudget)
open MainSecurity (BitCodec RAMCond RAMInstr RAMWidthOK RAMWordWindow ramTime ramTimeK)
open ReductionDsl (AtomicBaseUnif AtomicPureOp B BV256 Comp CostedReduction Expr GameCodec IdKey
  Iface OTCCATag Ops PlainT PtT Sig TwoStageCostedReduction Ty U32 U64 Var atomicFsOps
  atomicPureOps atomicSig bits coinOnlyBaseIface derivedMsgKeysT fig8HdrT fig8PubAdT fsRecvStT
  fsRrT fsSendStT fsaeadPubCodec fsaeadPubTargetIface fsaeadRatchetCodec lctT lpubT
  saltPrfTargetIface slotAdT slotOtccaCodec slotOtccaTargetIface wireOtccaTargetIface wireSaltCtT
  wireSignalHdrT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.TightAdviceS2

open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsBoundedWitness fsPubRedAtomic
  hybBaseTy lSaltMacroBundle lWireMacroBundle multiMacroBundle prgZeroMacroBundle pubMacroBundle
  slotSwMacroBundle swBaseTy)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compilePureComp
  compilePureExpr compilePureRed compilePureTwoStageRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr chainGenExpr eqFig8PubAdExpr eqLpubExpr eqPlainExpr eqSaltExpr eqSlotAdExpr
  eqWireSaltCtExpr eqWireSignalHdrExpr fitPlainExpr idKeyLitExpr lHeaderExpr lPubOfExpr
  optBytesEqExpr optPtEqExpr pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleMsgKeyComp
  sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl
  TEmbed liftC liftRed liftRed2 qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb fsCov padRestC padRestL primEmbR)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW exprLitW wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps compOpW
  exprOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CodeSizePhase (sp_finLoad sp_pairLoad sp_serPre
  sp_stStore)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.Codec (desPrologue)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_bnd_K compSz
  loopBase_extR')
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (cdLoadCode finGlue preLoadCode resGlue
  splitCode store3Code)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR QueryW SampCode SampL
  SampR SampW asmExtCodeC asmExtRC asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_R
  concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  atomicSignalMsgParseTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extR)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono exprOps_renameM
  queriesIn_inlR queriesIn_liftC)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode navStep navSteps rC rI rN rSB rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Compile.Phase (finLoadCode pairLoadCode regC regSt regT regX
  serPreCode stStoreCode)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC reSampC reSampI reSampR
  reSampR2)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSamplersR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand)
open Computational.Proofs.WordRAM.Native.Code (blobLen loopC putBit rdBit wrConst wrConst_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nwSerCode nwSerCode_length nwSerPost nwSerPre
  wrConstSeq wrConstSeq_length)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPtDesCode_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer fsaeadPubChalSer prefixedFlatSer
  regQ_ge13 saltPrfChalSer sessDomSer slotOtccaChalSer tyFlat)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (ratchetCostBudgetN_mono)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT defaultIdKey defaultIdOf dynExtOps
  dynIdKeyE dynInTy dynLIds66E dynLIdsExpr dynPartyIdKeyE elimDynComp elimDynExpr elimDynRed
  elimDynRed2 liftStaticC liftStaticE prependIdsRed pureOpLiftFs)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFsPubRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (aeadKDecExprExt aeadKEncExprExt
  aeadRDecExprExt aeadREncExprExt dynFsLSaltRed dynFsLSaltRedExt dynFsLWireRed dynFsLWireRedExt
  dynFsMultiRed dynFsMultiRedAuth dynFsMultiRedAuthExt dynFsMultiRedExt dynFsPrgRedAuth
  dynFsPrgRedAuthExt dynFsPrgRedZero dynFsPrgRedZeroExt dynFsSlotSaltRed dynFsSlotSaltRedExt
  dynFsSlotWireRed dynFsSlotWireRedExt fsLSaltRedAtomicExt fsLWireRedAtomicExt
  fsMultiRedAtomicExt fsMultiRedAuthAtomicExt fsPrgRedAuthAtomicExt fsPrgRedZeroAtomicExt
  fsSlotSaltRedAtomicExt fsSlotWireRedAtomicExt hybOpMacroExt lSaltMacroBundleExt
  lWireMacroBundleExt multiMacroBundleExt prgZeroMacroBundleExt slotSwMacroBundleExt swOpMacroExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst dynFsCompiledReds
  dynFsPubCC dynFsSlotCC dynOneStageGameCodecCode)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (sLayPtDesCodeCap_length)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode flatSerLen
  flatSer_len_eq handlePCN_caps initPCN_caps nativeRC_pcCaps navCode_length navLen navStepsLen
  prefixedFlatSer_len_eq primW_codeQueryN sLayPtDesLen_eq sLayPtPlainLen sp_flatSer
  sp_phaseDesCode sp_sLayPtDesCode sp_sLayPtDesCodeCap)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv1Code FsAdv2Code fsLiftRest1
  fsLiftRest2 fsPadIface fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN copyBitsFromBlob
  copyBitsFromBlob_length fin2PCN fsCoinQC fsCovPrimCode fsDst fsFB fsHB fsOtherTD fsOtherTS
  fsOtherXMax fsPrimAnsCap fsPubAnsCap fsPubTD fsPubTS fsPubXMax fsRatchet2StageRC
  fsRatchetPreBitTSer fsSlotAnsCap fsWireAnsCap fsaeadPubQC nativeRC2 prePCN resPCN saltPrfQC
  slotOtccaQC wireByte66Step wireByte66Step_length wireBytesVec66SerCode wireOtccaChalSerCode
  wireOtccaChalSerCode_length wireOtccaChalSerLen wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_L fsAdvSampCode_R
  fsAdvSampCode_W fsCoinSampCode fsCoinSampCode_L fsCoinSampCode_R fsCoinSampCode_W fsEMF fsEMF0
  fsEMF0_extR red2Ops_compilePureTwoStageRed redOps_compilePureRed sumInl_extR)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI assoc6Code assocSumCode
  assocSumInlArm assocSumInlInrArm assocSumInrArm flatNSer fsCrOptTSer fsPubRTSer fsRatchetQL_adm
  fsRatchetRTSer fsRecvStTSer noWriteReg nwTSerCode nwTSerCode_length ofNSerI phaseDesAssoc6Code
  phaseDesAssoc6Code_length phaseDesAssoc6Len phaseDesCode phaseDesCode_length phaseDesLen
  singlePhaseCodecCode slotRTSer sumL6 tserList tserListPre tserListStep tserOpt tserPrefixed
  tserProd tserUntaggedSum)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCoin2CodeR coinOnlyBaseIfaceR fsCoinPadIfaceR
  fsLiftCoin2R fsSampFn fsaeadPubTargetIfaceR saltPrfTargetIfaceR slotOtccaTargetIfaceR
  wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap Red2StaticCap
  SessChainBudget)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (ExtOpLen QueryLBy
  asmExtCodeC_extCodeCLBy compLen_le_tightCompLen compLitW_elimDynComp_eq' compLitW_inlR
  compLitW_liftC_le' compLitW_reSampC compLitW_renameM' compOpW_elimDynComp_le compOpW_inlR
  compOpW_liftC_le compOpW_mono compOpW_reSampC compOpW_renameM compileRed2B_tight_cap
  compileRedB_tight_cap dynOpLen dynOpW exprLitW_compilePureExpr exprLitW_renameM
  exprOpW_compilePureExpr exprOpW_mono exprOpW_renameM fsEMF0_extOpLen fsEMF0_extWOp_tight
  fsEMF_sigParse_extOpLen fsEMF_sigParse_extWOp_tight fsOpLenTight fsOpWTight liftCompLen
  liftExprLen pureOpLenTight pureOpLenTight_ge_48 pureOpWTight tightCompLen tightCompLen_inlR
  tightCompLen_liftC_le tightCompLen_reSampC tightExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (compSQWeight dynOpQL dynOpQTbl
  dynTagQL liftCompLen_compilePureComp_le liftCompLen_elimDynComp_le liftCompLen_mono
  liftCompLen_renameM liftExprLen_compilePureExpr_le liftExprLen_elimDynExpr_le liftExprLen_mono
  liftExprLen_renameM macroCompLen macroCompLen_mono macroCompLen_renameM macroExprLen
  macroExprLen_mono macroExprLen_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceQC (fsCoinQC_clamp_queryLBy fsSmallAdvTag
  fsSmallCoinTag fsTbl_postLen6 fsTbl_postLitW0 fsTbl_postOpW0 fsaeadPubQC_clamp_queryLBy
  saltPrfQC_clamp_queryLBy slotOtccaQC_clamp_queryLBy wireOtccaQC_clamp_queryLBy)

/-! ## §1. Generic Tight Macro, `compReq`, `liftStatic`, and Clamp Helpers -/

section GenericHelpers

private theorem tightExprLen_le_macroExprLen {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {opL opW : O.Op → ℕ}
    (hop : ∀ o, (tbl o).isSome = false → opL o ≤ opW o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      qFree tbl e = true → tightExprLen opL e ≤ macroExprLen opW e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _
  | _, _, .nil, _ => le_rfl
  | _, _, .op o a, hq => by
      simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq
      have := tightExprLen_le_macroExprLen tbl hop a hq.2
      have := hop o hq.1
      dsimp only [tightExprLen, macroExprLen]; omega
  | _, _, .mulK _ a, hq | _, _, .divK _ a, hq | _, _, .modK _ a, hq | _, _, .not a, hq
  | _, _, .fst a, hq | _, _, .snd a, hq | _, _, .inl a, hq | _, _, .inr a, hq
  | _, _, .some a, hq | _, _, .len a, hq | _, _, .tconst a, hq => by
      have := tightExprLen_le_macroExprLen tbl hop a hq
      dsimp only [tightExprLen, macroExprLen]; omega
  | _, _, .add a b, hq | _, _, .sub a b, hq | _, _, .lt a b, hq | _, _, .eqN a b, hq
  | _, _, .and a b, hq | _, _, .pair a b, hq | _, _, .cons a b, hq | _, _, .take a b, hq
  | _, _, .appendL _ a b, hq | _, _, .findB _ a b, hq | _, _, .anyB _ a b, hq
  | _, _, .mapB _ a b, hq | _, _, .tget a b, hq | _, _, .letE a b, hq => by
      simp only [qFree, Bool.and_eq_true] at hq
      have := tightExprLen_le_macroExprLen tbl hop a hq.1
      have := tightExprLen_le_macroExprLen tbl hop b hq.2
      dsimp only [tightExprLen, macroExprLen]; omega
  | _, _, .ite a b c, hq | _, _, .caseOpt a b c, hq | _, _, .caseSum a b c, hq
  | _, _, .foldrB _ a b c, hq | _, _, .tset a b c, hq => by
      simp only [qFree, Bool.and_eq_true] at hq
      have := tightExprLen_le_macroExprLen tbl hop a hq.1.1
      have := tightExprLen_le_macroExprLen tbl hop b hq.1.2
      have := tightExprLen_le_macroExprLen tbl hop c hq.2
      dsimp only [tightExprLen, macroExprLen]; omega

private theorem liftExprLen_le_macroExprLen {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      liftExprLen tbl opL qL_op e ≤
        macroExprLen
          (fun o => if h : (tbl o).isSome then qL_op ⟨o, h⟩ + 24 else opL o + 12) e := by
  intro Γ t e
  have hOp : ∀ o, (tbl o).isSome = false →
      opL o ≤ (if h : (tbl o).isSome then qL_op ⟨o, h⟩ + 24 else opL o + 12) := by
    intro o h; simp only [h, Bool.false_eq_true, ↓reduceDIte]; omega
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o a iha =>
    cases hq : qFree tbl (.op o a) with
    | true =>
      rw [TightAdviceCore.liftExprLen_of_qFree _ _ _ _ hq]
      exact tightExprLen_le_macroExprLen tbl hOp (.op o a) hq
    | false =>
      dsimp only [liftExprLen, macroExprLen]
      simp only [hq, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    cases hq : qFree tbl _ with
    | true =>
      rw [TightAdviceCore.liftExprLen_of_qFree _ _ _ _ hq]
      exact tightExprLen_le_macroExprLen tbl hOp _ hq
    | false =>
      dsimp only [liftExprLen, macroExprLen]
      simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb | tget a b iha ihb
  | letE a b iha ihb =>
    cases hq : qFree tbl _ with
    | true =>
      rw [TightAdviceCore.liftExprLen_of_qFree _ _ _ _ hq]
      exact tightExprLen_le_macroExprLen tbl hOp _ hq
    | false =>
      dsimp only [liftExprLen, macroExprLen]
      simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
    cases hq : qFree tbl _ with
    | true =>
      rw [TightAdviceCore.liftExprLen_of_qFree _ _ _ _ hq]
      exact tightExprLen_le_macroExprLen tbl hOp _ hq
    | false =>
      dsimp only [liftExprLen, macroExprLen]
      simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega

private theorem liftCompLen_le_macroCompLen {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') (opL : O.Op → ℕ) (sL : ℕ)
    (qL : (withOpQ I E tbl stbl).Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      liftCompLen I E tbl stbl opL sL qL c ≤
        macroCompLen
          (fun o => if h : (tbl o).isSome then qL (.inl ⟨o, h⟩) + 24 else opL o + 12)
          (fun s => (if h : (stbl s).isSome then qL (.inr (.inl ⟨s, h⟩)) else sL) + 12)
          (fun g => qL (.inr (.inr g)) + 12) c
  | _, _, .ret e => liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) e
  | _, _, .bind c k => by
      have := liftCompLen_le_macroCompLen I E tbl stbl opL sL qL c
      have := liftCompLen_le_macroCompLen I E tbl stbl opL sL qL k
      dsimp only [liftCompLen, macroCompLen]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) b
      have := liftCompLen_le_macroCompLen I E tbl stbl opL sL qL c
      have := liftCompLen_le_macroCompLen I E tbl stbl opL sL qL d
      dsimp only [liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .sample s e => by
      have := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) e
      dsimp only [liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .query g e => by
      have := liftExprLen_le_macroExprLen tbl opL (fun g' => qL (.inl g')) e
      dsimp only [liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) e
      have := liftCompLen_le_macroCompLen I E tbl stbl opL sL qL b
      dsimp only [liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .consumeFirstM _ l p mk => by
      have := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) l
      have := liftCompLen_le_macroCompLen I E tbl stbl opL sL qL p
      have := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) mk
      dsimp only [liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .foldM _ l z f => by
      have := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) l
      have := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) z
      have := liftCompLen_le_macroCompLen I E tbl stbl opL sL qL f
      dsimp only [liftCompLen, macroCompLen]; split_ifs <;> omega

private theorem compOpW_compilePureComp_eq {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opW₂ : O₂.Op → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compOpW opW₂ (compilePureComp M c) =
        compOpW (fun o => exprOpW opW₂ (M.opMacro o)) c +
          compSQWeight (fun s => compOpW opW₂ (M.sampMacro s))
            (fun g => compOpW opW₂ (M.queryMacro g)) c
  | _, _, .ret e => by
      dsimp only [compilePureComp, compOpW, compSQWeight]
      rw [exprOpW_compilePureExpr M opW₂ e, Nat.add_zero]
  | _, _, .sample s e => by
      dsimp only [compilePureComp, compOpW, compSQWeight, compWkTop1]
      rw [compOpW_renameM, exprOpW_compilePureExpr M opW₂ e]
  | _, _, .query g e => by
      dsimp only [compilePureComp, compOpW, compSQWeight, compWkTop1]
      rw [compOpW_renameM, exprOpW_compilePureExpr M opW₂ e]
  | _, _, .bind c k => by
      dsimp only [compilePureComp, compOpW, compSQWeight]
      rw [compOpW_compilePureComp_eq M opW₂ c, compOpW_compilePureComp_eq M opW₂ k]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [compilePureComp, compOpW, compSQWeight]
      rw [exprOpW_compilePureExpr M opW₂ b, compOpW_compilePureComp_eq M opW₂ c,
        compOpW_compilePureComp_eq M opW₂ d]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [compilePureComp, compOpW, compSQWeight]
      rw [exprOpW_compilePureExpr M opW₂ e, compOpW_compilePureComp_eq M opW₂ b]; omega
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [compilePureComp, compOpW, compSQWeight]
      rw [exprOpW_compilePureExpr M opW₂ l, compOpW_compilePureComp_eq M opW₂ p,
        exprOpW_compilePureExpr M opW₂ mk]; omega
  | _, _, .foldM _ l z f => by
      dsimp only [compilePureComp, compOpW, compSQWeight]
      rw [exprOpW_compilePureExpr M opW₂ l, exprOpW_compilePureExpr M opW₂ z,
        compOpW_compilePureComp_eq M opW₂ f]; omega

private theorem compLitW_compilePureComp_eq {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compLitW (compilePureComp M c) =
        compLitW c + compOpW (fun o => exprLitW (M.opMacro o)) c +
          compSQWeight (fun s => compLitW (M.sampMacro s))
            (fun g => compLitW (M.queryMacro g)) c
  | _, _, .ret e => by
      dsimp only [compilePureComp, compLitW, compOpW, compSQWeight]
      rw [exprLitW_compilePureExpr M e, Nat.add_zero]
  | _, _, .sample s e => by
      dsimp only [compilePureComp, compLitW, compOpW, compSQWeight, compWkTop1]
      rw [compLitW_renameM', exprLitW_compilePureExpr M e]
  | _, _, .query g e => by
      dsimp only [compilePureComp, compLitW, compOpW, compSQWeight, compWkTop1]
      rw [compLitW_renameM', exprLitW_compilePureExpr M e]
  | _, _, .bind c k => by
      dsimp only [compilePureComp, compLitW, compOpW, compSQWeight]
      rw [compLitW_compilePureComp_eq M c, compLitW_compilePureComp_eq M k]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [compilePureComp, compLitW, compOpW, compSQWeight]
      rw [exprLitW_compilePureExpr M b, compLitW_compilePureComp_eq M c,
        compLitW_compilePureComp_eq M d]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [compilePureComp, compLitW, compOpW, compSQWeight]
      rw [exprLitW_compilePureExpr M e, compLitW_compilePureComp_eq M b]; omega
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [compilePureComp, compLitW, compOpW, compSQWeight]
      rw [exprLitW_compilePureExpr M l, compLitW_compilePureComp_eq M p,
        exprLitW_compilePureExpr M mk]; omega
  | _, _, .foldM _ l z f => by
      dsimp only [compilePureComp, compLitW, compOpW, compSQWeight]
      rw [exprLitW_compilePureExpr M l, exprLitW_compilePureExpr M z,
        compLitW_compilePureComp_eq M f]; omega

private theorem compSQWeight_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {sW₁ sW₂ : I.smp.Samp → ℕ} {qW₁ qW₂ : I.Tag → ℕ}
    (hs : ∀ s, sW₁ s ≤ sW₂ s) (hq : ∀ g, qW₁ g ≤ qW₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compSQWeight sW₁ qW₁ c ≤ compSQWeight sW₂ qW₂ c
  | _, _, .ret _ => le_rfl
  | _, _, .sample s _ => hs s
  | _, _, .query g _ => hq g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      Nat.add_le_add (compSQWeight_mono hs hq c) (compSQWeight_mono hs hq k)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compSQWeight_mono hs hq b

@[simp] private theorem macroExprLen_liftStaticE {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (opW : (dynExtOps O).Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      macroExprLen opW (liftStaticE e) = macroExprLen (fun o => opW (.inl o)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => congrArg (· + opW (.inl o)) (macroExprLen_liftStaticE opW a)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by dsimp only [liftStaticE, macroExprLen]; rw [macroExprLen_liftStaticE opW a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftStaticE, macroExprLen]
      rw [macroExprLen_liftStaticE opW a, macroExprLen_liftStaticE opW b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftStaticE, macroExprLen]
      rw [macroExprLen_liftStaticE opW a, macroExprLen_liftStaticE opW b,
        macroExprLen_liftStaticE opW c]

@[simp] private theorem macroCompLen_liftStaticC {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (opW : (dynExtOps O).Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      macroCompLen opW sW qW (liftStaticC c) = macroCompLen (fun o => opW (.inl o)) sW qW c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => by
      dsimp only [liftStaticC, macroCompLen]; rw [macroExprLen_liftStaticE]
  | _, _, .bind c k => by
      dsimp only [liftStaticC, macroCompLen]
      rw [macroCompLen_liftStaticC opW sW qW c, macroCompLen_liftStaticC opW sW qW k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      dsimp only [liftStaticC, macroCompLen]
      rw [macroExprLen_liftStaticE, macroCompLen_liftStaticC opW sW qW c,
        macroCompLen_liftStaticC opW sW qW d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b => by
      dsimp only [liftStaticC, macroCompLen]
      rw [macroExprLen_liftStaticE, macroCompLen_liftStaticC opW sW qW b]
  | _, _, .consumeFirstM _ _ p _ => by
      dsimp only [liftStaticC, macroCompLen]
      rw [macroExprLen_liftStaticE, macroCompLen_liftStaticC opW sW qW p, macroExprLen_liftStaticE]
  | _, _, .foldM _ _ _ f => by
      dsimp only [liftStaticC, macroCompLen]
      rw [macroExprLen_liftStaticE, macroExprLen_liftStaticE, macroCompLen_liftStaticC opW sW qW f]

@[simp] private theorem exprOpW_liftStaticE {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (opW : (dynExtOps O).Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      exprOpW opW (liftStaticE e) = exprOpW (fun o => opW (.inl o)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => congrArg (opW (.inl o) + ·) (exprOpW_liftStaticE opW a)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by dsimp only [liftStaticE, exprOpW]; rw [exprOpW_liftStaticE opW a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftStaticE, exprOpW]
      rw [exprOpW_liftStaticE opW a, exprOpW_liftStaticE opW b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftStaticE, exprOpW]
      rw [exprOpW_liftStaticE opW a, exprOpW_liftStaticE opW b, exprOpW_liftStaticE opW c]

@[simp] private theorem compOpW_liftStaticC {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (opW : (dynExtOps O).Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      compOpW opW (liftStaticC c) = compOpW (fun o => opW (.inl o)) c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => by
      dsimp only [liftStaticC, compOpW]; rw [exprOpW_liftStaticE]
  | _, _, .bind c k => by
      dsimp only [liftStaticC, compOpW]
      rw [compOpW_liftStaticC opW c, compOpW_liftStaticC opW k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      dsimp only [liftStaticC, compOpW]
      rw [exprOpW_liftStaticE, compOpW_liftStaticC opW c, compOpW_liftStaticC opW d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b => by
      dsimp only [liftStaticC, compOpW]; rw [exprOpW_liftStaticE, compOpW_liftStaticC opW b]
  | _, _, .consumeFirstM _ _ p _ => by
      dsimp only [liftStaticC, compOpW]
      rw [exprOpW_liftStaticE, compOpW_liftStaticC opW p, exprOpW_liftStaticE]
  | _, _, .foldM _ _ _ f => by
      dsimp only [liftStaticC, compOpW]
      rw [exprOpW_liftStaticE, exprOpW_liftStaticE, compOpW_liftStaticC opW f]

@[simp] private theorem exprLitW_liftStaticE {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      exprLitW (liftStaticE e) = exprLitW e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => exprLitW_liftStaticE a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by dsimp only [liftStaticE, exprLitW]; rw [exprLitW_liftStaticE a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftStaticE, exprLitW]; rw [exprLitW_liftStaticE a, exprLitW_liftStaticE b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftStaticE, exprLitW]
      rw [exprLitW_liftStaticE a, exprLitW_liftStaticE b, exprLitW_liftStaticE c]

@[simp] private theorem compLitW_liftStaticC {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      compLitW (liftStaticC c) = compLitW c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => by
      dsimp only [liftStaticC, compLitW]; rw [exprLitW_liftStaticE]
  | _, _, .bind c k => by
      dsimp only [liftStaticC, compLitW]; rw [compLitW_liftStaticC c, compLitW_liftStaticC k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      dsimp only [liftStaticC, compLitW]
      rw [exprLitW_liftStaticE, compLitW_liftStaticC c, compLitW_liftStaticC d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b => by
      dsimp only [liftStaticC, compLitW]; rw [exprLitW_liftStaticE, compLitW_liftStaticC b]
  | _, _, .consumeFirstM _ _ p _ => by
      dsimp only [liftStaticC, compLitW]
      rw [exprLitW_liftStaticE, compLitW_liftStaticC p, exprLitW_liftStaticE]
  | _, _, .foldM _ _ _ f => by
      dsimp only [liftStaticC, compLitW]
      rw [exprLitW_liftStaticE, exprLitW_liftStaticE, compLitW_liftStaticC f]

private theorem exprReq_le_tightExprLen {S : Sig} {O : Ops S} {opL : O.Op → ℕ}
    (E : ExtCode O) (hR : ExtR 32 E)
    (hOp0 : ∀ o ra, opL o = 0 → E.opReq o ra ≤ ra) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprReq E e ≤ 32 * tightExprLen opL e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp [exprReq, tightExprLen]
  | op o a iha =>
    by_cases h0 : opL o = 0
    · have := hOp0 o (exprReq E a) h0
      simp only [exprReq, tightExprLen, h0, Nat.add_zero]; omega
    · have := hR.op o (exprReq E a)
      simp only [exprReq, tightExprLen, Nat.mul_add]; omega
  | findB K a b iha ihb =>
    have := hR.findB K (exprReq E a) (exprReq E b)
    simp only [exprReq, tightExprLen, Nat.mul_add]; omega
  | anyB K a b iha ihb =>
    have := hR.anyB K (exprReq E a) (exprReq E b)
    simp only [exprReq, tightExprLen, Nat.mul_add]; omega
  | mapB K a b iha ihb =>
    have := hR.mapB K (exprReq E a) (exprReq E b)
    simp only [exprReq, tightExprLen, Nat.mul_add]; omega
  | foldrB K a b c iha ihb ihc =>
    have := hR.foldrB K (exprReq E a) (exprReq E b) (exprReq E c)
    simp only [exprReq, tightExprLen, Nat.mul_add]; omega
  | _ => simp only [exprReq, tightExprLen, Nat.mul_add] at *; omega

private theorem compReq_le_tightCompLen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {opL : O.Op → ℕ} {sL : ℕ} {qL : I.Tag → ℕ}
    (E : ExtCode O) (EC : ExtCodeC O I) (hR : ExtR 32 E)
    (hOp0 : ∀ o ra, opL o = 0 → E.opReq o ra ≤ ra)
    (hRC : ExtRC 32 EC) (hsL : 1 ≤ sL) (hqL : ∀ g, 1 ≤ qL g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compReq E EC cm ≤ 32 * tightCompLen opL sL qL cm := by
  have hx := @exprReq_le_tightExprLen S O opL E hR hOp0
  intro Γ t cm
  induction cm with
  | ret e => exact hx e
  | bind c k ihc ihk => dsimp only [compReq, tightCompLen]; omega
  | ite b c d ihc ihd =>
    have := hx b; have := hRC.ite (exprReq E b) (compReq E EC c) (compReq E EC d)
    dsimp only [compReq, tightCompLen]; omega
  | caseOpt b c d ihc ihd =>
    have := hx b; have := hRC.caseOpt (exprReq E b) (compReq E EC c) (compReq E EC d)
    dsimp only [compReq, tightCompLen]; omega
  | caseSum b c d ihc ihd =>
    have := hx b; have := hRC.caseSum (exprReq E b) (compReq E EC c) (compReq E EC d)
    dsimp only [compReq, tightCompLen]; omega
  | sample s e =>
    have := hx e; have := hRC.sample s (exprReq E e)
    dsimp only [compReq, tightCompLen]; omega
  | query g e =>
    have := hx e; have := hRC.query g (exprReq E e); have := hqL g
    dsimp only [compReq, tightCompLen]; omega
  | iter n e b ih =>
    have := hx e; have := hRC.iter n (exprReq E e) (compReq E EC b)
    dsimp only [compReq, tightCompLen]; omega
  | findM K l p ih =>
    have := hx l; have := hRC.findM K (exprReq E l) (compReq E EC p)
    dsimp only [compReq, tightCompLen]; omega
  | anyM K l p ih =>
    have := hx l; have := hRC.anyM K (exprReq E l) (compReq E EC p)
    dsimp only [compReq, tightCompLen]; omega
  | mapM K l f ih =>
    have := hx l; have := hRC.mapM K (exprReq E l) (compReq E EC f)
    dsimp only [compReq, tightCompLen]; omega
  | consumeFirstM K l p mk ih =>
    have := hx l; have := hx mk
    have := hRC.consumeFirstM K (exprReq E l) (compReq E EC p) (exprReq E mk)
    dsimp only [compReq, tightCompLen]; omega
  | foldM K l z f ih =>
    have := hx l; have := hx z
    have := hRC.foldM K (exprReq E l) (exprReq E z) (compReq E EC f)
    dsimp only [compReq, tightCompLen]; omega

private theorem compileComp_asm_clamp_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : ℕ) (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (U : I.Tag → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      QueriesIn (fun g => U g = true) cm →
      compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) cm =
        compLen E (asmExtCodeC sc (clampQueryCode U qc) concreteCompMapCfmCode) cm ∧
      compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) cm =
        compileComp w E (asmExtCodeC sc (clampQueryCode U qc) concreteCompMapCfmCode) cm
  | _, _, .ret _, _ | _, _, .sample _ _, _ => ⟨rfl, rfl⟩
  | _, _, .query g _, hU => by
      have hU' : U g = true := hU
      dsimp only [compLen, compileComp.compLen, compileComp, asmExtCodeC,
        Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC, clampQueryCode]
      simp only [hU', ↓reduceIte, and_self]
  | _, _, .bind c k, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_asm_clamp_eq w E sc qc U c h.1
      obtain ⟨hl2, hc2⟩ := compileComp_asm_clamp_eq w E sc qc U k h.2
      dsimp only [compLen] at hl1 hl2
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hl1, hl2],
        by dsimp only [compileComp]; rw [hl1, hl2, hc1, hc2]⟩
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_asm_clamp_eq w E sc qc U c h.1
      obtain ⟨hl2, hc2⟩ := compileComp_asm_clamp_eq w E sc qc U d h.2
      dsimp only [compLen] at hl1 hl2
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hl1, hl2]; rfl,
        by dsimp only [compileComp]; rw [hl1, hl2, hc1, hc2]; rfl⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_asm_clamp_eq w E sc qc U b h
      dsimp only [compLen] at hl1
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hl1]; rfl,
        by dsimp only [compileComp]; rw [hl1, hc1]; rfl⟩

end GenericHelpers

/-! ## §2. Width, Clamped Query (`QueryW` / `QueryR`), and Phase-Codec (`PCCaps`) Helpers -/

section WidthQueryCodec

private theorem fsEMF_sigParse_extR {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w) :
    ExtR 7 (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) :=
  sumInl_extR
    (withInlineE_extR _ _ (loopBase_extR' ℓ Pt)
      (TblBnd.orElse
        ((compMFTbl_bnd_K ℓ Pt w hw64 (N := w) (by omega) le_rfl).mono
          (fun _ _ => le_rfl) le_rfl (by decide : 4221 ≤ 4225) (fun _ => le_rfl))
        ((atomicSignalMsgParseTbl_bnd ℓ Pt w hw64 le_rfl (compSz ℓ Pt w)
          (fun _ => le_rfl) (fun _ => le_rfl)).mono
          (fun _ _ => le_rfl) le_rfl (by decide : 922 ≤ 4225) (fun _ => Nat.zero_le _))) le_rfl)

private theorem sp_iteC {N o lE lT : Nat} {cnd : RAMCond numRegs}
    {E T : Nat → List (RAMInstr numRegs)}
    (hEl : (E (o + 1)).length = lE) (hTl : (T (o + lE + 2)).length = lT)
    (ho : o + (lE + 2 + lT) ≤ N)
    (hE : SmallP N (E (o + 1))) (hT : SmallP N (T (o + lE + 2))) :
    SmallP N (iteC cnd o E T) := by
  change SmallP N (.branch cnd (o + (E (o + 1)).length + 2) :: (E (o + 1) ++
    .jump (o + ((E (o + 1)).length + 2 + (T (o + (E (o + 1)).length + 2)).length)) ::
    T (o + (E (o + 1)).length + 2)))
  rw [hEl, hTl]
  refine ⟨by simp [SmallF]; omega, ?_⟩
  rw [smallP_append]
  exact ⟨hE, by simp [SmallF]; omega, hT⟩

private theorem sp_loopC {N o lB : Nat} {cnd : RAMCond numRegs}
    {B : Nat → List (RAMInstr numRegs)}
    (hBl : (B (o + 1)).length = lB) (ho : o + (lB + 2) ≤ N)
    (hB : SmallP N (B (o + 1))) : SmallP N (loopC cnd o B) := by
  unfold loopC
  rw [hBl]
  simp only [SmallP, SmallF, smallP_append, and_true]
  exact ⟨by omega, hB, by omega⟩

private theorem sp_navSteps (N : Nat) : ∀ π : List Bool, SmallP N (navSteps π)
  | [] => trivial
  | false :: π => by
      change SmallP N (navStep false ++ navSteps π)
      rw [smallP_append]
      exact ⟨by simp [navStep, SmallP, SmallF], sp_navSteps N π⟩
  | true :: π => by
      change SmallP N (navStep true ++ navSteps π)
      rw [smallP_append]
      exact ⟨by simp [navStep, SmallP, SmallF], sp_navSteps N π⟩

private theorem sp_navCode (N : Nat) (π : List Bool) : SmallP N (navCode π) :=
  ⟨trivial, sp_navSteps N π⟩

private theorem sp_rdBit (N : Nat) (rb rc : Fin numRegs) : SmallP N (rdBit rb rc) := by
  simp [rdBit, SmallP, SmallF]

private theorem sp_putBit {N o : Nat} (rb rk : Fin numRegs) (e : Bool)
    (ho : o + ((if e then 1 else 0) + 11) ≤ N) : SmallP N (putBit rb rk e o) := by
  cases e <;> { simp [putBit, iteC, SmallP, SmallF] at ho ⊢; omega }

private theorem sp_wrConst {N o : Nat} (lenR : Fin numRegs) (b : Bool) (ho : o + 12 ≤ N) :
    SmallP N (wrConst lenR b o) :=
  ⟨trivial, sp_putBit rC lenR false (by simpa using ho)⟩

private theorem sp_wrConstSeq {N : Nat} (lenR : Fin numRegs) :
    ∀ (bs : List Bool) (o : Nat), o + 12 * bs.length ≤ N → SmallP N (wrConstSeq lenR bs o)
  | [], _, _ => trivial
  | b :: bs, o, ho => by
      simp only [List.length_cons] at ho
      simp only [wrConstSeq, smallP_append]
      exact ⟨sp_wrConst lenR b (by omega), sp_wrConstSeq lenR bs (o + 12) (by omega)⟩

private theorem sp_nwSerCode {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} (S0 : NSerI w enc lenR t []) (src : Fin numRegs) (o : Nat)
    (h1 : 1 ≤ N) (hw : w ≤ N) (_ho : o + (5 + S0.len + 5) ≤ N)
    (hS : SmallP N (S0.code (o + 5))) :
    SmallP N (nwSerCode S0 src o) := by
  unfold nwSerCode
  simp only [smallP_append]
  refine ⟨?_, hS, by simp [nwSerPost, SmallP, SmallF]⟩
  simp only [nwSerPre, SmallP, SmallF, true_and, and_true]; omega

private theorem sp_nwTSerCode {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} (S0 : TSerI w enc lenR t []) (src : Fin numRegs) (o : Nat)
    (h1 : 1 ≤ N) (hw : w ≤ N) (_ho : o + (5 + S0.len + 5) ≤ N)
    (hS : SmallP N (S0.code (o + 5))) :
    SmallP N (nwTSerCode S0 src o) := by
  unfold nwTSerCode
  simp only [smallP_append]
  refine ⟨?_, hS, by simp [nwSerPost, SmallP, SmallF]⟩
  simp only [nwSerPre, SmallP, SmallF, true_and, and_true]; omega

private theorem sp_prefixedFlatSer_local {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (pre : List Bool) (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (o : Nat)
    (ho : o + (prefixedFlatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 pre t ht).len ≤ N) :
    SmallP N ((prefixedFlatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 pre t ht).code o) := by
  rw [prefixedFlatSer_len_eq] at ho
  change SmallP N (wrConstSeq regQ pre o ++
    (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 t ht []).code (o + 12 * pre.length))
  rw [smallP_append]
  refine ⟨sp_wrConstSeq regQ pre o (by omega), ?_⟩
  exact sp_flatSer regQ_ge13 t ht [] _ (by rw [flatSer_len_eq]; omega)

private theorem sp_copyBitsFromBlob {N : Nat} (lenR : Fin numRegs) :
    ∀ (k o : Nat), o + 19 * k ≤ N → SmallP N (copyBitsFromBlob lenR k o)
  | 0, _, _ => trivial
  | k + 1, o, ho => by
      simp only [copyBitsFromBlob, smallP_append]
      exact ⟨sp_rdBit N rN rSB, sp_putBit rC lenR false (by simpa using by omega),
        sp_copyBitsFromBlob lenR k (o + 19) (by omega)⟩

private theorem sp_wireByte66Step {N : Nat} (lenR : Fin numRegs) (o : Nat)
    (ho : o + 255 ≤ N) : SmallP N (wireByte66Step lenR o) := by
  unfold wireByte66Step
  simp only [smallP_append]
  refine ⟨⟨by simp [blobLen, SmallP, SmallF], by simp [SmallP, SmallF]⟩, ?_,
    by simp [SmallP, SmallF]⟩
  refine sp_iteC (lE := 96) (lT := 153)
    (by simp [wrConstSeq_length]) (by simp [copyBitsFromBlob_length]) (by omega)
    (sp_wrConstSeq lenR (List.replicate 8 false) _ (by simp; omega)) ?_
  exact ⟨by simp [SmallF], sp_copyBitsFromBlob lenR 8 _ (by omega)⟩

private theorem sp_wireBytesVec66SerCode {N : Nat} (h66 : 66 ≤ N)
    (π : List Bool) (lenR : Fin numRegs) (o : Nat)
    (ho : o + ((navCode π).length + 261) ≤ N) :
    SmallP N (wireBytesVec66SerCode π lenR o) := by
  unfold wireBytesVec66SerCode
  simp only [smallP_append]
  refine ⟨sp_navCode N π, ⟨trivial, trivial, Nat.zero_le N, h66, trivial⟩, ?_⟩
  exact sp_loopC (cnd := .eq rI rZ) (o := o + (navCode π).length + 4) (B := wireByte66Step lenR)
    (lB := 255) (wireByte66Step_length lenR _) (by linarith) (sp_wireByte66Step lenR _ (by linarith))

private theorem sp_wireOtccaChalSerCode {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (h66 : 66 ≤ N) (hwN : w ≤ N) (g₀ : OTCCATag) (o : Nat)
    (ho : o + wireOtccaChalSerLen ℓ Pt w g₀ ≤ N) :
    SmallP N (wireOtccaChalSerCode ℓ Pt w g₀ o) := by
  have hnav : (navCode ([false] : List Bool)).length = 2 := rfl
  cases g₀ with
  | enc =>
      unfold wireOtccaChalSerCode
      unfold wireOtccaChalSerLen at ho
      dsimp only [List.length_cons, List.length_nil] at ho ⊢
      erw [flatSer_len_eq] at ho
      simp only [smallP_append]
      refine ⟨by simp only [nwSerPre, SmallP, SmallF, and_true, true_and]; omega,
        sp_wrConstSeq regQ [true, false] (o + 5) (by dsimp only [List.length_cons, List.length_nil]; omega),
        sp_wireBytesVec66SerCode h66 [false] regQ _ (by rw [hnav]; omega),
        sp_flatSer regQ_ge13 (.prod wireSignalHdrT PlainT) rfl [true] _
          (by erw [flatSer_len_eq]; omega),
        by simp only [nwSerPost, SmallP, SmallF, and_self]⟩
  | dec =>
      unfold wireOtccaChalSerCode
      unfold wireOtccaChalSerLen at ho
      dsimp only [List.length_cons, List.length_nil] at ho ⊢
      erw [flatSer_len_eq] at ho
      simp only [smallP_append]
      refine ⟨by simp only [nwSerPre, SmallP, SmallF, and_true, true_and]; omega,
        sp_wrConstSeq regQ [true, true] (o + 5) (by dsimp only [List.length_cons, List.length_nil]; omega),
        sp_wireBytesVec66SerCode h66 [false] regQ _ (by rw [hnav]; omega),
        sp_flatSer regQ_ge13 (.prod (B 32) U64) rfl [true] _
          (by erw [flatSer_len_eq]; omega),
        by simp only [nwSerPost, SmallP, SmallF, and_self]⟩

private theorem primW_fsCovPrimCode {ℓ w n N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hcap : ∀ sOp, fsPrimAnsCap ℓ n sOp ≤ N) (pre : List Bool)
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true }) :
    Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.PrimW N
      (fsCovPrimCode ℓ Pt w hw0 n pre o).1 (fsCovPrimCode ℓ Pt w hw0 n pre o).2.1 1 := by
  rcases o with ⟨p | (⟨⟩ | symOp), h⟩
  · exact nomatch h
  · dsimp only [fsCovPrimCode]
    exact primW_codeQueryN
      (fun o' ho' => ⟨nwSerCode_length _ regX o',
        sp_nwSerCode _ regX o' (by omega) hwN ho' (by
          dsimp only [sessDomSer] at ho' ⊢
          exact sp_prefixedFlatSer_local _ _ _ (o' + 5) (by omega))⟩)
      (fun _ ho' => sp_pqLenGuardBlk (hcap .ptEnc) ho')
      (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o',
        sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩)
  · dsimp only [fsCovPrimCode]
    exact primW_codeQueryN
      (fun o' ho' => ⟨nwSerCode_length _ regX o',
        sp_nwSerCode _ regX o' (by omega) hwN ho' (by
          dsimp only [sessDomSer] at ho' ⊢
          exact sp_prefixedFlatSer_local _ _ _ (o' + 5) (by omega))⟩)
      (fun _ ho' => sp_pqLenGuardBlk (hcap (.sym symOp)) ho')
      (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o',
        sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩)

private theorem fs_hWidth_caps {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    fsFB ℓ n ≤ 2 ^ 192 ∧
    fsHB ℓ n ≤ 2 ^ 192 ∧
    (∀ sOp, fsPrimAnsCap ℓ n sOp ≤ 2 ^ 192) ∧
    (∀ g₀, fsSlotAnsCap ℓ g₀ ≤ 2 ^ 192) ∧
    (∀ g₀, fsPubAnsCap ℓ q g₀ ≤ 2 ^ 192) ∧
    (∀ g₀, fsWireAnsCap ℓ n g₀ ≤ 2 ^ 192) ∧
    fsQ q < 2 ^ 192 ∧
    (maxForwardJumps + 1) * fsQ q < 2 ^ 192 := by
  have hw2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have h48 := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have h1024 : 1 ≤ 1024 * w := by have := hWin.1; omega
  have hSlotLt : sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h1024) h48
  have hSlot192 : sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ≤ 2 ^ 192 :=
    (lt_of_lt_of_le hSlotLt hw2).le
  have hTlt : 2 * sessionRAMTimeMax ℓ qep q n < 2 ^ w := lt_two_pow_of_ramWidthOK hW
  have hfsQ_le : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hrcb_mono : ratchetCostBudgetN (fsQ q) 0 ≤ ratchetCostBudgetN (q + 2) (qep + 1) :=
    ratchetCostBudgetN_mono hfsQ_le (Nat.zero_le _)
  have hrcb_time : ratchetCostBudget (fsQ q) 0 ≤ sessionRAMTimeMax ℓ qep q n := by
    have h1 : ratchetCostBudget (fsQ q) 0 = ratchetCostBudgetN (fsQ q) 0 := rfl
    have hK : ramTimeK = 65536 := rfl
    rw [h1]
    simp only [sessionRAMTimeMax, ramTime, hK]
    omega
  have hbits0 : bits 0 = 1 := rfl
  have hmfj : maxForwardJumps = 25000 := rfl
  have hpubCr_le : 2 ^ 25 * (fsQ q + 1) ≤ ratchetCostBudget (fsQ q) 0 := by
    unfold ratchetCostBudget
    rw [hbits0, hmfj]
    have hsq : fsQ q + 1 ≤ (fsQ q + 1) ^ 2 := by nlinarith
    nlinarith
  have hrcb_lt : ratchetCostBudget (fsQ q) 0 < 2 ^ w := by omega
  have hrcb_192 : ratchetCostBudget (fsQ q) 0 ≤ 2 ^ 192 := (lt_of_lt_of_le hrcb_lt hw2).le
  have hfq_lt : fsQ q < 2 ^ 192 := by
    have : fsQ q < ratchetCostBudget (fsQ q) 0 := by omega
    omega
  have hfuel_lt : (maxForwardJumps + 1) * fsQ q < 2 ^ 192 := by
    rw [hmfj]
    have : 25001 * fsQ q < 2 ^ 25 * (fsQ q + 1) := by nlinarith
    omega
  refine ⟨by dsimp only [fsFB]; omega, by dsimp only [fsHB, fsFB]; omega,
    fun sOp => ?_, fun g₀ => ?_, fun g₀ => ?_, fun g₀ => ?_, hfq_lt, hfuel_lt⟩
  · rcases sOp with symOp | _ | _ | _ | _ | _ | _
    · cases symOp <;> (dsimp only [fsPrimAnsCap]; omega)
    all_goals (dsimp only [fsPrimAnsCap]; omega)
  · cases g₀ <;> (dsimp only [fsSlotAnsCap]; omega)
  · cases g₀ <;> (dsimp only [fsPubAnsCap]; omega)
  · cases g₀ <;> (dsimp only [fsWireAnsCap]; omega)

private structure FsQCTightCaps {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (U : I.Tag → Bool) (qc : QueryCode I) : Prop where
  qW : QueryW (2 ^ 192) (clampQueryCode U qc)
  qL : QueryLBy (fun _ => 1100) (clampQueryCode U qc)
  qR : QueryR 32 (clampQueryCode U qc)

private theorem fsaeadPubQC_tightCaps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    FsQCTightCaps fsSmallAdvTag (fsaeadPubQC ℓ Pt C encT w hw0 n q) := by
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  have hcap58 : 2 ^ 58 - 1 ≤ 2 ^ 192 := by norm_num
  obtain ⟨_, _, hPrim, _, hPub, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  refine ⟨⟨fun g => ?_⟩, fsaeadPubQC_clamp_queryLBy C encT hw0, ⟨fun g => ?_⟩⟩
  · dsimp only [clampQueryCode]
    split_ifs with hs
    · rcases g with (o | (s | g₀)) | _
      · exact primW_fsCovPrimCode hw0 hwN h512 hPtN hℓN hPrim [false] o
      · exact nomatch s.2
      · dsimp only [fsaeadPubQC]
        exact primW_codeQueryN
          (fun o' ho' => ⟨nwSerCode_length _ regX o',
            sp_nwSerCode _ regX o' (by norm_num) hwN ho' (by
              cases g₀ <;>
                (dsimp only [fsaeadPubChalSer] at ho' ⊢
                 exact sp_prefixedFlatSer_local _ _ _ (o' + 5) (by omega)))⟩)
          (fun _ ho' => sp_pqLenGuardBlk (hPub g₀) ho')
          (fun o' ho' => ⟨sLayPtDesCodeCap_length w hw0 (2 ^ 58 - 1) _ _ o',
            sp_sLayPtDesCodeCap hw0 hwN h512 hPtN hℓN hcap58 _ _ o' ho'⟩)
      · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
    · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
  · rcases g with (o | (s | g₀)) | r
    · show 1 + 2 ≤ 32; omega
    · exact nomatch s.2
    · show 1 + 2 ≤ 32; omega
    · show 1 + 2 ≤ 32; omega

private theorem slotOtccaQC_tightCaps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    FsQCTightCaps fsSmallAdvTag (slotOtccaQC ℓ Pt C encT w hw0 n) := by
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  obtain ⟨_, _, hPrim, hSlot, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  refine ⟨⟨fun g => ?_⟩, slotOtccaQC_clamp_queryLBy C encT hw0, ⟨fun g => ?_⟩⟩
  · dsimp only [clampQueryCode]
    split_ifs with hs
    · rcases g with (o | (s | g₀)) | _
      · exact primW_fsCovPrimCode hw0 hwN h512 hPtN hℓN hPrim [false] o
      · exact nomatch s.2
      · dsimp only [slotOtccaQC]
        exact primW_codeQueryN
          (fun o' ho' => ⟨nwSerCode_length _ regX o',
            sp_nwSerCode _ regX o' (by norm_num) hwN ho' (by
              cases g₀ <;>
                (dsimp only [slotOtccaChalSer] at ho' ⊢
                 exact sp_prefixedFlatSer_local _ _ _ (o' + 5) (by omega)))⟩)
          (fun _ ho' => sp_pqLenGuardBlk (hSlot g₀) ho')
          (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o',
            sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩)
      · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
    · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
  · rcases g with (o | (s | g₀)) | r
    · show 1 + 2 ≤ 32; omega
    · exact nomatch s.2
    · show 1 + 2 ≤ 32; omega
    · show 1 + 2 ≤ 32; omega

private theorem saltPrfQC_tightCaps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    FsQCTightCaps fsSmallAdvTag (saltPrfQC ℓ Pt C encT w hw0 n) := by
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  have h2048 : (2048 : ℕ) ≤ 2 ^ 192 := by norm_num
  obtain ⟨_, _, hPrim, _, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  refine ⟨⟨fun g => ?_⟩, saltPrfQC_clamp_queryLBy C encT hw0, ⟨fun g => ?_⟩⟩
  · dsimp only [clampQueryCode]
    split_ifs with hs
    · rcases g with (o | (s | g₀)) | _
      · exact primW_fsCovPrimCode hw0 hwN h512 hPtN hℓN hPrim [false] o
      · exact nomatch s.2
      · dsimp only [saltPrfQC]
        exact primW_codeQueryN
          (fun o' ho' => ⟨nwSerCode_length _ regX o',
            sp_nwSerCode _ regX o' (by norm_num) hwN ho' (by
              dsimp only [saltPrfChalSer] at ho' ⊢
              exact sp_prefixedFlatSer_local _ _ _ (o' + 5) (by omega))⟩)
          (fun _ ho' => sp_pqLenGuardBlk h2048 ho')
          (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o',
            sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩)
      · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
    · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
  · rcases g with (o | (s | g₀)) | r
    · show 1 + 2 ≤ 32; omega
    · exact nomatch s.2
    · show 1 + 2 ≤ 32; omega
    · show 1 + 2 ≤ 32; omega

private theorem wireOtccaQC_tightCaps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    FsQCTightCaps fsSmallAdvTag (wireOtccaQC ℓ Pt C encT w hw0 n) := by
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have h66 : (66 : ℕ) ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  obtain ⟨_, _, hPrim, _, _, hWire, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  refine ⟨⟨fun g => ?_⟩, wireOtccaQC_clamp_queryLBy C encT hw0, ⟨fun g => ?_⟩⟩
  · dsimp only [clampQueryCode]
    split_ifs with hs
    · rcases g with (o | (s | g₀)) | _
      · exact primW_fsCovPrimCode hw0 hwN h512 hPtN hℓN hPrim [false] o
      · exact nomatch s.2
      · dsimp only [wireOtccaQC]
        exact primW_codeQueryN
          (fun o' ho' => ⟨wireOtccaChalSerCode_length ℓ Pt w g₀ o',
            sp_wireOtccaChalSerCode h66 hwN g₀ o' ho'⟩)
          (fun _ ho' => sp_pqLenGuardBlk (hWire g₀) ho')
          (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o',
            sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩)
      · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
    · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
  · rcases g with (o | (s | g₀)) | r
    · show 1 + 2 ≤ 32; omega
    · exact nomatch s.2
    · show 1 + 2 ≤ 32; omega
    · show 1 + 2 ≤ 32; omega

private theorem fsCoinQC_tightCaps {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    FsQCTightCaps fsSmallCoinTag (fsCoinQC ℓ Pt C encT w hw0 n) := by
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  obtain ⟨_, _, hPrim, _, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  refine ⟨⟨fun g => ?_⟩, fsCoinQC_clamp_queryLBy C encT hw0, ⟨fun g => ?_⟩⟩
  · dsimp only [clampQueryCode]
    split_ifs with hs
    · rcases g with (o | (s | g₀)) | _
      · exact primW_fsCovPrimCode hw0 hwN h512 hPtN hℓN hPrim [] o
      · exact nomatch s.2
      · exact nomatch g₀
      · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
    · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
  · rcases g with (o | (s | g₀)) | r
    · show 1 + 2 ≤ 32; omega
    · exact nomatch s.2
    · exact nomatch g₀
    · show 1 + 2 ≤ 32; omega

private theorem sp_tserPrefixed {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (A : TSerI w enc lenR t π) (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (o : Nat) (ho : o + (tserPrefixed h13 pre A).len ≤ N) :
    SmallP N ((tserPrefixed h13 pre A).code o) := by
  simp only [tserPrefixed] at ho ⊢
  rw [smallP_append]
  exact ⟨sp_wrConstSeq lenR pre o (by omega), hA _ (by omega)⟩

private theorem sp_tserProd {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [false])) (B : TSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : Nat) (ho : o + (tserProd h13 A B).len ≤ N) :
    SmallP N ((tserProd h13 A B).code o) := by
  simp only [tserProd] at ho ⊢
  rw [smallP_append]
  exact ⟨hA o (by omega), hB (o + A.len) (by omega)⟩

private theorem sp_tserOpt {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : TSerI w enc lenR t (π ++ [false]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (o : Nat) (ho : o + (tserOpt h13 A).len ≤ N) :
    SmallP N ((tserOpt h13 A).code o) := by
  simp only [tserOpt] at ho ⊢
  rw [smallP_append]
  refine ⟨sp_navCode N π, ?_⟩
  refine sp_iteC (lE := 12 + A.len) (lT := 12)
    (by simp [wrConst_length, A.code_length]) (wrConst_length _ _ _) (by omega) ?_
    (sp_wrConst lenR false (by omega))
  rw [smallP_append]
  exact ⟨sp_wrConst lenR true (by omega), hA _ (by omega)⟩

private theorem sp_tserList {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (A : NSerI w enc regQ t [false])
    (hA_noRI : ∀ o, (A.code o).all (noWriteReg rI) = true)
    (π : List Bool) (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (o : Nat) (ho : o + (tserList A hA_noRI π).len ≤ N) :
    SmallP N ((tserList A hA_noRI π).code o) := by
  simp only [tserList] at ho ⊢
  simp only [smallP_append]
  refine ⟨sp_navCode N π, by simp [tserListPre, SmallP, SmallF], ?_,
    sp_wrConst regQ false (by omega)⟩
  refine sp_loopC (lB := 12 + A.len + 3)
    (by simp [tserListStep, wrConst_length, A.code_length]; omega) (by omega) ?_
  unfold tserListStep
  simp only [smallP_append]
  exact ⟨sp_wrConst regQ true (by omega), hA _ (by omega), by simp [SmallP, SmallF]⟩

private theorem sp_tserUntaggedSum {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : TSerI w enc lenR t (π ++ [true])) (B : TSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : Nat) (ho : o + (tserUntaggedSum h13 A B).len ≤ N) :
    SmallP N ((tserUntaggedSum h13 A B).code o) := by
  simp only [tserUntaggedSum] at ho ⊢
  rw [smallP_append]
  refine ⟨sp_navCode N π, trivial, ?_⟩
  exact sp_iteC (lE := B.len) (lT := A.len) (B.code_length _) (A.code_length _) (by omega)
    (hB _ (by omega)) (hA _ (by omega))

private theorem sp_flatNSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool) (o : Nat)
    (ho : o + (flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π).len ≤ N) :
    SmallP N ((flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π).code o) :=
  sp_flatSer regQ_ge13 t ht π o ho

private theorem sp_fsRecvStTSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool)
    (o : Nat) (ho : o + (fsRecvStTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((fsRecvStTSer (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  sp_tserProd regQ_ge13 _ _
    (sp_flatNSer BV256 rfl _)
    (sp_tserProd regQ_ge13 _ _
      (sp_flatNSer .nat rfl _)
      (sp_tserList _ _ _ (sp_flatNSer (.prod .nat BV256) rfl [false])))
    o ho

private theorem sp_fsCrOptTSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool)
    (o : Nat) (ho : o + (fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  sp_tserOpt regQ_ge13 _
    (sp_tserProd regQ_ge13 _ _ (sp_flatNSer fsSendStT rfl _) (sp_fsRecvStTSer _)) o ho

private theorem sp_slotRTSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (o : Nat) (ho : o + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).len ≤ N) :
    SmallP N ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).code o) :=
  sp_tserUntaggedSum regQ_ge13 _ _
    (sp_flatNSer (.opt wireSaltCtT) rfl [true])
    (sp_flatNSer (.opt PlainT) rfl [true]) o ho

private theorem sp_fsPubRTSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool)
    (o : Nat) (ho : o + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  sp_tserUntaggedSum regQ_ge13 _ _
    (sp_flatNSer (.opt lctT) rfl _)
    (sp_tserUntaggedSum regQ_ge13 _ _
      (sp_flatNSer (.opt fsSendStT) rfl _)
      (sp_tserUntaggedSum regQ_ge13 _ _
        (sp_fsCrOptTSer _)
        (sp_flatNSer (.opt (fsRrT (.prod lpubT PlainT))) rfl _)))
    o ho

private theorem sp_fsRatchetRTSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool)
    (o : Nat) (ho : o + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  sp_tserUntaggedSum regQ_ge13 _ _
    (sp_flatNSer (.opt lctT) rfl _)
    (sp_tserUntaggedSum regQ_ge13 _ _
      (sp_flatNSer (.opt fsSendStT) rfl _)
      (sp_tserUntaggedSum regQ_ge13 _ _
        (sp_fsCrOptTSer _)
        (sp_flatNSer (.opt (fsRrT PlainT)) rfl _)))
    o ho

private theorem sp_fsRatchetPreBitTSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (o : Nat) (ho : o + (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).len ≤ N) :
    SmallP N ((fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).code o) :=
  sp_tserUntaggedSum regQ_ge13 _ _
    (sp_tserPrefixed regQ_ge13 [false] _ (sp_fsRatchetRTSer [true]))
    (sp_tserPrefixed regQ_ge13 [true] _ (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl [true])) o ho

private theorem sp_assocSumCode_local {N o : Nat} (h1 : 1 ≤ N) (ho : o + 26 ≤ N) :
    SmallP N (assocSumCode o) := by
  unfold assocSumCode
  rw [smallP_append]
  refine ⟨⟨h1, Nat.zero_le N, trivial, trivial⟩, ?_⟩
  refine sp_iteC (lE := 5) (lT := 16) rfl
    (by simp only [assocSumInlArm, assocSumInlInrArm, iteC, List.length_append, List.length_cons,
      List.length_nil])
    (by omega) (by simp only [assocSumInrArm, SmallP, SmallF, and_self]) ?_
  unfold assocSumInlArm
  rw [smallP_append]
  refine ⟨by simp only [SmallP, SmallF, and_self], ?_⟩
  exact sp_iteC (E := fun _ => assocSumInlInrArm) (T := fun _ => ([] : List (RAMInstr numRegs)))
    (lE := 11) (lT := 0) rfl rfl (by omega)
    (by simp only [assocSumInlInrArm, SmallP, SmallF, and_self]) trivial

private theorem sp_assoc6Code_local {N o : Nat} (h1 : 1 ≤ N) (ho : o + 104 ≤ N) :
    SmallP N (assoc6Code o) := by
  unfold assoc6Code
  simp only [smallP_append]
  exact ⟨sp_assocSumCode_local h1 (by omega), sp_assocSumCode_local h1 (by omega),
    sp_assocSumCode_local h1 (by omega), sp_assocSumCode_local h1 (by omega)⟩

private theorem sp_phaseDesAssoc6Code {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (t0 t1 t2 t3 t4 t5 : Ty (atomicSig ℓ Pt))
    (hnt : (sumL6 t0 t1 t2 t3 t4 t5).NoTbl)
    (o : Nat) (ho : o + phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 t0 t1 t2 t3 t4 t5 hnt ≤ N) :
    SmallP N (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw0 t0 t1 t2 t3 t4 t5 hnt o) := by
  unfold phaseDesAssoc6Code
  simp only [phaseDesAssoc6Len] at ho
  simp only [smallP_append]
  exact ⟨by simp [desPrologue, SmallP, SmallF]; omega,
    by simp [SmallP, SmallF],
    sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ hnt (o + 4) (by omega),
    sp_assoc6Code_local (by omega) (by omega)⟩

private theorem dynOneStage_des_cases {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (qDes : Nat → List (RAMInstr numRegs)) (qDesLen : Nat)
    (hqD : ∀ o, (qDes o).length = qDesLen)
    (rSer : TSerI w (aEnc ℓ Pt) regQ (slotOtccaCodec ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R [])
    (t : Ty (atomicSig ℓ Pt)) :
    let cc := dynOneStageGameCodecCode w hw0 qDes qDesLen hqD rSer tD tS
    (t = .unit ∧ cc.des t = phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial ∧
      cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial) ∨
    (t = .bool ∧ cc.des t = phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ∧
      cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial) ∨
    (t = dynInTy .unit ∧
      cc.des t = phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ ∧
      cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit)
        ⟨⟨trivial, trivial⟩, trivial⟩) ∨
    (cc.des t = qDes ∧ cc.desLen t = qDesLen) := by
  intro cc
  cases t with
  | unit => exact Or.inl ⟨rfl, rfl, rfl⟩
  | bool => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | prod a b =>
      cases a with
      | prod a1 a2 =>
          cases a1 with
          | base s1 =>
              cases s1 with
              | idKey =>
                  cases a2 with
                  | base s2 =>
                      cases s2 with
                      | idKey =>
                          cases b with
                          | unit => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
                          | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
                      | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
                  | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
              | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

private theorem dynFsPubCC_small {ℓ w n q N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFsPubCC ℓ Pt w hw0 n q) N := by
  refine ⟨fun t o ho => ?_, fun t o ho => ?_⟩
  · rcases dynOneStage_des_cases hw0 _ _ _ _ t with
        ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨hd, hl⟩
    · dsimp only [dynFsPubCC] at hd hl ho ⊢; rw [hd]; rw [hl] at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
    · dsimp only [dynFsPubCC] at hd hl ho ⊢; rw [hd]; rw [hl] at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
    · dsimp only [dynFsPubCC] at hd hl ho ⊢; rw [hd]; rw [hl] at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
    · dsimp only [dynFsPubCC] at hd hl ho ⊢; rw [hd]; rw [hl] at ho
      exact sp_phaseDesAssoc6Code hw0 hwN h512 hPtN hℓN _ _ _ _ _ _ _ o ho
  · cases t with
    | unit =>
        dsimp only [dynFsPubCC, dynOneStageGameCodecCode, ofNSerI] at ho ⊢
        exact sp_nwTSerCode _ regX o (by omega) hwN ho
          (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl [] (o + 5) (by omega))
    | bool =>
        dsimp only [dynFsPubCC, dynOneStageGameCodecCode, ofNSerI] at ho ⊢
        exact sp_nwTSerCode _ regX o (by omega) hwN ho
          (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .bool rfl [] (o + 5) (by omega))
    | _ =>
        dsimp only [dynFsPubCC, dynOneStageGameCodecCode] at ho ⊢
        exact sp_nwTSerCode _ regX o (by omega) hwN ho (sp_fsPubRTSer [] (o + 5) (by omega))

private theorem dynFsSlotCC_small {ℓ w n q N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFsSlotCC ℓ Pt w hw0 n q) N := by
  refine ⟨fun t o ho => ?_, fun t o ho => ?_⟩
  · rcases dynOneStage_des_cases hw0 _ _ _ _ t with
        ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨hd, hl⟩
    · dsimp only [dynFsSlotCC] at hd hl ho ⊢; rw [hd]; rw [hl] at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
    · dsimp only [dynFsSlotCC] at hd hl ho ⊢; rw [hd]; rw [hl] at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
    · dsimp only [dynFsSlotCC] at hd hl ho ⊢; rw [hd]; rw [hl] at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
    · dsimp only [dynFsSlotCC] at hd hl ho ⊢; rw [hd]; rw [hl] at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (slotOtccaCodec ℓ Pt).Q _ o ho
  · cases t with
    | unit =>
        dsimp only [dynFsSlotCC, dynOneStageGameCodecCode, ofNSerI] at ho ⊢
        exact sp_nwTSerCode _ regX o (by omega) hwN ho
          (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl [] (o + 5) (by omega))
    | bool =>
        dsimp only [dynFsSlotCC, dynOneStageGameCodecCode, ofNSerI] at ho ⊢
        exact sp_nwTSerCode _ regX o (by omega) hwN ho
          (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .bool rfl [] (o + 5) (by omega))
    | _ =>
        dsimp only [dynFsSlotCC, dynOneStageGameCodecCode] at ho ⊢
        exact sp_nwTSerCode _ regX o (by omega) hwN ho (sp_slotRTSer (o + 5) (by omega))

private theorem dynFsPubCC_desLen_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynFsPubCC ℓ Pt w hw0 n q).desLen t ≤ 3600 := by
  rcases dynOneStage_des_cases hw0 _ _ _ _ t with
      ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, hl⟩
  · dsimp only [dynFsPubCC] at hl ⊢; rw [hl]
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  · dsimp only [dynFsPubCC] at hl ⊢; rw [hl]
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  · dsimp only [dynFsPubCC] at hl ⊢; rw [hl]
    unfold phaseDesLen; erw [sLayPtDesLen_eq]
    try unfold dynInTy IdsT IdKey
    dsimp only [sLayPtPlainLen, aSortDesLen]; omega
  · dsimp only [dynFsPubCC] at hl ⊢; rw [hl]
    unfold phaseDesAssoc6Len; erw [sLayPtDesLen_eq]
    try unfold sumL6 fig8HdrT PtT lpubT lctT wireSaltCtT wireSignalHdrT PlainT BV256 B U64 U32
    dsimp only [sLayPtPlainLen, aSortDesLen]; omega

private theorem dynFsSlotCC_desLen_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynFsSlotCC ℓ Pt w hw0 n q).desLen t ≤ 3600 := by
  rcases dynOneStage_des_cases hw0 _ _ _ _ t with
      ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, hl⟩
  · dsimp only [dynFsSlotCC] at hl ⊢; rw [hl]
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  · dsimp only [dynFsSlotCC] at hl ⊢; rw [hl]
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  · dsimp only [dynFsSlotCC] at hl ⊢; rw [hl]
    unfold phaseDesLen; erw [sLayPtDesLen_eq]
    try unfold dynInTy IdsT IdKey
    dsimp only [sLayPtPlainLen, aSortDesLen]; omega
  · dsimp only [dynFsSlotCC] at hl ⊢; rw [hl]
    unfold phaseDesLen; erw [sLayPtDesLen_eq]
    dsimp only [sLayPtPlainLen, aSortDesLen]; omega

@[simp] private theorem flatNSer_len {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool) :
    (flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π).len = flatSerLen t π :=
  flatSer_len_eq regQ_ge13 t ht π

private theorem fsCrOptTSer_ttt_len_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] :
    (fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w ((([] ++ [true]) ++ [true]) ++ [true])).len ≤ 400 := by
  dsimp only [fsCrOptTSer, fsRecvStTSer, tserOpt, tserProd, tserList]
  erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]
  try unfold fsSendStT BV256 B U64 U32
  simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.cons_append, List.nil_append]
  omega

private theorem fsPubRTSer_len_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] :
    (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).len ≤ 1900 := by
  have hCr := fsCrOptTSer_ttt_len_le (ℓ := ℓ) (Pt := Pt) (w := w)
  simp only [List.cons_append, List.nil_append] at hCr
  have h1 := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) (.opt lctT) rfl ([] ++ [true])
  have h2 := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) (.opt fsSendStT) rfl (([] ++ [true]) ++ [true])
  have h3 := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) (.opt (fsRrT (.prod lpubT PlainT))) rfl
    ((([] ++ [true]) ++ [true]) ++ [true])
  dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI]
  rw [h1, h2, h3]
  try unfold fsRrT lpubT PlainT fsSendStT BV256 B lctT wireSaltCtT wireSignalHdrT U64 U32
  simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.cons_append, List.nil_append]
  omega

private theorem slotRTSer_len_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] :
    (slotRTSer (ℓ := ℓ) (Pt := Pt) w).len ≤ 1900 := by
  dsimp only [slotRTSer, tserUntaggedSum, ofNSerI]
  erw [flatNSer_len]; erw [flatNSer_len]
  try unfold wireSaltCtT wireSignalHdrT PlainT BV256 B U64 U32
  simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.cons_append, List.nil_append]
  omega

private theorem fsRatchetRTSer_len_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool)
    (hπ : π.length ≤ 1) :
    (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ 1900 := by
  rcases π with _ | ⟨b, _ | _⟩
  · dsimp only [fsRatchetRTSer, fsCrOptTSer, fsRecvStTSer, tserUntaggedSum, ofNSerI, tserOpt,
      tserProd, tserList]
    erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]
    try unfold fsRrT PlainT fsSendStT BV256 B lctT wireSaltCtT wireSignalHdrT U64 U32
    simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.cons_append, List.nil_append]
    omega
  · cases b <;>
      (dsimp only [fsRatchetRTSer, fsCrOptTSer, fsRecvStTSer, tserUntaggedSum, ofNSerI, tserOpt,
         tserProd, tserList]
       erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]; erw [flatNSer_len]
       try unfold fsRrT PlainT fsSendStT BV256 B lctT wireSaltCtT wireSignalHdrT U64 U32
       simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.cons_append, List.nil_append]
       omega)
  · simp only [List.length_cons] at hπ; omega

private theorem dynFsPubCC_serLen_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynFsPubCC ℓ Pt w hw0 n q).serLen t ≤ 2000 := by
  cases t with
  | unit =>
      dsimp only [dynFsPubCC, dynOneStageGameCodecCode, ofNSerI, flatNSer]
      erw [flatSer_len_eq]; dsimp only [flatSerLen]; omega
  | bool =>
      dsimp only [dynFsPubCC, dynOneStageGameCodecCode, ofNSerI, flatNSer]
      erw [flatSer_len_eq]; dsimp only [flatSerLen, navLen, navStepsLen]; omega
  | _ =>
      have := fsPubRTSer_len_le (ℓ := ℓ) (Pt := Pt) (w := w)
      dsimp only [dynFsPubCC, dynOneStageGameCodecCode]; omega

private theorem dynFsSlotCC_serLen_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynFsSlotCC ℓ Pt w hw0 n q).serLen t ≤ 2000 := by
  cases t with
  | unit =>
      dsimp only [dynFsSlotCC, dynOneStageGameCodecCode, ofNSerI, flatNSer]
      erw [flatSer_len_eq]; dsimp only [flatSerLen]; omega
  | bool =>
      dsimp only [dynFsSlotCC, dynOneStageGameCodecCode, ofNSerI, flatNSer]
      erw [flatSer_len_eq]; dsimp only [flatSerLen, navLen, navStepsLen]; omega
  | _ =>
      have := slotRTSer_len_le (ℓ := ℓ) (Pt := Pt) (w := w)
      dsimp only [dynFsSlotCC, dynOneStageGameCodecCode]; omega

private theorem sp_cdLoadCode {N dst : Nat} (hdst : dst ≤ N) : SmallP N (cdLoadCode dst) := by
  unfold cdLoadCode; rw [smallP_append]; exact ⟨by simp [SmallP, SmallF], sp_finLoad hdst⟩

private theorem sp_store3Code {N FB : Nat} (hFB : FB ≤ N) (h1 : 1 ≤ N)
    (rA rB rC' : Fin numRegs) : SmallP N (store3Code FB rA rB rC') := by
  simp only [store3Code, SmallP, SmallF, true_and, and_true]; exact ⟨hFB, h1⟩

private theorem sp_splitCode {N : Nat} (h1 : 1 ≤ N) (src : Fin numRegs) :
    SmallP N (splitCode src) :=
  ⟨h1, trivial, trivial, trivial, trivial⟩

private theorem sp_resGlue {N FB : Nat} (hFB : FB ≤ N) (h1 : 1 ≤ N) : SmallP N (resGlue FB) :=
  smallP_append.mpr ⟨sp_splitCode h1 regSt, sp_store3Code hFB h1 regC regT regX⟩

private theorem sp_finGlue {N FB : Nat} (hFB : FB ≤ N) (h1 : 1 ≤ N) : SmallP N (finGlue FB) :=
  smallP_append.mpr ⟨sp_splitCode h1 regX, sp_store3Code hFB h1 regSt regT regC⟩

private theorem sp_preLoadCode {N dst : Nat} (hdst : dst ≤ N) (h1 : 1 ≤ N) :
    SmallP N (preLoadCode dst) := by
  simp only [preLoadCode, SmallP, SmallF, true_and, and_true]; exact ⟨hdst, h1⟩

private theorem prePCN_caps {S : Sig} {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S}
    (hc : CodecSmall cc N) {FB dst room xMax lB : Nat} {Qt Rt Ct : Ty S}
    (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Qt + 5 + lB + 15 + 2 + cc.serLen (.sum Rt Ct) ≤ N) :
    PCCaps N (cc.desLen Qt + cc.serLen (.sum Rt Ct) + 22)
      (prePCN cc FB dst room xMax lB Qt Rt Ct) := by
  have hpre : SmallP N (prePCN cc FB dst room xMax lB Qt Rt Ct).pre :=
    smallP_append.mpr ⟨hc.1 Qt 0 (by omega), sp_stStore hFB (by omega)⟩
  have hsuf : SmallP N (prePCN cc FB dst room xMax lB Qt Rt Ct).suf :=
    smallP_append.mpr ⟨sp_preLoadCode hdst (by omega),
      smallP_append.mpr ⟨sp_serPre, hc.2 (.sum Rt Ct) _ (by omega)⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [prePCN, List.length_append, cc.des_length, cc.ser_length, stStoreCode,
      preLoadCode, serPreCode, List.length_cons, List.length_nil]; omega
  · simp only [prePCN, List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem cdPCN_caps {S : Sig} {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S}
    (hc : CodecSmall cc N) {FB dst room xMax lB : Nat} {Bt Ot : Ty S}
    (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Bt + 5 + lB + 4 + 2 + cc.serLen Ot ≤ N) :
    PCCaps N (cc.desLen Bt + cc.serLen Ot + 11) (cdPCN cc FB dst room xMax lB Bt Ot) := by
  have hpre : SmallP N (cdPCN cc FB dst room xMax lB Bt Ot).pre :=
    smallP_append.mpr ⟨hc.1 Bt 0 (by omega), sp_stStore hFB (by omega)⟩
  have hsuf : SmallP N (cdPCN cc FB dst room xMax lB Bt Ot).suf :=
    smallP_append.mpr ⟨sp_cdLoadCode hdst,
      smallP_append.mpr ⟨sp_serPre, hc.2 Ot _ (by omega)⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [cdPCN, List.length_append, cc.des_length, cc.ser_length, stStoreCode, cdLoadCode,
      finLoadCode, serPreCode, List.length_cons, List.length_nil]; omega
  · simp only [cdPCN, List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem resPCN_caps {S : Sig} {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S}
    (hc : CodecSmall cc N) {FB dst room xMax lB : Nat} {Yt Rt : Ty S}
    (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Yt + 11 + lB + 7 + 2 + cc.serLen Rt ≤ N) :
    PCCaps N (cc.desLen Yt + cc.serLen Rt + 20) (resPCN cc FB dst room xMax lB Yt Rt) := by
  have hpre : SmallP N (resPCN cc FB dst room xMax lB Yt Rt).pre :=
    smallP_append.mpr ⟨hc.1 Yt 0 (by omega), sp_resGlue hFB (by omega)⟩
  have hsuf : SmallP N (resPCN cc FB dst room xMax lB Yt Rt).suf :=
    smallP_append.mpr ⟨sp_pairLoad hdst (by omega),
      smallP_append.mpr ⟨sp_serPre, hc.2 Rt _ (by omega)⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [resPCN, List.length_append, cc.des_length, cc.ser_length, resGlue, splitCode,
      store3Code, pairLoadCode, serPreCode, List.length_cons, List.length_nil]; omega
  · simp only [resPCN, List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem fin2PCN_caps {S : Sig} {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S}
    (hc : CodecSmall cc N) {FB dst room xMax lB : Nat} {Bt Yt Ot : Ty S}
    (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen (.prod Bt Yt) + 11 + lB + 3 + 2 + cc.serLen Ot ≤ N) :
    PCCaps N (cc.desLen (.prod Bt Yt) + cc.serLen Ot + 16)
      (fin2PCN cc FB dst room xMax lB Bt Yt Ot) := by
  have hpre : SmallP N (fin2PCN cc FB dst room xMax lB Bt Yt Ot).pre :=
    smallP_append.mpr ⟨hc.1 (.prod Bt Yt) 0 (by omega), sp_finGlue hFB (by omega)⟩
  have hsuf : SmallP N (fin2PCN cc FB dst room xMax lB Bt Yt Ot).suf :=
    smallP_append.mpr ⟨sp_finLoad hdst,
      smallP_append.mpr ⟨sp_serPre, hc.2 Ot _ (by omega)⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [fin2PCN, List.length_append, cc.des_length, cc.ser_length, finGlue, splitCode,
      store3Code, finLoadCode, serPreCode, List.length_cons, List.length_nil]; omega
  · simp only [fin2PCN, List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem fsRatchet2StageRC_pcCaps {ℓ w n q N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl)
    (hrInLen : sLayPtPlainLen rIn ≤ 3500)
    (hw0 : 0 < w) (hN15 : 15 ≤ N) (hwN : w ≤ N) (h512 : 512 ≤ N)
    (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hFB : fsFB ℓ n ≤ N) (hHB : fsHB ℓ n ≤ N) (hdst : fsDst ≤ N)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (hLI : 5700 + compLen E EC R.init ≤ N)
    (hLP : 5700 + compLen E EC R.handlePre ≤ N)
    (hLC : 5700 + compLen E EC R.chDone ≤ N)
    (hLR : 5700 + compLen E EC R.resume ≤ N)
    (hLO : 5700 + compLen E EC R.handlePost ≤ N)
    (hLF : 5700 + compLen E EC R.finish ≤ N) :
    let rc := fsRatchet2StageRC rIn hrIn w hw0 n q E EC R
    PCCaps N 5700 rc.init ∧ PCCaps N 5700 rc.pre ∧ PCCaps N 5700 rc.cd ∧
      PCCaps N 5700 rc.res ∧ PCCaps N 5700 rc.post ∧ PCCaps N 5700 rc.fin := by
  intro rc
  have hsUnitLen : (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])).len = 0 := by
    dsimp only [ofNSerI, flatNSer]; erw [flatSer_len_eq]; rfl
  have hsBoolLen : (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl [])).len = 13 := by
    dsimp only [ofNSerI, flatNSer]; erw [flatSer_len_eq]; rfl
  have hsRLen0 : (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).len ≤ 1900 :=
    fsRatchetRTSer_len_le [] (by decide)
  have hsRLen1 : (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w [true]).len ≤ 1900 :=
    fsRatchetRTSer_len_le [true] (by decide)
  have hsPreLen : (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).len ≤ 1950 := by
    dsimp only [fsRatchetPreBitTSer, tserUntaggedSum, tserPrefixed, ofNSerI]
    erw [flatNSer_len]
    simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.length_cons, List.length_nil]
    omega
  have hDesIn : phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 rIn hrIn ≤ 3600 := by
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; omega
  have hDesQ : phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _
      (adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))) ≤ 3600 := by
    unfold phaseDesAssoc6Len; erw [sLayPtDesLen_eq]
    try unfold sumL6 fig8PubAdT fig8HdrT PtT lpubT lctT wireSaltCtT wireSignalHdrT PlainT BV256 B U64 U32
    dsimp only [sLayPtPlainLen, aSortDesLen]; omega
  have hDesB : phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ≤ 50 := by
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  have hDesU : phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial ≤ 50 := by
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  have hDesBU : phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (.prod .bool .unit) ⟨trivial, trivial⟩ ≤ 100 := by
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  have hcI : CodecSmall (singlePhaseCodecCode (S := atomicSig ℓ Pt)
      (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 rIn hrIn)
      (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 rIn hrIn)
      (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw0 rIn hrIn)
      (nwTSerCode (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])) regX)
      (5 + (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])).len + 5)
      (nwTSerCode_length _ regX) (2 ^ 20) (2 ^ 16)) N :=
    ⟨fun _ o ho => sp_phaseDesCode hw0 hwN h512 hPtN hℓN rIn hrIn o ho,
     fun _ o ho => sp_nwTSerCode _ regX o (by omega) hwN ho
       (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl [] (o + 5) (by dsimp only [singlePhaseCodecCode, ofNSerI] at ho; omega))⟩
  have hcP : CodecSmall (singlePhaseCodecCode (S := atomicSig ℓ Pt)
      (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _
        (adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))))
      (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _
        (adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))))
      (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ _)
      (nwTSerCode (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w) regX)
      (5 + (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).len + 5)
      (nwTSerCode_length _ regX) (fsOtherTD ℓ n) (fsOtherTS ℓ q)) N :=
    ⟨fun _ o ho => sp_phaseDesAssoc6Code hw0 hwN h512 hPtN hℓN _ _ _ _ _ _ _ o ho,
     fun _ o ho => sp_nwTSerCode _ regX o (by omega) hwN ho
       (sp_fsRatchetPreBitTSer (o + 5) (by dsimp only [singlePhaseCodecCode] at ho; omega))⟩
  have hcC : CodecSmall (singlePhaseCodecCode (S := atomicSig ℓ Pt)
      (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial)
      (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial)
      (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial)
      (nwTSerCode (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])) regX)
      (5 + (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])).len + 5)
      (nwTSerCode_length _ regX) (2 ^ 20) (2 ^ 16)) N :=
    ⟨fun _ o ho => sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho,
     fun _ o ho => sp_nwTSerCode _ regX o (by omega) hwN ho
       (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl [] (o + 5) (by dsimp only [singlePhaseCodecCode, ofNSerI] at ho; omega))⟩
  have hcR : CodecSmall (singlePhaseCodecCode (S := atomicSig ℓ Pt)
      (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial)
      (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial)
      (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial)
      (nwTSerCode (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []) regX)
      (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).len + 5)
      (nwTSerCode_length _ regX) (2 ^ 20) (fsOtherTS ℓ q)) N :=
    ⟨fun _ o ho => sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho,
     fun _ o ho => sp_nwTSerCode _ regX o (by omega) hwN ho
       (sp_fsRatchetRTSer [] (o + 5) (by dsimp only [singlePhaseCodecCode] at ho; omega))⟩
  have hcO : CodecSmall (singlePhaseCodecCode (S := atomicSig ℓ Pt)
      (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _
        (adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))))
      (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _
        (adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))))
      (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ _)
      (nwTSerCode (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []) regX)
      (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).len + 5)
      (nwTSerCode_length _ regX) (fsOtherTD ℓ n) (fsOtherTS ℓ q)) N :=
    ⟨fun _ o ho => sp_phaseDesAssoc6Code hw0 hwN h512 hPtN hℓN _ _ _ _ _ _ _ o ho,
     fun _ o ho => sp_nwTSerCode _ regX o (by omega) hwN ho
       (sp_fsRatchetRTSer [] (o + 5) (by dsimp only [singlePhaseCodecCode] at ho; omega))⟩
  have hcF : CodecSmall (singlePhaseCodecCode (S := atomicSig ℓ Pt)
      (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 (.prod .bool .unit) ⟨trivial, trivial⟩)
      (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (.prod .bool .unit) ⟨trivial, trivial⟩)
      (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw0 (.prod .bool .unit) ⟨trivial, trivial⟩)
      (nwTSerCode (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl [])) regX)
      (5 + (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl [])).len + 5)
      (nwTSerCode_length _ regX) (2 ^ 20) (2 ^ 16)) N :=
    ⟨fun _ o ho => sp_phaseDesCode hw0 hwN h512 hPtN hℓN (.prod .bool .unit) ⟨trivial, trivial⟩ o ho,
     fun _ o ho => sp_nwTSerCode _ regX o (by omega) hwN ho
       (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .bool rfl [] (o + 5) (by dsimp only [singlePhaseCodecCode, ofNSerI] at ho; omega))⟩
  dsimp only [rc, fsRatchet2StageRC, nativeRC2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (initPCN_caps hN15 hcI hFB hHB hdst
      (by dsimp only [singlePhaseCodecCode]; omega)).mono (by dsimp only [singlePhaseCodecCode]; omega)
  · exact (prePCN_caps hN15 hcP hFB hdst
      (by dsimp only [singlePhaseCodecCode]; omega)).mono (by dsimp only [singlePhaseCodecCode]; omega)
  · exact (cdPCN_caps hN15 hcC hFB hdst
      (by dsimp only [singlePhaseCodecCode]; omega)).mono (by dsimp only [singlePhaseCodecCode]; omega)
  · exact (resPCN_caps hN15 hcR hFB hdst
      (by dsimp only [singlePhaseCodecCode]; omega)).mono (by dsimp only [singlePhaseCodecCode]; omega)
  · exact (handlePCN_caps hN15 hcO hFB hdst
      (by dsimp only [singlePhaseCodecCode]; omega)).mono (by dsimp only [singlePhaseCodecCode]; omega)
  · exact (fin2PCN_caps hN15 hcF hFB hdst
      (by dsimp only [singlePhaseCodecCode]; omega)).mono (by dsimp only [singlePhaseCodecCode]; omega)

end WidthQueryCodec

/-! ## §3. Exact Per-Macro `liftExprLen`, `exprOpW`, `exprLitW`, and Small-HMAC Bounds -/

section MacroBounds

/-- Minimal op predicate guaranteeing `fsSmallAdvTag` / `fsSmallCoinTag` on all lifted queries. -/
private def fsSmallHmacOp {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (atomicFsOps ℓ Pt C encT).Op → Prop
  | .inr (.inr (.hmacSha256Op w_tag)) => w_tag.1 < 2 ^ 32
  | _ => True

private def fsSmallHmacOpExt {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → Prop :=
  Sum.elim (fsSmallHmacOp (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (fun _ => True)

private def fsOpWLen {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl p => pureOpLenTight p + 12
  | .inr _ => 1124

private def fsOpWLenExt {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ
  | .inl o => fsOpWLen o
  | .inr (.idKey _) => 33
  | .inr (.lIds66 _) => 348

private def fsOpW (ℓ : ℕ) {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl p => pureOpWTight ℓ p
  | .inr _ => 0

private theorem fsOpW_eq (ℓ : ℕ) {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (fsOpW ℓ (Pt := Pt) (C := C) (encT := encT)) = fsOpWTight ℓ := by
  funext o; rcases o with _ | _ <;> rfl

private def fsOpWExt (ℓ : ℕ) {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ
  | .inl o => fsOpW ℓ o
  | .inr (.idKey _) => 0
  | .inr (.lIds66 _) => 332

private theorem fsOpWExt_eq (ℓ : ℕ) {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (fsOpWExt ℓ (Pt := Pt) (C := C) (encT := encT)) = dynOpW (fsOpWTight ℓ) := by
  funext o; rcases o with (_ | _) | (_ | _) <;> rfl

private theorem fsLiftOpW_le {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (o : (atomicFsOps ℓ Pt C encT).Op) :
    (if _ : (fsTbl ℓ Pt pe C encT o).isSome then 1100 + 24 else fsOpLenTight o + 12) ≤
      fsOpWLen o := by
  rcases o with p | (⟨⟩ | s)
  · rfl
  · exact le_rfl
  · cases s <;> exact le_rfl

private theorem fsLiftOpWExt_le {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (o : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op) :
    (if _ : (dynOpQTbl (fsTbl ℓ Pt pe C encT) o).isSome then 1100 + 24
     else dynOpLen fsOpLenTight o + 12) ≤ fsOpWLenExt o := by
  rcases o with (p | (⟨⟩ | s)) | (_ | _)
  · exact le_rfl
  · exact le_rfl
  · cases s <;> exact le_rfl
  · exact le_rfl
  · exact le_rfl

private theorem liftExprLen_fs_le_macro {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    liftExprLen (fsTbl ℓ Pt pe C encT) fsOpLenTight (fun _ => 1100) e ≤
      macroExprLen fsOpWLen e :=
  (liftExprLen_le_macroExprLen _ _ _ e).trans (macroExprLen_mono (fsLiftOpW_le pe) e)

private theorem liftExprLen_fsExt_le_macro {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenTight) (fun _ => 1100) e ≤
      macroExprLen fsOpWLenExt e :=
  (liftExprLen_le_macroExprLen _ _ _ e).trans (macroExprLen_mono (fsLiftOpWExt_le pe) e)

private theorem liftCompLen_fs_le_macro {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T)
    (E : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) I Γ t) :
    liftCompLen I E (fsTbl ℓ Pt pe C encT) (noStbl I) fsOpLenTight 75 (fun _ => 1100) c ≤
      macroCompLen fsOpWLen (fun _ => 87) (fun _ => 1112) c :=
  (liftCompLen_le_macroCompLen I E _ _ _ _ _ c).trans
    (macroCompLen_mono (fsLiftOpW_le pe) (fun _ => le_rfl) (fun _ => le_rfl) c)

private theorem liftCompLen_fsExt_le_macro {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T)
    (E : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I Γ t) :
    liftCompLen I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl I) (dynOpLen fsOpLenTight) 75
      (fun _ => 1100) c ≤
      macroCompLen fsOpWLenExt (fun _ => 87) (fun _ => 1112) c :=
  (liftCompLen_le_macroCompLen I E _ _ _ _ _ c).trans
    (macroCompLen_mono (fsLiftOpWExt_le pe) (fun _ => le_rfl) (fun _ => le_rfl) c)

private theorem fs_pureOpLenTight_le_94_idKeySer : pureOpLenTight .idKeySerialize = 94 := rfl
private theorem fs_pureOpLenTight_le_94_bytesCat33 : pureOpLenTight (.bytesCat 33 33) = 94 := rfl

private theorem pureOpLiftFs_hPure {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') (p : AtomicPureOp) :
    qFree (fsTbl ℓ Pt pe C encT)
      ((pureOpLiftFs ℓ Pt C encT).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true := rfl

private theorem pureOpLiftFs_hSerLen {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicFsOps ℓ Pt C encT) Δ (AtomicPureOp.idKeySerialize.dom ℓ Pt)) :
    tightExprLen fsOpLenTight ((pureOpLiftFs ℓ Pt C encT).mkPure .idKeySerialize e) ≤
      tightExprLen fsOpLenTight e + 94 := le_rfl

private theorem pureOpLiftFs_hCatLen {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicFsOps ℓ Pt C encT) Δ ((AtomicPureOp.bytesCat 33 33).dom ℓ Pt)) :
    tightExprLen fsOpLenTight ((pureOpLiftFs ℓ Pt C encT).mkPure (.bytesCat 33 33) e) ≤
      tightExprLen fsOpLenTight e + 94 := le_rfl

private theorem pureOpLiftFs_hSerW {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicFsOps ℓ Pt C encT) Δ (AtomicPureOp.idKeySerialize.dom ℓ Pt)) :
    exprOpW (fsOpWTight ℓ) ((pureOpLiftFs ℓ Pt C encT).mkPure .idKeySerialize e) ≤
      exprOpW (fsOpWTight ℓ) e + 88 := by
  change 88 + exprOpW (fsOpWTight ℓ) e ≤ exprOpW (fsOpWTight ℓ) e + 88; omega

private theorem pureOpLiftFs_hCatW {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicFsOps ℓ Pt C encT) Δ ((AtomicPureOp.bytesCat 33 33).dom ℓ Pt)) :
    exprOpW (fsOpWTight ℓ) ((pureOpLiftFs ℓ Pt C encT).mkPure (.bytesCat 33 33) e) ≤
      exprOpW (fsOpWTight ℓ) e + 156 := by
  change 24 + 2 * (33 + 33) + exprOpW (fsOpWTight ℓ) e ≤ exprOpW (fsOpWTight ℓ) e + 156; omega

private theorem pureOpLiftFs_hSerLit {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicFsOps ℓ Pt C encT) Δ (AtomicPureOp.idKeySerialize.dom ℓ Pt)) :
    exprLitW ((pureOpLiftFs ℓ Pt C encT).mkPure .idKeySerialize e) = exprLitW e := rfl

private theorem pureOpLiftFs_hCatLit {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicFsOps ℓ Pt C encT) Δ ((AtomicPureOp.bytesCat 33 33).dom ℓ Pt)) :
    exprLitW ((pureOpLiftFs ℓ Pt C encT).mkPure (.bytesCat 33 33) e) = exprLitW e := rfl

private def fsSmallHmacBad {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inr (.inr (.hmacSha256Op w_tag)) => if w_tag.1 < 2 ^ 32 then 0 else 1
  | _ => 0

private def fsSmallHmacBadExt {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ
  | .inl o => fsSmallHmacBad o
  | .inr _ => 0

private theorem exprOps_fsSmallHmac_of_zero {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t)
    (h : Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (coinOnlyBaseIface ℓ Pt)
          (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) e ≤ 0) :
    ExprOps fsSmallHmacOp e :=
  TightAdviceAstBridge.exprOps_of_opW_zero (I := coinOnlyBaseIface ℓ Pt)
    (fun o ho => by
      rcases o with _ | (⟨⟩ | s)
      · trivial
      · trivial
      · cases s with
        | hmacSha256Op w_tag =>
            dsimp only [fsSmallHmacBad] at ho
            split_ifs at ho with hlt
            exact hlt
        | _ => trivial) h

private theorem compOps_fsSmallHmac_of_zero {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) I Γ t)
    (h : Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec I
          (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) c ≤ 0) :
    CompOps fsSmallHmacOp c :=
  TightAdviceAstBridge.compOps_of_opW_zero (I := I)
    (fun o ho => by
      rcases o with _ | (⟨⟩ | s)
      · trivial
      · trivial
      · cases s with
        | hmacSha256Op w_tag =>
            dsimp only [fsSmallHmacBad] at ho
            split_ifs at ho with hlt
            exact hlt
        | _ => trivial) h

private theorem exprOps_fsSmallHmacExt_of_zero {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t)
    (h : Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (coinOnlyBaseIface ℓ Pt)
          (fsSmallHmacBadExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) e ≤ 0) :
    ExprOps fsSmallHmacOpExt e :=
  TightAdviceAstBridge.exprOps_of_opW_zero (I := coinOnlyBaseIface ℓ Pt)
    (fun o ho => by
      rcases o with (p | (⟨⟩ | s)) | _
      · trivial
      · trivial
      · cases s with
        | hmacSha256Op w_tag =>
            dsimp only [fsSmallHmacBadExt, fsSmallHmacBad] at ho
            split_ifs at ho with hlt
            exact hlt
        | _ => trivial
      · trivial) h

private theorem astExprM_liftStaticE_fsL {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    ⦃Γ : List (Ty (atomicSig ℓ Pt))⦄ ⦃t : Ty (atomicSig ℓ Pt)⦄
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec (coinOnlyBaseIface ℓ Pt)
          (fsOpWLenExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (fun _ => 0) Empty.elim)
        (liftStaticE e) =
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec (coinOnlyBaseIface ℓ Pt)
          (fsOpWLen (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (fun _ => 0) Empty.elim) e := by
  rw [← TightAdviceAstBridge.macroExprLen_eq_ast, ← TightAdviceAstBridge.macroExprLen_eq_ast]
  exact macroExprLen_liftStaticE fsOpWLenExt e

private theorem astExprM_liftStaticE_fsW {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    ⦃Γ : List (Ty (atomicSig ℓ Pt))⦄ ⦃t : Ty (atomicSig ℓ Pt)⦄
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (coinOnlyBaseIface ℓ Pt)
          (fsOpWExt ℓ (Pt := Pt) (C := C) (encT := encT)))
        (liftStaticE e) =
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (coinOnlyBaseIface ℓ Pt)
          (fsOpW ℓ (Pt := Pt) (C := C) (encT := encT))) e := by
  rw [← TightAdviceAstBridge.exprOpW_eq_ast, ← TightAdviceAstBridge.exprOpW_eq_ast]
  exact exprOpW_liftStaticE (fsOpWExt ℓ) e

private theorem astExprM_liftStaticE_fsLit {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    ⦃Γ : List (Ty (atomicSig ℓ Pt))⦄ ⦃t : Ty (atomicSig ℓ Pt)⦄
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (TightAdviceAstBridge.litWSpec (atomicSig ℓ Pt) (dynExtOps (atomicFsOps ℓ Pt C encT))
          (coinOnlyBaseIface ℓ Pt))
        (liftStaticE e) =
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (TightAdviceAstBridge.litWSpec (atomicSig ℓ Pt) (atomicFsOps ℓ Pt C encT)
          (coinOnlyBaseIface ℓ Pt)) e := by
  rw [← TightAdviceAstBridge.exprLitW_eq_ast, ← TightAdviceAstBridge.exprLitW_eq_ast]
  exact exprLitW_liftStaticE e

private theorem astExprM_liftStaticE_fsBad {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    ⦃Γ : List (Ty (atomicSig ℓ Pt))⦄ ⦃t : Ty (atomicSig ℓ Pt)⦄
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (coinOnlyBaseIface ℓ Pt)
          (fsSmallHmacBadExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)))
        (liftStaticE e) =
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (coinOnlyBaseIface ℓ Pt)
          (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) e := by
  rw [← TightAdviceAstBridge.exprOpW_eq_ast, ← TightAdviceAstBridge.exprOpW_eq_ast]
  exact exprOpW_liftStaticE fsSmallHmacBadExt e

private theorem fsMacro_lPubOf {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT)
    (hH : ExprOps fsSmallHmacOp cV) :
    macroExprLen fsOpWLen (lPubOfExpr ℓ Pt C encT cV) ≤ macroExprLen fsOpWLen cV + 2000 ∧
    exprOpW (fsOpWTight ℓ) (lPubOfExpr ℓ Pt C encT cV) ≤ exprOpW (fsOpWTight ℓ) cV + 7200 ∧
    exprLitW (lPubOfExpr ℓ Pt C encT cV) = exprLitW cV ∧
    ExprOps fsSmallHmacOp (lPubOfExpr ℓ Pt C encT cV) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, macroExprLen,
      fsOpWLen, pureOpLenTight,
      Computational.Proofs.WordRAM.Session.TightAdviceCore.isCompMFTbl0Op, Bool.false_eq_true,
      ↓reduceIte]
    omega
  · rw [← fsOpW_eq]
    simp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, exprOpW,
      fsOpW, pureOpWTight]
    omega
  · dsimp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, exprLitW]; omega
  · exact ⟨hH, ⟨trivial, trivial, trivial, trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩

private theorem fsMacro_sampleIdeal {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    (hℓ : ℓ < 10 ^ 6) {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hsL : ∀ {Γ} (b : AtomicBaseUnif),
      macroCompLen fsOpWLen (fun _ => 87) (fun _ => 1112) (sampU (Γ := Γ) b) ≤ 95)
    (hsW : ∀ {Γ} (b : AtomicBaseUnif), compOpW (fsOpWTight ℓ) (sampU (Γ := Γ) b) = 0)
    (hsLit : ∀ {Γ} (b : AtomicBaseUnif), compLitW (sampU (Γ := Γ) b) = 0)
    (hsH : ∀ {Γ} (b : AtomicBaseUnif), CompOps fsSmallHmacOp (sampU (Γ := Γ) b)) :
    macroCompLen fsOpWLen (fun _ => 87) (fun _ => 1112) (sampleIdealComp ℓ Pt C encT sampU) ≤ 6550 ∧
    compOpW (fsOpWTight ℓ) (sampleIdealComp ℓ Pt C encT sampU) ≤ 34000 ∧
    compLitW (sampleIdealComp ℓ Pt C encT sampU) ≤ 120 ∧
    CompOps fsSmallHmacOp (sampleIdealComp ℓ Pt C encT sampU) := by
  have hnb : CryptoGames.CBC.nBlocks ℓ < 2 ^ 20 := by
    unfold CryptoGames.CBC.nBlocks; omega
  have hbnb : bits (CryptoGames.CBC.nBlocks ℓ) ≤ 20 :=
    bits_le_of_lt_two_pow (by decide) hnb
  have hsL1 :
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec I fsOpWLen
          (fun _ => 87) (fun _ => 1112)) (sampU (Γ := [B 32, slotAdT]) .bv128) ≤ 95 := by
    rw [← TightAdviceAstBridge.macroCompLen_eq_ast]; exact hsL .bv128
  have hsW1 :
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec I (fsOpW ℓ))
        (sampU (Γ := [B 32, slotAdT]) .bv128) ≤ 0 := by
    rw [← TightAdviceAstBridge.compOpW_eq_ast, fsOpW_eq]; exact (hsW .bv128).le
  have hsLit1 :
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.litWSpec (atomicSig ℓ Pt) (atomicFsOps ℓ Pt C encT) I)
        (sampU (Γ := [B 32, slotAdT]) .bv128) ≤ 0 := by
    rw [← TightAdviceAstBridge.compLitW_eq_ast]; exact (hsLit .bv128).le
  have hBadOf :
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec I
          (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)))
        (sampU (Γ := [B 32, slotAdT]) .bv128) ≤ 0 := by
    rw [← TightAdviceAstBridge.compOpW_eq_ast]
    have hE : ∀ {Δ u} (e : Expr (atomicFsOps ℓ Pt C encT) Δ u),
        ExprOps fsSmallHmacOp e → exprOpW fsSmallHmacBad e = 0 := by
      intro Δ u e; induction e with
      | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
      | op o _ ih =>
          intro ⟨ho, ha⟩; dsimp only [exprOpW]; rw [ih ha, Nat.add_zero]
          rcases o with _ | (⟨⟩ | s)
          · rfl
          · rfl
          · cases s with
            | hmacSha256Op w_tag =>
                dsimp only [fsSmallHmacBad, fsSmallHmacOp] at ho ⊢
                simp only [ho, ↓reduceIte]
            | _ => rfl
      | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih
      | mulK _ _ ih | divK _ _ ih | modK _ _ ih => intro h; exact ih h
      | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2
      | pair _ _ i1 i2 | cons _ _ i1 i2 | take _ _ i1 i2 | tget _ _ i1 i2 | letE _ _ i1 i2
      | appendL _ _ _ i1 i2 | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2 | mapB _ _ _ i1 i2 =>
          intro ⟨h1, h2⟩; dsimp only [exprOpW]; rw [i1 h1, i2 h2]
      | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3
      | tset _ _ _ i1 i2 i3 | foldrB _ _ _ _ i1 i2 i3 =>
          intro ⟨h1, h2, h3⟩; dsimp only [exprOpW]; rw [i1 h1, i2 h2, i3 h3]
    have hC : ∀ {Δ u} (c : Comp (atomicFsOps ℓ Pt C encT) I Δ u),
        CompOps fsSmallHmacOp c → compOpW fsSmallHmacBad c = 0 := by
      intro Δ u c; induction c with
      | ret e | sample _ e | query _ e => intro h; exact hE e h
      | bind _ _ i1 i2 => intro ⟨h1, h2⟩; dsimp only [compOpW]; rw [i1 h1, i2 h2]
      | ite e _ _ i1 i2 | caseOpt e _ _ i1 i2 | caseSum e _ _ i1 i2 =>
          intro ⟨he, h1, h2⟩; dsimp only [compOpW]; rw [hE e he, i1 h1, i2 h2]
      | iter _ e _ i1 | findM _ e _ i1 | anyM _ e _ i1 | mapM _ e _ i1 =>
          intro ⟨he, h1⟩; dsimp only [compOpW]; rw [hE e he, i1 h1]
      | consumeFirstM _ l _ mk i1 =>
          intro ⟨hl, h1, hm⟩; dsimp only [compOpW]; rw [hE l hl, i1 h1, hE mk hm]
      | foldM _ l z _ i1 =>
          intro ⟨hl, hz, h1⟩; dsimp only [compOpW]; rw [hE l hl, hE z hz, i1 h1]
    exact (hC (sampU .bv128) (hsH .bv128)).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TightAdviceAstBridge.macroCompLen_eq_ast]; auto_ast
  · rw [← fsOpW_eq, TightAdviceAstBridge.compOpW_eq_ast]; auto_ast
  · rw [TightAdviceAstBridge.compLitW_eq_ast]; auto_ast
  · exact compOps_fsSmallHmac_of_zero _ (by auto_ast)

private theorem fsMacro_sampleMsgKey {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (sampU : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Δ (.base b.sort))
    (hsL : ∀ {Δ} (b : AtomicBaseUnif),
      macroCompLen fsOpWLen (fun _ => 87) (fun _ => 1112) (sampU (Δ := Δ) b) ≤ 95)
    (hsW : ∀ {Δ} (b : AtomicBaseUnif), compOpW (fsOpWTight ℓ) (sampU (Δ := Δ) b) = 0)
    (hsLit : ∀ {Δ} (b : AtomicBaseUnif), compLitW (sampU (Δ := Δ) b) = 0)
    (hsH : ∀ {Δ} (b : AtomicBaseUnif), CompOps fsSmallHmacOp (sampU (Δ := Δ) b)) :
    macroCompLen fsOpWLen (fun _ => 87) (fun _ => 1112)
      (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) ≤ 420 ∧
    compOpW (fsOpWTight ℓ) (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) = 0 ∧
    compLitW (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) = 0 ∧
    CompOps fsSmallHmacOp (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) := by
  have h1 := hsL (Δ := Γ) .bv256
  have h2 := hsL (Δ := .base AtomicBaseUnif.bv256.sort :: Γ) .bv128
  have h3 := hsL (Δ := .base AtomicBaseUnif.bv128.sort :: .base AtomicBaseUnif.bv256.sort :: Γ) .bv256
  refine ⟨?_, ?_, ?_, ⟨hsH _, hsH _, hsH _, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩
  · dsimp only [sampleMsgKeyComp, macroCompLen, macroExprLen]; omega
  · dsimp only [sampleMsgKeyComp, compOpW, exprOpW]; rw [hsW, hsW, hsW]
  · dsimp only [sampleMsgKeyComp, compLitW, exprLitW]; rw [hsLit, hsLit, hsLit]

private def hybOpLBound :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) → ℕ
  | .inl () => 2800
  | .inr .enc => 9600
  | .inr .dec => 13200
  | .inr .saltOf => 50
  | .inr .eqAD => 4750
  | .inr .eqM => 200
  | .inr .eqC => 1100
  | .inr .eqSalt => 50

private def hybOpWBound :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) → ℕ
  | .inl () => 14000
  | .inr .enc => 12500
  | .inr .dec => 20000
  | .inr .saltOf => 0
  | .inr .eqAD => 500
  | .inr .eqM => 100
  | .inr .eqC => 300
  | .inr .eqSalt => 0

private def swOpLBound :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → ℕ
  | .inl .enc => 7700
  | .inl .dec => 10700
  | .inl .saltOf => 200
  | .inl .eqAD => 5100
  | .inl .eqM => 200
  | .inl .eqC => 1100
  | .inl .eqSalt => 200
  | .inr (.inl .enc) => 9600
  | .inr (.inl .dec) => 13200
  | .inr (.inl .saltOf) => 200
  | .inr (.inl .eqAD) => 5100
  | .inr (.inl .eqM) => 200
  | .inr (.inl .eqC) => 1100
  | .inr (.inl .eqSalt) => 200
  | .inr (.inr .idsOf) => 950
  | .inr (.inr .hdrOf) => 2400
  | .inr (.inr .eqHdr) => 2300
  | .inr (.inr .fitPlainOp) => 200

private def swOpWBound :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → ℕ
  | .inl .enc => 10500
  | .inl .dec => 18000
  | .inl .saltOf => 0
  | .inl .eqAD => 500
  | .inl .eqM => 100
  | .inl .eqC => 300
  | .inl .eqSalt => 100
  | .inr (.inl .enc) => 12500
  | .inr (.inl .dec) => 20000
  | .inr (.inl .saltOf) => 0
  | .inr (.inl .eqAD) => 500
  | .inr (.inl .eqM) => 100
  | .inr (.inl .eqC) => 300
  | .inr (.inl .eqSalt) => 100
  | .inr (.inr .idsOf) => 700
  | .inr (.inr .hdrOf) => 9000
  | .inr (.inr .eqHdr) => 600
  | .inr (.inr .fitPlainOp) => 65000

private theorem opMacroExt_caps_aux {ℓ : ℕ} {Pt : Type}
    {C : Crypto} {encT : Pt → PublicKey}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t)
    {L W : ℕ}
    (hL : macroExprLen fsOpWLenExt e + 6 ≤ L)
    (hW : exprOpW (dynOpW (fsOpWTight ℓ)) e ≤ W)
    (hLit : exprLitW e ≤ 80)
    (hH : ExprOps fsSmallHmacOpExt e) :
    liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenTight) (fun _ => 1100) e + 6 ≤ L ∧
    exprOpW (dynOpW (fsOpWTight ℓ)) e ≤ W ∧
    exprLitW e ≤ 80 ∧
    ExprOps fsSmallHmacOpExt e :=
  ⟨(Nat.add_le_add_right (liftExprLen_fsExt_le_macro pe e) 6).trans hL, hW, hLit, hH⟩

private theorem hybOpMacroExt_caps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ (o : (Computational.Proofs.WordRAM.Session.DynIdsFsSim.hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op),
      let e := hybOpMacroExt ℓ (Pt := Pt) C encT o
      liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenTight) (fun _ => 1100) e + 6 ≤
        hybOpLBound o ∧
      exprOpW (dynOpW (fsOpWTight ℓ)) e ≤ hybOpWBound o ∧
      exprLitW e ≤ 80 ∧
      ExprOps fsSmallHmacOpExt e := by
  intro o
  have hL := astExprM_liftStaticE_fsL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hW := astExprM_liftStaticE_fsW (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hLit := astExprM_liftStaticE_fsLit (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hBad := astExprM_liftStaticE_fsBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  refine opMacroExt_caps_aux pe _ ?_ ?_ ?_ (exprOps_fsSmallHmacExt_of_zero _ ?_)
  · rcases o with ⟨⟩ | o
    · rw [TightAdviceAstBridge.macroExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ (fun _ => 0) Empty.elim]; auto_ast
    · cases o <;> (rw [TightAdviceAstBridge.macroExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ (fun _ => 0) Empty.elim]; auto_ast)
  · rcases o with ⟨⟩ | o
    · rw [← fsOpWExt_eq, TightAdviceAstBridge.exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast
    · cases o <;> (rw [← fsOpWExt_eq, TightAdviceAstBridge.exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast)
  · rcases o with ⟨⟩ | o
    · rw [TightAdviceAstBridge.exprLitW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast
    · cases o <;> (rw [TightAdviceAstBridge.exprLitW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast)
  · rcases o with ⟨⟩ | o
    · auto_ast
    · cases o <;> auto_ast

private theorem swOpMacroExt_caps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hℓ : ℓ < 10 ^ 6)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ (o : (Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op),
      let e := swOpMacroExt ℓ (Pt := Pt) C encT o
      liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenTight) (fun _ => 1100) e + 6 ≤
        swOpLBound o ∧
      exprOpW (dynOpW (fsOpWTight ℓ)) e ≤ swOpWBound o ∧
      exprLitW e ≤ 80 ∧
      ExprOps fsSmallHmacOpExt e := by
  intro o
  have hL := astExprM_liftStaticE_fsL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hW := astExprM_liftStaticE_fsW (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hLit := astExprM_liftStaticE_fsLit (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hBad := astExprM_liftStaticE_fsBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  refine opMacroExt_caps_aux pe _ ?_ ?_ ?_ (exprOps_fsSmallHmacExt_of_zero _ ?_)
  · rcases o with o | o | o <;> cases o <;>
      (dsimp only [swOpLBound]
       rw [TightAdviceAstBridge.macroExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ (fun _ => 0) Empty.elim]; auto_ast)
  · rcases o with o | o | o <;> cases o <;>
      (dsimp only [swOpWBound]
       rw [← fsOpWExt_eq, TightAdviceAstBridge.exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast)
  · rcases o with o | o | o <;> cases o <;>
      (rw [TightAdviceAstBridge.exprLitW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast)
  · rcases o with o | o | o <;> cases o <;> auto_ast

end MacroBounds

/-! ## §4. Exact `macroCompLen` / `compOpW` / `compLitW` Bounds on the 9 Source Programs -/

section SourceProgramBounds

private theorem pubRedProg_caps {SS RS AD M C Pub : Type} (pubOf : C → Option Pub) :
    let R := CryptoGames.FSAEAD.Costed.pubRedProg (SS := SS) (RS := RS) (AD := AD) (M := M)
      pubOf 1
    let opL := fun _ => 2100
    let sL := fun (_ : Empty) => 0
    let qL := fun _ => 1130
    let opW := fun _ => 7200
    macroCompLen opL sL qL R.init + macroCompLen opL sL qL R.handle +
        macroCompLen opL sL qL R.finish ≤ 25000 ∧
    compOpW opW R.init + compOpW opW R.handle + compOpW opW R.finish ≤ 20000 ∧
    compLitW R.init + compLitW R.handle + compLitW R.finish = 0 := by
  intro R opL sL qL opW
  refine ⟨?_, ?_, Nat.eq_zero_of_le_zero ?_⟩
  · rw [TightAdviceAstBridge.macroCompLen_eq_ast opL sL qL R.init,
      TightAdviceAstBridge.macroCompLen_eq_ast opL sL qL R.handle,
      TightAdviceAstBridge.macroCompLen_eq_ast opL sL qL R.finish]
    dsimp only [R, opL, sL, qL]; auto_ast
  · rw [TightAdviceAstBridge.compOpW_eq_ast opW R.init,
      TightAdviceAstBridge.compOpW_eq_ast opW R.handle,
      TightAdviceAstBridge.compOpW_eq_ast opW R.finish]
    dsimp only [R, opW]; auto_ast
  · rw [TightAdviceAstBridge.compLitW_eq_ast R.init,
      TightAdviceAstBridge.compLitW_eq_ast R.handle,
      TightAdviceAstBridge.compLitW_eq_ast R.finish]
    dsimp only [R]; auto_ast

private theorem lSaltRedProg_caps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    let R := CryptoGames.Ratchet.LibsignalInst.Costed.lSaltRedProg
      (Pt := Pt) C Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT
      defaultIdOf 1 1
    let sL : (CryptoGames.AEAD.Costed.saltRedIface C
        Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
      | .inl (.inr ()) => 6600
      | _ => 100
    let sW : (CryptoGames.AEAD.Costed.saltRedIface C
        Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
      | .inl (.inr ()) => 34000
      | _ => 0
    let sLit : (CryptoGames.AEAD.Costed.saltRedIface C
        Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
      | .inl (.inr ()) => 120
      | _ => 0
    macroCompLen swOpLBound sL (fun _ => 1130) R.init +
      macroCompLen swOpLBound sL (fun _ => 1130) R.handle +
      macroCompLen swOpLBound sL (fun _ => 1130) R.finish ≤ 50000 ∧
    (compOpW swOpWBound R.init + compOpW swOpWBound R.handle + compOpW swOpWBound R.finish) +
      (compSQWeight sW (fun _ => 0) R.init + compSQWeight sW (fun _ => 0) R.handle +
        compSQWeight sW (fun _ => 0) R.finish) ≤ 100000 ∧
    (compLitW R.init + compLitW R.handle + compLitW R.finish) +
      (compOpW (fun _ => 80) R.init + compOpW (fun _ => 80) R.handle +
        compOpW (fun _ => 80) R.finish) +
      (compSQWeight sLit (fun _ => 0) R.init + compSQWeight sLit (fun _ => 0) R.handle +
        compSQWeight sLit (fun _ => 0) R.finish) ≤ 2500 := by
  intro R sL sW sLit
  refine ⟨?_, ?_, ?_⟩
  · rw [TightAdviceAstBridge.macroCompLen_eq_ast swOpLBound sL _ R.init,
      TightAdviceAstBridge.macroCompLen_eq_ast swOpLBound sL _ R.handle,
      TightAdviceAstBridge.macroCompLen_eq_ast swOpLBound sL _ R.finish]
    dsimp only [R, sL]; auto_ast
  · rw [TightAdviceAstBridge.compOpW_eq_ast swOpWBound R.init,
      TightAdviceAstBridge.compOpW_eq_ast swOpWBound R.handle,
      TightAdviceAstBridge.compOpW_eq_ast swOpWBound R.finish,
      TightAdviceAstBridge.compSQWeight_eq_ast sW _ R.init,
      TightAdviceAstBridge.compSQWeight_eq_ast sW _ R.handle,
      TightAdviceAstBridge.compSQWeight_eq_ast sW _ R.finish]
    dsimp only [R, sW]; auto_ast
  · rw [TightAdviceAstBridge.compLitW_eq_ast R.init,
      TightAdviceAstBridge.compLitW_eq_ast R.handle,
      TightAdviceAstBridge.compLitW_eq_ast R.finish,
      TightAdviceAstBridge.compOpW_eq_ast _ R.init,
      TightAdviceAstBridge.compOpW_eq_ast _ R.handle,
      TightAdviceAstBridge.compOpW_eq_ast _ R.finish,
      TightAdviceAstBridge.compSQWeight_eq_ast sLit _ R.init,
      TightAdviceAstBridge.compSQWeight_eq_ast sLit _ R.handle,
      TightAdviceAstBridge.compSQWeight_eq_ast sLit _ R.finish]
    dsimp only [R, sLit]; auto_ast

private theorem lWireRedProg_caps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (qR : ℕ) (hbq : bits qR ≤ 192) :
    let R := CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg
      (Pt := Pt) C Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT
      defaultIdOf 1 0 qR
    macroCompLen swOpLBound (fun _ => 100) (fun _ => 1130) R.init +
      macroCompLen swOpLBound (fun _ => 100) (fun _ => 1130) R.handle +
      macroCompLen swOpLBound (fun _ => 100) (fun _ => 1130) R.finish ≤ 30000 ∧
    compOpW swOpWBound R.init + compOpW swOpWBound R.handle + compOpW swOpWBound R.finish ≤ 100000 ∧
    (compLitW R.init + compLitW R.handle + compLitW R.finish) +
      (compOpW (fun _ => 80) R.init + compOpW (fun _ => 80) R.handle +
        compOpW (fun _ => 80) R.finish) ≤ 2500 := by
  intro R
  refine ⟨?_, ?_, ?_⟩
  · rw [TightAdviceAstBridge.macroCompLen_eq_ast swOpLBound _ _ R.init,
      TightAdviceAstBridge.macroCompLen_eq_ast swOpLBound _ _ R.handle,
      TightAdviceAstBridge.macroCompLen_eq_ast swOpLBound _ _ R.finish]
    dsimp only [R]; auto_ast
  · rw [TightAdviceAstBridge.compOpW_eq_ast swOpWBound R.init,
      TightAdviceAstBridge.compOpW_eq_ast swOpWBound R.handle,
      TightAdviceAstBridge.compOpW_eq_ast swOpWBound R.finish]
    dsimp only [R]; auto_ast
  · rw [TightAdviceAstBridge.compLitW_eq_ast R.init,
      TightAdviceAstBridge.compLitW_eq_ast R.handle,
      TightAdviceAstBridge.compLitW_eq_ast R.finish,
      TightAdviceAstBridge.compOpW_eq_ast _ R.init,
      TightAdviceAstBridge.compOpW_eq_ast _ R.handle,
      TightAdviceAstBridge.compOpW_eq_ast _ R.finish]
    dsimp only [R]; auto_ast

private def slotSampLBound {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) :
    (CryptoGames.AEAD.Costed.slotOtccaIface C
      Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
  | .inl () => 6600
  | .inr (.base false) => 450
  | _ => 100

private def slotSampWBound {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) :
    (CryptoGames.AEAD.Costed.slotOtccaIface C
      Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
  | .inl () => 34000
  | _ => 0

private def slotSampLitBound {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) :
    (CryptoGames.AEAD.Costed.slotOtccaIface C
      Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
  | .inl () => 120
  | _ => 0

private theorem slotSaltRedProg_caps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (N k qR : ℕ)
    (hbN : bits N ≤ 200) (hbk : bits k ≤ 200) (hbk1 : bits (k + 1) ≤ 200) (hbq : bits qR ≤ 200) :
    let R := CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltRedProg
      (Pt := Pt) C Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT
      defaultIdOf 1 1 N k qR
    macroCompLen swOpLBound (slotSampLBound C encT) (fun _ => 1130) R.init +
      macroCompLen swOpLBound (slotSampLBound C encT) (fun _ => 1130) R.handle +
      macroCompLen swOpLBound (slotSampLBound C encT) (fun _ => 1130) R.finish ≤ 98000 ∧
    (compOpW swOpWBound R.init + compOpW swOpWBound R.handle + compOpW swOpWBound R.finish) +
      (compSQWeight (slotSampWBound C encT) (fun _ => 0) R.init +
        compSQWeight (slotSampWBound C encT) (fun _ => 0) R.handle +
        compSQWeight (slotSampWBound C encT) (fun _ => 0) R.finish) ≤ 180000 ∧
    (compLitW R.init + compLitW R.handle + compLitW R.finish) +
      (compOpW (fun _ => 80) R.init + compOpW (fun _ => 80) R.handle +
        compOpW (fun _ => 80) R.finish) +
      (compSQWeight (slotSampLitBound C encT) (fun _ => 0) R.init +
        compSQWeight (slotSampLitBound C encT) (fun _ => 0) R.handle +
        compSQWeight (slotSampLitBound C encT) (fun _ => 0) R.finish) ≤ 8000 := by
  intro R
  refine ⟨?_, ?_, ?_⟩
  · rw [TightAdviceAstBridge.macroCompLen_eq_ast swOpLBound (slotSampLBound C encT) _ R.init,
      TightAdviceAstBridge.macroCompLen_eq_ast swOpLBound (slotSampLBound C encT) _ R.handle,
      TightAdviceAstBridge.macroCompLen_eq_ast swOpLBound (slotSampLBound C encT) _ R.finish]
    dsimp only [R]; auto_ast
  · rw [TightAdviceAstBridge.compOpW_eq_ast swOpWBound R.init,
      TightAdviceAstBridge.compOpW_eq_ast swOpWBound R.handle,
      TightAdviceAstBridge.compOpW_eq_ast swOpWBound R.finish,
      TightAdviceAstBridge.compSQWeight_eq_ast (slotSampWBound C encT) _ R.init,
      TightAdviceAstBridge.compSQWeight_eq_ast (slotSampWBound C encT) _ R.handle,
      TightAdviceAstBridge.compSQWeight_eq_ast (slotSampWBound C encT) _ R.finish]
    dsimp only [R]; auto_ast
  · rw [TightAdviceAstBridge.compLitW_eq_ast R.init,
      TightAdviceAstBridge.compLitW_eq_ast R.handle,
      TightAdviceAstBridge.compLitW_eq_ast R.finish,
      TightAdviceAstBridge.compOpW_eq_ast _ R.init,
      TightAdviceAstBridge.compOpW_eq_ast _ R.handle,
      TightAdviceAstBridge.compOpW_eq_ast _ R.finish,
      TightAdviceAstBridge.compSQWeight_eq_ast (slotSampLitBound C encT) _ R.init,
      TightAdviceAstBridge.compSQWeight_eq_ast (slotSampLitBound C encT) _ R.handle,
      TightAdviceAstBridge.compSQWeight_eq_ast (slotSampLitBound C encT) _ R.finish]
    dsimp only [R]; auto_ast

private theorem slotWireRedProg_caps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (k qR : ℕ)
    (hbk : bits k ≤ 200) (hbk1 : bits (k + 1) ≤ 200) (hbq : bits qR ≤ 200) :
    let R := CryptoGames.Ratchet.LibsignalInst.Costed.slotWireRedProg
      (Pt := Pt) C Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT
      defaultIdOf 1 1 k qR
    macroCompLen swOpLBound (slotSampLBound C encT) (fun _ => 1130) R.init +
      macroCompLen swOpLBound (slotSampLBound C encT) (fun _ => 1130) R.handle +
      macroCompLen swOpLBound (slotSampLBound C encT) (fun _ => 1130) R.finish ≤ 98000 ∧
    (compOpW swOpWBound R.init + compOpW swOpWBound R.handle + compOpW swOpWBound R.finish) +
      (compSQWeight (slotSampWBound C encT) (fun _ => 0) R.init +
        compSQWeight (slotSampWBound C encT) (fun _ => 0) R.handle +
        compSQWeight (slotSampWBound C encT) (fun _ => 0) R.finish) ≤ 180000 ∧
    (compLitW R.init + compLitW R.handle + compLitW R.finish) +
      (compOpW (fun _ => 80) R.init + compOpW (fun _ => 80) R.handle +
        compOpW (fun _ => 80) R.finish) +
      (compSQWeight (slotSampLitBound C encT) (fun _ => 0) R.init +
        compSQWeight (slotSampLitBound C encT) (fun _ => 0) R.handle +
        compSQWeight (slotSampLitBound C encT) (fun _ => 0) R.finish) ≤ 8000 := by
  intro R
  refine ⟨?_, ?_, ?_⟩
  · rw [TightAdviceAstBridge.macroCompLen_eq_ast swOpLBound (slotSampLBound C encT) _ R.init,
      TightAdviceAstBridge.macroCompLen_eq_ast swOpLBound (slotSampLBound C encT) _ R.handle,
      TightAdviceAstBridge.macroCompLen_eq_ast swOpLBound (slotSampLBound C encT) _ R.finish]
    dsimp only [R]; auto_ast
  · rw [TightAdviceAstBridge.compOpW_eq_ast swOpWBound R.init,
      TightAdviceAstBridge.compOpW_eq_ast swOpWBound R.handle,
      TightAdviceAstBridge.compOpW_eq_ast swOpWBound R.finish,
      TightAdviceAstBridge.compSQWeight_eq_ast (slotSampWBound C encT) _ R.init,
      TightAdviceAstBridge.compSQWeight_eq_ast (slotSampWBound C encT) _ R.handle,
      TightAdviceAstBridge.compSQWeight_eq_ast (slotSampWBound C encT) _ R.finish]
    dsimp only [R]; auto_ast
  · rw [TightAdviceAstBridge.compLitW_eq_ast R.init,
      TightAdviceAstBridge.compLitW_eq_ast R.handle,
      TightAdviceAstBridge.compLitW_eq_ast R.finish,
      TightAdviceAstBridge.compOpW_eq_ast _ R.init,
      TightAdviceAstBridge.compOpW_eq_ast _ R.handle,
      TightAdviceAstBridge.compOpW_eq_ast _ R.finish,
      TightAdviceAstBridge.compSQWeight_eq_ast (slotSampLitBound C encT) _ R.init,
      TightAdviceAstBridge.compSQWeight_eq_ast (slotSampLitBound C encT) _ R.handle,
      TightAdviceAstBridge.compSQWeight_eq_ast (slotSampLitBound C encT) _ R.finish]
    dsimp only [R]; auto_ast

private abbrev HOps {CK MK AD M C : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) :=
  Ops.sum
    (CryptoGames.PRG.Costed.prgOps
      (S := CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C)
      (.prod .nat (.base .ss)) (.prod (.base .ss) (.base .rs))
      (fun pw => (G pw.1).gen pw.2) 1)
    (CryptoGames.OTCCA.Costed.otccaOps
      (S := CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C)
      (.base .rs) (.prod .nat (.base .ad)) (.base .ad) (.base .msg) (.base .ct)
      ae 1 .unit (fun _ => ()))

end SourceProgramBounds

/-! ## §5. Generic 1-Stage & 2-Stage Tight Closers and Master `dynFsCompiledReds_tight36` -/

section TightClosers

private theorem queriesIn_reSampC_top {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {U : (reSampI I f).Tag → Prop} (hU : ∀ g, U g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      QueriesIn (I := reSampI I f) U (reSampC f c)
  | _, _, .ret _ | _, _, .sample _ _ => trivial
  | _, _, .query g _ => hU g
  | _, _, .bind c k => ⟨queriesIn_reSampC_top f hU c, queriesIn_reSampC_top f hU k⟩
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      ⟨queriesIn_reSampC_top f hU c, queriesIn_reSampC_top f hU d⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_reSampC_top f hU b

private theorem queriesIn_fsLiftAdv_of_small {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} {ιW : Type} (W : OracleSpec ιW)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn J)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t)
    (hH : CompOps fsSmallHmacOp c) :
    QueriesIn (I := fsPadIface ℓ Pt C encT W (reSampI J f))
      (fun g => fsSmallAdvTag g = true)
      (Comp.inlR _ (padRestL ℓ Pt W fsCov)
        (liftC (reSampI J f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (fsTblAdv ℓ Pt C encT W) (noStbl (reSampI J f)) (reSampC f c))) := by
  refine (queriesIn_inlR _ _ _).2 (queriesIn_liftC (fun _ h => nomatch h) _ ?_
    (queriesIn_reSampC_top f (fun _ => rfl) c))
  refine CompOps.mono (fun o ho h => ?_) _ ((compOps_reSampC f _ c).2 hH)
  rcases o with p | (⟨⟩ | symOp)
  · exact nomatch h
  · rfl
  · cases symOp with
    | hmacSha256Op w_tag => exact decide_eq_true ho
    | _ => rfl

private theorem queriesIn_fsLiftSlot_of_small {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hH : CompOps fsSmallHmacOp c) :
    let f := fsSampFn ℓ Pt w hw0
    QueriesIn (I := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (fun g => fsSmallAdvTag g = true)
      (Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
          (reSampC f c))) := by
  intro f
  refine (queriesIn_inlR _ _ _).2 (queriesIn_liftC (fun _ h => nomatch h) _ ?_
    (queriesIn_reSampC_top f (fun _ => rfl) c))
  refine CompOps.mono (fun o ho h => ?_) _ ((compOps_reSampC f _ c).2 hH)
  rcases o with p | (⟨⟩ | symOp)
  · exact nomatch h
  · rfl
  · cases symOp with
    | hmacSha256Op w_tag => exact decide_eq_true ho
    | _ => rfl

private theorem queriesIn_fsLiftCoin_of_small {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t)
    (hH : CompOps fsSmallHmacOp c) :
    let f := fsSampFn ℓ Pt w hw0
    QueriesIn (I := fsCoinPadIfaceR ℓ Pt C encT w hw0)
      (fun g => fsSmallCoinTag g = true)
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTblCoin ℓ Pt C encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw0)) (reSampC f c))) := by
  intro f
  refine (queriesIn_inlR _ _ _).2 (queriesIn_liftC (fun _ h => nomatch h) _ ?_
    (queriesIn_reSampC_top f (fun _ => rfl) c))
  refine CompOps.mono (fun o ho h => ?_) _ ((compOps_reSampC f _ c).2 hH)
  rcases o with p | (⟨⟩ | symOp)
  · exact nomatch h
  · rfl
  · cases symOp with
    | hmacSha256Op w_tag => exact decide_eq_true ho
    | _ => rfl

private theorem fs_extR32 {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {E : ExtCode (atomicFsOps ℓ Pt C encT)} (h : ExtR 7 E) : ExtR 32 E where
  findB K ra rb := (h.findB K ra rb).trans (by omega)
  anyB K ra rb := (h.anyB K ra rb).trans (by omega)
  mapB K ra rb := (h.mapB K ra rb).trans (by omega)
  foldrB K ra rb rc := (h.foldrB K ra rb rc).trans (by omega)
  op o ra := (h.op o ra).trans (by omega)

private theorem fs_sumInl_opReq0 {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    (E₁ : ExtCode (atomicPureOps ℓ Pt)) (o : (atomicFsOps ℓ Pt C encT).Op) (ra : ℕ)
    (h0 : fsOpLenTight o = 0) :
    (Computational.Proofs.WordRAM.Session.FsExtCode.ExtCode.sumInl _ E₁).opReq o ra ≤ ra := by
  rcases o with p | _
  · have := pureOpLenTight_ge_48 p; change pureOpLenTight p = 0 at h0; omega
  · exact Nat.zero_le ra

/-- Generic 1-stage `Red1StaticCap` closer for FS reductions (`XS` tier). -/
private theorem compileFsAdv1_tight {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW κ : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn J)
    (hJ : (reSampI J f).smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0))
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (hER : ExtR 7 E)
    (hEL : ExtOpLen fsOpLenTight E)
    (hEW : ExtWOp (2 ^ 192) (fsOpWTight ℓ) E)
    (hOp0 : ∀ o ra, fsOpLenTight o = 0 → E.opReq o ra ≤ ra)
    (qc : QueryCode (fsPadIface ℓ Pt C encT W (reSampI J f)))
    (hQC : FsQCTightCaps fsSmallAdvTag qc)
    (cc : CodecCode (atomicSig ℓ Pt)) (hccS : CodecSmall cc (2 ^ 192))
    (hDesLe : ∀ t, cc.desLen t ≤ 3600) (hSerLe : ∀ t, cc.serLen t ≤ 2000)
    (xM : ℕ)
    (R₀ : CostedReduction (atomicFsOps ℓ Pt C encT) J G Cd (dynInTy .unit) .unit .bool .bool)
    (hSmall : RedOps fsSmallHmacOp R₀)
    {Lbody Wtot capB capL : ℕ}
    (hLen :
      let RL := fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f R₀)
      tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.init +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handle +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.finish ≤ Lbody)
    (hWide :
      let RL := fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f R₀)
      (compLitW RL.init + compLitW RL.handle + compLitW RL.finish) +
        (compOpW (fsOpWTight ℓ) RL.init + compOpW (fsOpWTight ℓ) RL.handle +
          compOpW (fsOpWTight ℓ) RL.finish) ≤ Wtot)
    (hCapL : 3 * 5701 + Lbody ≤ capL)
    (hCapB : 3 * 402 + 434 * (3 * 5701 + Lbody) + Wtot ≤ capB)
    (hLSmall : Lbody ≤ 10 ^ 9) :
    let RL := fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f R₀)
    let sc := fsAdvSampCode ℓ Pt C encT W (J := reSampI J f) w hw0 hJ
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let rc := nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xM xM xM
    Red1StaticCap capB capL (compileRedB 35 w E EC RL rc) := by
  intro RL sc EC rc
  let N : ℕ := 2 ^ 192
  have hwN : w ≤ N := hWin.2.trans (by dsimp only [N]; norm_num)
  have hN15 : 15 ≤ N := by dsimp only [N]; norm_num
  have hN193 : N ≤ 2 ^ 193 := by dsimp only [N]; norm_num
  have hN512 : 512 ≤ N := by dsimp only [N]; norm_num
  have hcap : wordCap w ≤ N := by
    dsimp only [wordCap, N]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2; omega
  obtain ⟨hFB, hHB, _, _, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  have hUI := queriesIn_fsLiftAdv_of_small W f R₀.init hSmall.1
  have hUH := queriesIn_fsLiftAdv_of_small W f R₀.handle hSmall.2.1
  have hUF := queriesIn_fsLiftAdv_of_small W f R₀.finish hSmall.2.2
  let qcC := clampQueryCode fsSmallAdvTag qc
  let EC_c : ExtCodeC (atomicFsOps ℓ Pt C encT) _ := asmExtCodeC sc qcC concreteCompMapCfmCode
  obtain ⟨hLI_eq, hCI_eq⟩ := compileComp_asm_clamp_eq w E sc qc fsSmallAdvTag RL.init hUI
  obtain ⟨hLH_eq, hCH_eq⟩ := compileComp_asm_clamp_eq w E sc qc fsSmallAdvTag RL.handle hUH
  obtain ⟨hLF_eq, hCF_eq⟩ := compileComp_asm_clamp_eq w E sc qc fsSmallAdvTag RL.finish hUF
  have hTeq : compileRedB 35 w E EC RL rc = compileRedB 35 w E EC_c RL rc := by
    dsimp only [compileRedB, compilePhase]; rw [hCI_eq, hCH_eq, hCF_eq]
  rw [hTeq]
  have hscL : SampL 75 sc := fsAdvSampCode_L ℓ Pt C encT W (by have := hWin.1; omega) le_rfl hJ
  have hECW : ExtWC N EC_c :=
    asmExtWC sc qcC concreteCompMapCfmCode hN15
      (fsAdvSampCode_W ℓ Pt C encT W hw0 (by have := hWin.1; omega) hcap hN512 hJ)
      hQC.qW (concreteCompMapCfmCode_W hN15)
  have hECL : TightAdviceCore.ExtCodeCLBy 75 (fun _ => 1100) EC_c :=
    asmExtCodeC_extCodeCLBy sc qcC hscL hQC.qL
  have hECR : ExtRC 32 EC_c :=
    asmExtRC sc qcC concreteCompMapCfmCode (by decide)
      (fsAdvSampCode_R ℓ Pt C encT W hw0 (by decide) hJ)
      hQC.qR (concreteCompMapCfmCode_R (by decide))
  have hCL_I := compLen_le_tightCompLen hEL hECL RL.init
  have hCL_H := compLen_le_tightCompLen hEL hECL RL.handle
  have hCL_F := compLen_le_tightCompLen hEL hECL RL.finish
  have hCR_I := compReq_le_tightCompLen (sL := 75) (qL := fun _ => 1100) E EC_c (fs_extR32 hER) hOp0 hECR
    (by decide) (fun _ => by decide) RL.init
  have hCR_H := compReq_le_tightCompLen (sL := 75) (qL := fun _ => 1100) E EC_c (fs_extR32 hER) hOp0 hECR
    (by decide) (fun _ => by decide) RL.handle
  have hCR_F := compReq_le_tightCompLen (sL := 75) (qL := fun _ => 1100) E EC_c (fs_extR32 hER) hOp0 hECR
    (by decide) (fun _ => by decide) RL.finish
  have hBigN : 5700 + 32 * 10 ^ 9 + 10000 ≤ N := by dsimp only [N]; norm_num
  have hT1 : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.init ≤ Lbody :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hLen)
  have hT2 : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handle ≤ Lbody :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) hLen)
  have hT3 : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.finish ≤ Lbody :=
    Nat.le_trans (Nat.le_add_left _ _) hLen
  have hLenI_b : compLen E EC RL.init ≤ Lbody := by rw [hLI_eq]; exact hCL_I.trans hT1
  have hLenH_b : compLen E EC RL.handle ≤ Lbody := by rw [hLH_eq]; exact hCL_H.trans hT2
  have hLenF_b : compLen E EC RL.finish ≤ Lbody := by rw [hLF_eq]; exact hCL_F.trans hT3
  have hLen_c : compLen E EC_c RL.init + compLen E EC_c RL.handle + compLen E EC_c RL.finish ≤ Lbody :=
    (Nat.add_le_add (Nat.add_le_add hCL_I hCL_H) hCL_F).trans hLen
  have hpcCaps := nativeRC_pcCaps (cP := 5700)
    (dst := fsDst) (xI := xM) (xS := xM) (xF := xM)
    hN15 E EC RL cc hccS hFB hHB (by change 4 ≤ 2 ^ 192; norm_num)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; linarith)
    (by have := hDesLe Cd.Q; have := hSerLe Cd.R; linarith)
    (by have := hDesLe .bool; have := hSerLe .bool; linarith)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; omega)
    (by have := hDesLe Cd.Q; have := hSerLe Cd.R; omega)
    (by have := hDesLe .bool; have := hSerLe .bool; omega)
  exact compileRedB_tight_cap (N := N) (cP := 5700) (Lbody := Lbody) (Wtot := Wtot)
    (capB := capB) (capL := capL) (opW := fsOpWTight ℓ) E EC_c RL rc
    hN15 hN193 hwN hEW hECW hpcCaps
    ⟨(Nat.add_le_add_left (hCR_I.trans (Nat.mul_le_mul_left 32 hT1)) 4).trans (by omega),
     (Nat.add_le_add_left (hCR_H.trans (Nat.mul_le_mul_left 32 hT2)) 4).trans (by omega),
     (Nat.add_le_add_left (hCR_F.trans (Nat.mul_le_mul_left 32 hT3)) 4).trans (by omega)⟩
    hLen_c hWide (by omega) hCapL hCapB

/-- Generic 2-stage `Red2StaticCap` closer for FS reductions (`S` tier). -/
private theorem compileFs2Stage_tight {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl) (hrInLen : sLayPtPlainLen rIn ≤ 3500)
    (sc : SampCode I) (hscW : SampW (2 ^ 192) sc) (hscL : SampL 75 sc) (hscR : SampR 32 sc)
    (qc : QueryCode I) (U : I.Tag → Bool) (hQC : FsQCTightCaps U qc)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (hQueries : RedQueriesIn2 (fun g => U g = true) RL)
    {Lbody Wtot capB capL : ℕ}
    (hLen :
      tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.init +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handlePre +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.resume +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handlePost +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.chDone +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.finish ≤ Lbody)
    (hWide :
      (compLitW RL.init + compLitW RL.handlePre + compLitW RL.resume +
          compLitW RL.handlePost + compLitW RL.chDone + compLitW RL.finish) +
        (compOpW (fsOpWTight ℓ) RL.init + compOpW (fsOpWTight ℓ) RL.handlePre +
          compOpW (fsOpWTight ℓ) RL.resume + compOpW (fsOpWTight ℓ) RL.handlePost +
          compOpW (fsOpWTight ℓ) RL.chDone + compOpW (fsOpWTight ℓ) RL.finish) ≤ Wtot)
    (hCapL : 6 * 5701 + Lbody ≤ capL)
    (hCapB : 6 * 402 + 434 * (6 * 5701 + Lbody) + Wtot ≤ capB)
    (hLSmall : Lbody ≤ 10 ^ 9) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let rc := fsRatchet2StageRC rIn hrIn w hw0 n q E EC RL
    Red2StaticCap capB capL (compileRed2B 35 w E EC RL rc) := by
  intro E EC rc
  let N : ℕ := 2 ^ 192
  have hw64 : 64 ≤ w := hWin.1
  have hwN : w ≤ N := hWin.2.trans (by dsimp only [N]; norm_num)
  have hN15 : 15 ≤ N := by dsimp only [N]; norm_num
  have hN193 : N ≤ 2 ^ 193 := by dsimp only [N]; norm_num
  have hN512 : 512 ≤ N := by dsimp only [N]; norm_num
  have hPtN : ptBitsOf Pt ≤ N := hPt.trans hN512
  have hℓN : 8 * ℓ ≤ N := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by dsimp only [N]; norm_num)
  obtain ⟨hFB, hHB, _, _, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  let qcC := clampQueryCode U qc
  let EC_c : ExtCodeC (atomicFsOps ℓ Pt C encT) _ := asmExtCodeC sc qcC concreteCompMapCfmCode
  obtain ⟨hLI_eq, hCI_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.init hQueries.init
  obtain ⟨hLP_eq, hCP_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.handlePre hQueries.handlePre
  obtain ⟨hLC_eq, hCC_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.chDone hQueries.chDone
  obtain ⟨hLR_eq, hCR_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.resume hQueries.resume
  obtain ⟨hLO_eq, hCO_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.handlePost hQueries.handlePost
  obtain ⟨hLF_eq, hCF_eq⟩ := compileComp_asm_clamp_eq w E sc qc U RL.finish hQueries.finish
  have hTeq : compileRed2B 35 w E EC RL rc = compileRed2B 35 w E EC_c RL rc := by
    dsimp only [compileRed2B, compilePhase]; rw [hCI_eq, hCP_eq, hCC_eq, hCR_eq, hCO_eq, hCF_eq]
  rw [hTeq]
  have hER := fsEMF_sigParse_extR C encT hw64 (ℓ := ℓ) (Pt := Pt)
  have hEL := fsEMF_sigParse_extOpLen C encT hw64 (ℓ := ℓ) (Pt := Pt)
  have hEW := fsEMF_sigParse_extWOp_tight C encT hw64 hN15 hwN (ℓ := ℓ) (Pt := Pt)
  have hECW : ExtWC N EC_c :=
    asmExtWC sc qcC concreteCompMapCfmCode hN15 hscW hQC.qW (concreteCompMapCfmCode_W hN15)
  have hECL : TightAdviceCore.ExtCodeCLBy 75 (fun _ => 1100) EC_c :=
    asmExtCodeC_extCodeCLBy sc qcC hscL hQC.qL
  have hECR : ExtRC 32 EC_c :=
    asmExtRC sc qcC concreteCompMapCfmCode (by decide) hscR hQC.qR
      (concreteCompMapCfmCode_R (by decide))
  have hCL_I : compLen E EC_c RL.init ≤ tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.init :=
    compLen_le_tightCompLen hEL hECL RL.init
  have hCL_P : compLen E EC_c RL.handlePre ≤ tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handlePre :=
    compLen_le_tightCompLen hEL hECL RL.handlePre
  have hCL_C : compLen E EC_c RL.chDone ≤ tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.chDone :=
    compLen_le_tightCompLen hEL hECL RL.chDone
  have hCL_R : compLen E EC_c RL.resume ≤ tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.resume :=
    compLen_le_tightCompLen hEL hECL RL.resume
  have hCL_O : compLen E EC_c RL.handlePost ≤ tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handlePost :=
    compLen_le_tightCompLen hEL hECL RL.handlePost
  have hCL_F : compLen E EC_c RL.finish ≤ tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.finish :=
    compLen_le_tightCompLen hEL hECL RL.finish
  have hOp0 : ∀ o ra, fsOpLenTight o = 0 → E.opReq o ra ≤ ra := fs_sumInl_opReq0 _
  have hCR_I := compReq_le_tightCompLen (sL := 75) (qL := fun _ => 1100) E EC_c (fs_extR32 hER) hOp0 hECR (by decide) (fun _ => by decide) RL.init
  have hCR_P := compReq_le_tightCompLen (sL := 75) (qL := fun _ => 1100) E EC_c (fs_extR32 hER) hOp0 hECR (by decide) (fun _ => by decide) RL.handlePre
  have hCR_C := compReq_le_tightCompLen (sL := 75) (qL := fun _ => 1100) E EC_c (fs_extR32 hER) hOp0 hECR (by decide) (fun _ => by decide) RL.chDone
  have hCR_R := compReq_le_tightCompLen (sL := 75) (qL := fun _ => 1100) E EC_c (fs_extR32 hER) hOp0 hECR (by decide) (fun _ => by decide) RL.resume
  have hCR_O := compReq_le_tightCompLen (sL := 75) (qL := fun _ => 1100) E EC_c (fs_extR32 hER) hOp0 hECR (by decide) (fun _ => by decide) RL.handlePost
  have hCR_F := compReq_le_tightCompLen (sL := 75) (qL := fun _ => 1100) E EC_c (fs_extR32 hER) hOp0 hECR (by decide) (fun _ => by decide) RL.finish
  have hLenI_b : compLen E EC RL.init ≤ tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.init := by
    rw [hLI_eq]; exact hCL_I
  have hLenP_b : compLen E EC RL.handlePre ≤ tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handlePre := by
    rw [hLP_eq]; exact hCL_P
  have hLenC_b : compLen E EC RL.chDone ≤ tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.chDone := by
    rw [hLC_eq]; exact hCL_C
  have hLenR_b : compLen E EC RL.resume ≤ tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.resume := by
    rw [hLR_eq]; exact hCL_R
  have hLenO_b : compLen E EC RL.handlePost ≤ tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handlePost := by
    rw [hLO_eq]; exact hCL_O
  have hLenF_b : compLen E EC RL.finish ≤ tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.finish := by
    rw [hLF_eq]; exact hCL_F
  have hBigN : 5700 + 32 * 10 ^ 9 + 10000 ≤ N := by dsimp only [N]; norm_num
  have hT1 : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.init ≤ Lbody := by omega
  have hT2 : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handlePre ≤ Lbody := by omega
  have hT3 : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.resume ≤ Lbody := by omega
  have hT4 : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handlePost ≤ Lbody := by omega
  have hT5 : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.chDone ≤ Lbody := by omega
  have hT6 : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.finish ≤ Lbody := by omega
  have hLen_c : compLen E EC_c RL.init + compLen E EC_c RL.handlePre + compLen E EC_c RL.resume +
      compLen E EC_c RL.handlePost + compLen E EC_c RL.chDone + compLen E EC_c RL.finish ≤ Lbody := by
    have := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add hCL_I hCL_P) hCL_R) hCL_O) hCL_C) hCL_F
    exact this.trans hLen
  have hpc2 := fsRatchet2StageRC_pcCaps (q := q) rIn hrIn hrInLen hw0 hN15 hwN hN512 hPtN hℓN hFB hHB
    (by change 4 ≤ 2 ^ 192; norm_num) E EC RL
    ((Nat.add_le_add_left (hLenI_b.trans hT1) 5700).trans (by omega))
    ((Nat.add_le_add_left (hLenP_b.trans hT2) 5700).trans (by omega))
    ((Nat.add_le_add_left (hLenC_b.trans hT5) 5700).trans (by omega))
    ((Nat.add_le_add_left (hLenR_b.trans hT3) 5700).trans (by omega))
    ((Nat.add_le_add_left (hLenO_b.trans hT4) 5700).trans (by omega))
    ((Nat.add_le_add_left (hLenF_b.trans hT6) 5700).trans (by omega))
  have hpcAll : ∀ pc ∈ [rc.init, rc.pre, rc.cd, rc.res, rc.post, rc.fin],
      pc.pre.length + pc.suf.length ≤ 5700 ∧ wideSum N pc.pre + wideSum N pc.suf ≤ 0 ∧
        ∀ k ∈ pc.offs, k ≤ N := by
    intro pc hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hpc2.1.1, by have := hpc2.1.2.1; omega, hpc2.1.2.2⟩
    · exact ⟨hpc2.2.1.1, by have := hpc2.2.1.2.1; omega, hpc2.2.1.2.2⟩
    · exact ⟨hpc2.2.2.1.1, by have := hpc2.2.2.1.2.1; omega, hpc2.2.2.1.2.2⟩
    · exact ⟨hpc2.2.2.2.1.1, by have := hpc2.2.2.2.1.2.1; omega, hpc2.2.2.2.1.2.2⟩
    · exact ⟨hpc2.2.2.2.2.1.1, by have := hpc2.2.2.2.2.1.2.1; omega, hpc2.2.2.2.2.1.2.2⟩
    · exact ⟨hpc2.2.2.2.2.2.1, by have := hpc2.2.2.2.2.2.2.1; omega, hpc2.2.2.2.2.2.2.2⟩
  exact compileRed2B_tight_cap (N := N) (cP := 5700) (Lbody := Lbody) (Wtot := Wtot)
    (capB := capB) (capL := capL) (opW := fsOpWTight ℓ) E EC_c RL rc
    hN15 hN193 hwN hEW hECW hpcAll
    ⟨(Nat.add_le_add_left (hCR_I.trans (Nat.mul_le_mul_left 32 hT1)) 4).trans (by omega),
     (Nat.add_le_add_left (hCR_P.trans (Nat.mul_le_mul_left 32 hT2)) 4).trans (by omega),
     (Nat.add_le_add_left (hCR_C.trans (Nat.mul_le_mul_left 32 hT5)) 4).trans (by omega),
     (Nat.add_le_add_left (hCR_R.trans (Nat.mul_le_mul_left 32 hT3)) 4).trans (by omega),
     (Nat.add_le_add_left (hCR_O.trans (Nat.mul_le_mul_left 32 hT4)) 4).trans (by omega),
     (Nat.add_le_add_left (hCR_F.trans (Nat.mul_le_mul_left 32 hT6)) 4).trans (by omega)⟩
    hLen_c hWide (by omega) hCapL hCapB

private theorem reSampC_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ Δ : List (Ty S)} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (c : Comp O I Γ t) :
    reSampC f (c.renameM ρ) = (reSampC f c).renameM ρ := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => simp only [reSampC, Comp.renameM, ih1, ih2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [reSampC, Comp.renameM, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp only [reSampC, Comp.renameM, ih]

/-- Transfer `tightCompLen` / `compOpW` / `compLitW` across `fsLiftRest1` + `reSampC` + `renameM` + `elimDynComp`. -/
private theorem fsLiftAdv_elimDyn_renameM_bounds {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn J)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ρ : ∀ ⦃u⦄, Var (Γ ++ [IdsT ℓ Pt]) u → Var Δ u)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) J Γ t) :
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) W
    let cL := Comp.inlR _ (padRestL ℓ Pt W fsCov)
      (liftC (reSampI J f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (fsTblAdv ℓ Pt C encT W) (noStbl (reSampI J f))
        (reSampC f ((elimDynComp (pureOpLiftFs ℓ Pt C encT) c).renameM ρ)))
    tightCompLen fsOpLenTight 75 (fun _ => 1100) cL ≤
      liftCompLen J (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl J) (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c ∧
    compOpW (fsOpWTight ℓ) cL ≤ compOpW (dynOpW (fsOpWTight ℓ)) c ∧
    compLitW cL ≤ 3 * compLitW c := by
  intro pe cL
  have h1 : tightCompLen fsOpLenTight 75 (fun _ => 1100) cL ≤
      liftCompLen (reSampI J f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (fsTblAdv ℓ Pt C encT W) (noStbl (reSampI J f)) fsOpLenTight 75 (fun _ => 1100)
        (reSampC f ((elimDynComp (pureOpLiftFs ℓ Pt C encT) c).renameM ρ)) := by
    dsimp only [cL]
    rw [tightCompLen_inlR]
    exact tightCompLen_liftC_le _ _ _ _ _ _ _ (fsTbl_postLen6 _ _) _
  rw [reSampC_renameM, liftCompLen_renameM] at h1
  have hreL : ∀ {Γ' u} (cm : Comp (atomicFsOps ℓ Pt C encT) J Γ' u),
      liftCompLen (reSampI J f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (fsTblAdv ℓ Pt C encT W) (noStbl (reSampI J f)) fsOpLenTight 75 (fun _ => 1100)
        (reSampC f cm) =
      liftCompLen J (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (fsTbl ℓ Pt pe C encT) (noStbl J) fsOpLenTight 75 (fun _ => 1100) cm := by
    intro Γ' u cm
    induction cm with
    | ret _ | sample _ _ | query _ _ => rfl
    | bind _ _ ih1 ih2 => dsimp only [reSampC, liftCompLen]; rw [ih1, ih2]
    | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        dsimp only [reSampC, liftCompLen]; rw [ih1, ih2]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => dsimp only [reSampC, liftCompLen]; rw [ih]
  rw [hreL] at h1
  have h2 := liftCompLen_elimDynComp_le (pureOpLiftFs ℓ Pt C encT) J
    (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTbl ℓ Pt pe C encT) (noStbl J) fsOpLenTight 75
    (fun _ => 1100) (pureOpLiftFs_hPure pe) pureOpLiftFs_hSerLen pureOpLiftFs_hCatLen c
  have h2' : liftCompLen J (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl J) (dynOpLen fsOpLenTight) 75
      (dynTagQL J (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTbl ℓ Pt pe C encT) (noStbl J)
        (fun _ => 1100)) c ≤
      liftCompLen J (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl J) (dynOpLen fsOpLenTight) 75
        (fun _ => 1100) c :=
    liftCompLen_mono _ _ _ _ (fun _ => le_rfl) le_rfl (fun g => by
      rcases g with ⟨o | _, h⟩ | _
      · exact le_rfl
      · exact nomatch h
      · exact le_rfl) c
  refine ⟨h1.trans (h2.trans h2'), ?_, ?_⟩
  · dsimp only [cL]
    rw [compOpW_inlR]
    exact (compOpW_liftC_le _ _ _ _ _ (fsTbl_postOpW0 _ _) _).trans
      (by rw [compOpW_reSampC, compOpW_renameM]
          exact compOpW_elimDynComp_le _ _ pureOpLiftFs_hSerW pureOpLiftFs_hCatW c)
  · dsimp only [cL]
    rw [compLitW_inlR]
    exact (compLitW_liftC_le' _ _ _ _ (fsTbl_postLitW0 _) _).trans
      (by rw [compLitW_reSampC, compLitW_renameM',
              compLitW_elimDynComp_eq' _ pureOpLiftFs_hSerLit pureOpLiftFs_hCatLit])

/-- Transfer `tightCompLen` / `compOpW` / `compLitW` across `fsLiftCoin2R` + `reSampC` + `renameM` + `elimDynComp`. -/
private theorem fsLiftCoin_elimDyn_renameM_bounds {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hw0 : 0 < w)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ρ : ∀ ⦃u⦄, Var (Γ ++ [IdsT ℓ Pt]) u → Var Δ u)
    {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t) :
    let pe := primEmbR (sessPrimSpec ℓ Pt)
    let f := fsSampFn ℓ Pt w hw0
    let cL := Comp.inlR _ (padRestC ℓ Pt fsCov)
      (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
        (fsTblCoin ℓ Pt C encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw0))
        (reSampC f ((elimDynComp (pureOpLiftFs ℓ Pt C encT) c).renameM ρ)))
    tightCompLen fsOpLenTight 75 (fun _ => 1100) cL ≤
      liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (coinOnlyBaseIface ℓ Pt))
        (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c ∧
    compOpW (fsOpWTight ℓ) cL ≤ compOpW (dynOpW (fsOpWTight ℓ)) c ∧
    compLitW cL ≤ 3 * compLitW c := by
  intro pe f cL
  have h1 : tightCompLen fsOpLenTight 75 (fun _ => 1100) cL ≤
      liftCompLen (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
        (fsTblCoin ℓ Pt C encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw0)) fsOpLenTight 75
        (fun _ => 1100) (reSampC f ((elimDynComp (pureOpLiftFs ℓ Pt C encT) c).renameM ρ)) := by
    dsimp only [cL]
    rw [tightCompLen_inlR]
    exact tightCompLen_liftC_le _ _ _ _ _ _ _ (fsTbl_postLen6 _ _) _
  rw [reSampC_renameM, liftCompLen_renameM] at h1
  have hreL : ∀ {Γ' u} (cm : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ' u),
      liftCompLen (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
        (fsTblCoin ℓ Pt C encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw0)) fsOpLenTight 75
        (fun _ => 1100) (reSampC f cm) =
      liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (fsTbl ℓ Pt pe C encT) (noStbl (coinOnlyBaseIface ℓ Pt)) fsOpLenTight 75 (fun _ => 1100) cm := by
    intro Γ' u cm
    induction cm with
    | ret _ | sample _ _ | query _ _ => rfl
    | bind _ _ ih1 ih2 => dsimp only [reSampC, liftCompLen]; rw [ih1, ih2]
    | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        dsimp only [reSampC, liftCompLen]; rw [ih1, ih2]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => dsimp only [reSampC, liftCompLen]; rw [ih]
  rw [hreL] at h1
  have h2 := liftCompLen_elimDynComp_le (pureOpLiftFs ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt)
    (coinEmb (sessPrimSpec ℓ Pt)) (fsTbl ℓ Pt pe C encT) (noStbl (coinOnlyBaseIface ℓ Pt))
    fsOpLenTight 75 (fun _ => 1100) (pureOpLiftFs_hPure pe) pureOpLiftFs_hSerLen
    pureOpLiftFs_hCatLen c
  have h2' : liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (coinOnlyBaseIface ℓ Pt))
      (dynOpLen fsOpLenTight) 75
      (dynTagQL (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (fsTbl ℓ Pt pe C encT) (noStbl (coinOnlyBaseIface ℓ Pt)) (fun _ => 1100)) c ≤
      liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (coinOnlyBaseIface ℓ Pt))
        (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c :=
    liftCompLen_mono _ _ _ _ (fun _ => le_rfl) le_rfl (fun g => by
      rcases g with ⟨o | _, h⟩ | _
      · exact le_rfl
      · exact nomatch h
      · exact le_rfl) c
  refine ⟨h1.trans (h2.trans h2'), ?_, ?_⟩
  · dsimp only [cL]
    rw [compOpW_inlR]
    exact (compOpW_liftC_le _ _ _ _ _ (fsTbl_postOpW0 _ _) _).trans
      (by rw [compOpW_reSampC, compOpW_renameM]
          exact compOpW_elimDynComp_le _ _ pureOpLiftFs_hSerW pureOpLiftFs_hCatW c)
  · dsimp only [cL]
    rw [compLitW_inlR]
    exact (compLitW_liftC_le' _ _ _ _ (fsTbl_postLitW0 _) _).trans
      (by rw [compLitW_reSampC, compLitW_renameM',
              compLitW_elimDynComp_eq' _ pureOpLiftFs_hSerLit pureOpLiftFs_hCatLit])

/-- Transfer `tightCompLen` / `compOpW` / `compLitW` across `fsLiftRest1` + `reSampC` + `renameM` (no `elimDynComp`). -/
private theorem fsLiftAdv_static_renameM_bounds {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn J)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t) :
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) W
    let cL := Comp.inlR _ (padRestL ℓ Pt W fsCov)
      (liftC (reSampI J f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (fsTblAdv ℓ Pt C encT W) (noStbl (reSampI J f))
        (reSampC f (c.renameM ρ)))
    tightCompLen fsOpLenTight 75 (fun _ => 1100) cL ≤
      liftCompLen J (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (fsTbl ℓ Pt pe C encT) (noStbl J) fsOpLenTight 75 (fun _ => 1100) c ∧
    compOpW (fsOpWTight ℓ) cL ≤ compOpW (fsOpWTight ℓ) c ∧
    compLitW cL ≤ 3 * compLitW c := by
  intro pe cL
  have h1 : tightCompLen fsOpLenTight 75 (fun _ => 1100) cL ≤
      liftCompLen (reSampI J f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (fsTblAdv ℓ Pt C encT W) (noStbl (reSampI J f)) fsOpLenTight 75 (fun _ => 1100)
        (reSampC f (c.renameM ρ)) := by
    dsimp only [cL]
    rw [tightCompLen_inlR]
    exact tightCompLen_liftC_le _ _ _ _ _ _ _ (fsTbl_postLen6 _ _) _
  rw [reSampC_renameM, liftCompLen_renameM] at h1
  have hreL : ∀ {Γ' u} (cm : Comp (atomicFsOps ℓ Pt C encT) J Γ' u),
      liftCompLen (reSampI J f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (fsTblAdv ℓ Pt C encT W) (noStbl (reSampI J f)) fsOpLenTight 75 (fun _ => 1100)
        (reSampC f cm) =
      liftCompLen J (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (fsTbl ℓ Pt pe C encT) (noStbl J) fsOpLenTight 75 (fun _ => 1100) cm := by
    intro Γ' u cm
    induction cm with
    | ret _ | sample _ _ | query _ _ => rfl
    | bind _ _ ih1 ih2 => dsimp only [reSampC, liftCompLen]; rw [ih1, ih2]
    | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        dsimp only [reSampC, liftCompLen]; rw [ih1, ih2]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => dsimp only [reSampC, liftCompLen]; rw [ih]
  rw [hreL] at h1
  refine ⟨h1, ?_, ?_⟩
  · dsimp only [cL]
    rw [compOpW_inlR]
    exact (compOpW_liftC_le _ _ _ _ _ (fsTbl_postOpW0 _ _) _).trans
      (by rw [compOpW_reSampC, compOpW_renameM])
  · dsimp only [cL]
    rw [compLitW_inlR]
    exact (compLitW_liftC_le' _ _ _ _ (fsTbl_postLitW0 _) _).trans
      (by rw [compLitW_reSampC, compLitW_renameM'])

private theorem fsLiftAdv_elimDynRed_bounds {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ιW κ : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn J)
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) J G Cd rIn aIn .bool .bool) :
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) W
    let RL := fsLiftRest1 ℓ Pt C encT W (reSampI J f)
      (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) R))
    let fL := fun {Γ t} (c : Comp _ J Γ t) =>
      liftCompLen J (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl J) (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c
    tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.init +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handle +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.finish ≤
      fL R.init + fL R.handle + fL R.finish + 500 ∧
    (compLitW RL.init + compLitW RL.handle + compLitW RL.finish) +
        (compOpW (fsOpWTight ℓ) RL.init + compOpW (fsOpWTight ℓ) RL.handle +
          compOpW (fsOpWTight ℓ) RL.finish) ≤
      3 * (compLitW R.init + compLitW R.handle + compLitW R.finish) +
        (compOpW (dynOpW (fsOpWTight ℓ)) R.init + compOpW (dynOpW (fsOpWTight ℓ)) R.handle +
          compOpW (dynOpW (fsOpWTight ℓ)) R.finish) := by
  intro pe RL fL
  have hreL : ∀ {Γ' u} (cm : Comp (atomicFsOps ℓ Pt C encT) J Γ' u),
      liftCompLen (reSampI J f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (fsTblAdv ℓ Pt C encT W) (noStbl (reSampI J f)) fsOpLenTight 75 (fun _ => 1100)
        (reSampC f cm) =
      liftCompLen J (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (fsTbl ℓ Pt pe C encT) (noStbl J) fsOpLenTight 75 (fun _ => 1100) cm := by
    intro Γ' u cm
    induction cm with
    | ret _ | sample _ _ | query _ _ => rfl
    | bind _ _ ih1 ih2 => dsimp only [reSampC, liftCompLen]; rw [ih1, ih2]
    | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        dsimp only [reSampC, liftCompLen]; rw [ih1, ih2]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => dsimp only [reSampC, liftCompLen]; rw [ih]
  have hStep : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t),
      let cL := Comp.inlR _ (padRestL ℓ Pt W fsCov)
        (liftC (reSampI J f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (fsTblAdv ℓ Pt C encT W) (noStbl (reSampI J f)) (reSampC f c))
      tightCompLen fsOpLenTight 75 (fun _ => 1100) cL ≤
        liftCompLen J (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (fsTbl ℓ Pt pe C encT) (noStbl J) fsOpLenTight 75 (fun _ => 1100) c ∧
      compOpW (fsOpWTight ℓ) cL ≤ compOpW (fsOpWTight ℓ) c ∧
      compLitW cL ≤ 3 * compLitW c := by
    intro Γ t c cL
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [cL]; rw [tightCompLen_inlR]
      exact (tightCompLen_liftC_le _ _ _ _ _ _ _ (fsTbl_postLen6 _ _) _).trans (le_of_eq (hreL c))
    · dsimp only [cL]; rw [compOpW_inlR]
      exact (compOpW_liftC_le _ _ _ _ _ (fsTbl_postOpW0 _ _) _).trans (le_of_eq (compOpW_reSampC f _ c))
    · dsimp only [cL]; rw [compLitW_inlR]
      exact (compLitW_liftC_le' _ _ _ _ (fsTbl_postLitW0 _) _).trans (by rw [compLitW_reSampC])
  have hElim : ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) J Γ t),
      liftCompLen J (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (fsTbl ℓ Pt pe C encT) (noStbl J) fsOpLenTight 75 (fun _ => 1100)
        (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) ≤ fL c ∧
      compOpW (fsOpWTight ℓ) (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) ≤
        compOpW (dynOpW (fsOpWTight ℓ)) c ∧
      compLitW (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) = compLitW c := by
    intro Γ t c
    have h2 := liftCompLen_elimDynComp_le (pureOpLiftFs ℓ Pt C encT) J
      (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTbl ℓ Pt pe C encT) (noStbl J) fsOpLenTight 75
      (fun _ => 1100) (pureOpLiftFs_hPure pe) pureOpLiftFs_hSerLen pureOpLiftFs_hCatLen c
    have h2' := liftCompLen_mono J (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl J) (opL₁ := dynOpLen fsOpLenTight)
      (sL₁ := 75)
      (qL₁ := Computational.Proofs.WordRAM.Session.TightAdviceMacro.dynTagQL J
        (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTbl ℓ Pt pe C encT) (noStbl J) (fun _ => 1100))
      (qL₂ := fun _ => 1100) (fun _ => le_rfl) le_rfl (fun g => by
        rcases g with ⟨o | _, h⟩ | _
        · exact le_rfl
        · exact nomatch h
        · exact le_rfl) c
    exact ⟨h2.trans h2',
      compOpW_elimDynComp_le _ _ pureOpLiftFs_hSerW pureOpLiftFs_hCatW c,
      compLitW_elimDynComp_eq' _ pureOpLiftFs_hSerLit pureOpLiftFs_hCatLit c⟩
  obtain ⟨hLI, hWI, hLitI⟩ := hStep (elimDynRed (pureOpLiftFs ℓ Pt C encT) R).init
  obtain ⟨hLH, hWH, hLitH⟩ := hStep (elimDynRed (pureOpLiftFs ℓ Pt C encT) R).handle
  obtain ⟨hLF, hWF, hLitF⟩ := hStep (elimDynRed (pureOpLiftFs ℓ Pt C encT) R).finish
  obtain ⟨hEI, hEWI, hELitI⟩ := hElim R.init
  obtain ⟨hEH, hEWH, hELitH⟩ := hElim R.handle
  obtain ⟨hEF, hEWF, hELitF⟩ := hElim R.finish
  have hRI : liftCompLen J (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTbl ℓ Pt pe C encT) (noStbl J)
      fsOpLenTight 75 (fun _ => 1100) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R).init ≤ fL R.init + 150 := by
    dsimp only [elimDynRed, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      tightExprLen]; rw [liftCompLen_renameM]; simp only [Bool.and_true, ↓reduceIte]; omega
  have hRH : liftCompLen J (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTbl ℓ Pt pe C encT) (noStbl J)
      fsOpLenTight 75 (fun _ => 1100) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R).handle ≤ fL R.handle + 200 := by
    dsimp only [elimDynRed, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      tightExprLen]; rw [liftCompLen_renameM]; simp only [Bool.and_true, ↓reduceIte]; omega
  have hRF : liftCompLen J (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTbl ℓ Pt pe C encT) (noStbl J)
      fsOpLenTight 75 (fun _ => 1100) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R).finish ≤ fL R.finish + 150 := by
    dsimp only [elimDynRed, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      tightExprLen]; rw [liftCompLen_renameM]; simp only [↓reduceIte]; omega
  have hWRI : compOpW (fsOpWTight ℓ) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R).init ≤
      compOpW (dynOpW (fsOpWTight ℓ)) R.init := by
    dsimp only [elimDynRed, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3]; rw [compOpW_renameM]; omega
  have hWRH : compOpW (fsOpWTight ℓ) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R).handle ≤
      compOpW (dynOpW (fsOpWTight ℓ)) R.handle := by
    dsimp only [elimDynRed, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3]; rw [compOpW_renameM]; omega
  have hWRF : compOpW (fsOpWTight ℓ) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R).finish ≤
      compOpW (dynOpW (fsOpWTight ℓ)) R.finish := by
    dsimp only [elimDynRed, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3]; rw [compOpW_renameM]; omega
  have hLitRI : compLitW (elimDynRed (pureOpLiftFs ℓ Pt C encT) R).init = compLitW R.init := by
    dsimp only [elimDynRed, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3]; rw [compLitW_renameM']; omega
  have hLitRH : compLitW (elimDynRed (pureOpLiftFs ℓ Pt C encT) R).handle = compLitW R.handle := by
    dsimp only [elimDynRed, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3]; rw [compLitW_renameM']; omega
  have hLitRF : compLitW (elimDynRed (pureOpLiftFs ℓ Pt C encT) R).finish = compLitW R.finish := by
    dsimp only [elimDynRed, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3]; rw [compLitW_renameM']; omega
  have hLI' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.init ≤ fL R.init + 150 := hLI.trans hRI
  have hLH' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handle ≤ fL R.handle + 200 := hLH.trans hRH
  have hLF' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.finish ≤ fL R.finish + 150 := hLF.trans hRF
  have hWI' : compOpW (fsOpWTight ℓ) RL.init ≤ compOpW (dynOpW (fsOpWTight ℓ)) R.init := hWI.trans hWRI
  have hWH' : compOpW (fsOpWTight ℓ) RL.handle ≤ compOpW (dynOpW (fsOpWTight ℓ)) R.handle := hWH.trans hWRH
  have hWF' : compOpW (fsOpWTight ℓ) RL.finish ≤ compOpW (dynOpW (fsOpWTight ℓ)) R.finish := hWF.trans hWRF
  have hLitI' : compLitW RL.init ≤ 3 * compLitW R.init := hLitRI ▸ hLitI
  have hLitH' : compLitW RL.handle ≤ 3 * compLitW R.handle := hLitRH ▸ hLitH
  have hLitF' : compLitW RL.finish ≤ 3 * compLitW R.finish := hLitRF ▸ hLitF
  exact ⟨by omega, by omega⟩

private theorem fsLiftSlot_elimDynRed2_bounds {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hw0 : 0 < w)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) G Cd rIn aIn .bool .unit .unit .bool) :
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R))
    let fL := fun {Γ t} (c : Comp _ (slotOtccaTargetIface ℓ Pt) Γ t) =>
      liftCompLen (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (slotOtccaTargetIface ℓ Pt)) (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c
    tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.init +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handlePre +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.resume +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handlePost +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.chDone +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.finish ≤
      fL R.init + fL R.handlePre + fL R.resume + fL R.handlePost + fL R.chDone + fL R.finish + 1500 ∧
    (compLitW RL.init + compLitW RL.handlePre + compLitW RL.resume +
          compLitW RL.handlePost + compLitW RL.chDone + compLitW RL.finish) +
        (compOpW (fsOpWTight ℓ) RL.init + compOpW (fsOpWTight ℓ) RL.handlePre +
          compOpW (fsOpWTight ℓ) RL.resume + compOpW (fsOpWTight ℓ) RL.handlePost +
          compOpW (fsOpWTight ℓ) RL.chDone + compOpW (fsOpWTight ℓ) RL.finish) ≤
      3 * (compLitW R.init + compLitW R.handlePre + compLitW R.resume +
            compLitW R.handlePost + compLitW R.chDone + compLitW R.finish) +
        (compOpW (dynOpW (fsOpWTight ℓ)) R.init + compOpW (dynOpW (fsOpWTight ℓ)) R.handlePre +
          compOpW (dynOpW (fsOpWTight ℓ)) R.resume + compOpW (dynOpW (fsOpWTight ℓ)) R.handlePost +
          compOpW (dynOpW (fsOpWTight ℓ)) R.chDone + compOpW (dynOpW (fsOpWTight ℓ)) R.finish) := by
  intro pe RL fL
  let f := fsSampFn ℓ Pt w hw0
  have hreL : ∀ {Γ' u} (cm : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ' u),
      liftCompLen (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0)) fsOpLenTight 75 (fun _ => 1100)
        (reSampC f cm) =
      liftCompLen (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTbl ℓ Pt pe C encT) (noStbl (slotOtccaTargetIface ℓ Pt)) fsOpLenTight 75 (fun _ => 1100) cm := by
    intro Γ' u cm
    induction cm with
    | ret _ | sample _ _ | query _ _ => rfl
    | bind _ _ ih1 ih2 => dsimp only [reSampC, liftCompLen]; rw [ih1, ih2]
    | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        dsimp only [reSampC, liftCompLen]; rw [ih1, ih2]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => dsimp only [reSampC, liftCompLen]; rw [ih]
  have hStep : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t),
      let cL := Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0)) (reSampC f c))
      tightCompLen fsOpLenTight 75 (fun _ => 1100) cL ≤
        liftCompLen (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTbl ℓ Pt pe C encT) (noStbl (slotOtccaTargetIface ℓ Pt)) fsOpLenTight 75 (fun _ => 1100) c ∧
      compOpW (fsOpWTight ℓ) cL ≤ compOpW (fsOpWTight ℓ) c ∧
      compLitW cL ≤ 3 * compLitW c := by
    intro Γ t c cL
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [cL]; rw [tightCompLen_inlR]
      exact (tightCompLen_liftC_le _ _ _ _ _ _ _ (fsTbl_postLen6 _ _) _).trans (le_of_eq (hreL c))
    · dsimp only [cL]; rw [compOpW_inlR]
      exact (compOpW_liftC_le _ _ _ _ _ (fsTbl_postOpW0 _ _) _).trans (le_of_eq (compOpW_reSampC f _ c))
    · dsimp only [cL]; rw [compLitW_inlR]
      exact (compLitW_liftC_le' _ _ _ _ (fsTbl_postLitW0 _) _).trans (by rw [compLitW_reSampC])
  have hElim : ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      liftCompLen (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTbl ℓ Pt pe C encT) (noStbl (slotOtccaTargetIface ℓ Pt)) fsOpLenTight 75 (fun _ => 1100)
        (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) ≤ fL c ∧
      compOpW (fsOpWTight ℓ) (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) ≤
        compOpW (dynOpW (fsOpWTight ℓ)) c ∧
      compLitW (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) = compLitW c := by
    intro Γ t c
    have h2 := liftCompLen_elimDynComp_le (pureOpLiftFs ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (fsTbl ℓ Pt pe C encT)
      (noStbl (slotOtccaTargetIface ℓ Pt)) fsOpLenTight 75
      (fun _ => 1100) (pureOpLiftFs_hPure pe) pureOpLiftFs_hSerLen pureOpLiftFs_hCatLen c
    have h2' := liftCompLen_mono (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (slotOtccaTargetIface ℓ Pt)) (opL₁ := dynOpLen fsOpLenTight)
      (sL₁ := 75)
      (qL₁ := Computational.Proofs.WordRAM.Session.TightAdviceMacro.dynTagQL (slotOtccaTargetIface ℓ Pt)
        (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (fsTbl ℓ Pt pe C encT)
        (noStbl (slotOtccaTargetIface ℓ Pt)) (fun _ => 1100))
      (qL₂ := fun _ => 1100) (fun _ => le_rfl) le_rfl (fun g => by
        rcases g with ⟨o | _, h⟩ | _
        · exact le_rfl
        · exact nomatch h
        · exact le_rfl) c
    exact ⟨h2.trans h2',
      compOpW_elimDynComp_le _ _ pureOpLiftFs_hSerW pureOpLiftFs_hCatW c,
      compLitW_elimDynComp_eq' _ pureOpLiftFs_hSerLit pureOpLiftFs_hCatLit c⟩
  obtain ⟨hLI, hWI, hLitI⟩ := hStep (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).init
  obtain ⟨hLP, hWP, hLitP⟩ := hStep (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).handlePre
  obtain ⟨hLC, hWC, hLitC⟩ := hStep (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).chDone
  obtain ⟨hLR, hWR, hLitR⟩ := hStep (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).resume
  obtain ⟨hLO, hWO, hLitO⟩ := hStep (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).handlePost
  obtain ⟨hLF, hWF, hLitF⟩ := hStep (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).finish
  obtain ⟨hEI, hEWI, hELitI⟩ := hElim R.init
  obtain ⟨hEP, hEWP, hELitP⟩ := hElim R.handlePre
  obtain ⟨hEC, hEWC, hELitC⟩ := hElim R.chDone
  obtain ⟨hER, hEWR, hELitR⟩ := hElim R.resume
  obtain ⟨hEO, hEWO, hELitO⟩ := hElim R.handlePost
  obtain ⟨hEF, hEWF, hELitF⟩ := hElim R.finish
  have hLI' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.init ≤ fL R.init + 200 :=
    hLI.trans (by dsimp only [elimDynRed2, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, tightExprLen]; rw [liftCompLen_renameM]; simp only [Bool.and_true, ↓reduceIte]; omega)
  have hLP' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handlePre ≤ fL R.handlePre + 400 :=
    hLP.trans (by dsimp only [elimDynRed2, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, tightExprLen]; rw [liftCompLen_renameM]; simp only [Bool.and_true, ↓reduceIte]; omega)
  have hLC' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.chDone ≤ fL R.chDone + 150 :=
    hLC.trans (by dsimp only [elimDynRed2, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, tightExprLen]; rw [liftCompLen_renameM]; simp only [↓reduceIte]; omega)
  have hLR' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.resume ≤ fL R.resume + 400 :=
    hLR.trans (by dsimp only [elimDynRed2, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, tightExprLen]; rw [liftCompLen_renameM]; simp only [Bool.and_true, ↓reduceIte]; omega)
  have hLO' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handlePost ≤ fL R.handlePost + 200 :=
    hLO.trans (by dsimp only [elimDynRed2, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, tightExprLen]; rw [liftCompLen_renameM]; simp only [Bool.and_true, ↓reduceIte]; omega)
  have hLF' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.finish ≤ fL R.finish + 150 :=
    hLF.trans (by dsimp only [elimDynRed2, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, tightExprLen]; rw [liftCompLen_renameM]; simp only [↓reduceIte]; omega)
  have hWI' : compOpW (fsOpWTight ℓ) RL.init ≤ compOpW (dynOpW (fsOpWTight ℓ)) R.init :=
    hWI.trans (by dsimp only [elimDynRed2, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compOpW_renameM]; omega)
  have hWP' : compOpW (fsOpWTight ℓ) RL.handlePre ≤ compOpW (dynOpW (fsOpWTight ℓ)) R.handlePre :=
    hWP.trans (by dsimp only [elimDynRed2, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compOpW_renameM]; omega)
  have hWC' : compOpW (fsOpWTight ℓ) RL.chDone ≤ compOpW (dynOpW (fsOpWTight ℓ)) R.chDone :=
    hWC.trans (by dsimp only [elimDynRed2, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compOpW_renameM]; omega)
  have hWR' : compOpW (fsOpWTight ℓ) RL.resume ≤ compOpW (dynOpW (fsOpWTight ℓ)) R.resume :=
    hWR.trans (by dsimp only [elimDynRed2, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compOpW_renameM]; omega)
  have hWO' : compOpW (fsOpWTight ℓ) RL.handlePost ≤ compOpW (dynOpW (fsOpWTight ℓ)) R.handlePost :=
    hWO.trans (by dsimp only [elimDynRed2, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compOpW_renameM]; omega)
  have hWF' : compOpW (fsOpWTight ℓ) RL.finish ≤ compOpW (dynOpW (fsOpWTight ℓ)) R.finish :=
    hWF.trans (by dsimp only [elimDynRed2, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compOpW_renameM]; omega)
  have hLitI' : compLitW RL.init ≤ 3 * compLitW R.init :=
    hLitI.trans (by dsimp only [elimDynRed2, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compLitW_renameM']; omega)
  have hLitP' : compLitW RL.handlePre ≤ 3 * compLitW R.handlePre :=
    hLitP.trans (by dsimp only [elimDynRed2, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compLitW_renameM']; omega)
  have hLitC' : compLitW RL.chDone ≤ 3 * compLitW R.chDone :=
    hLitC.trans (by dsimp only [elimDynRed2, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compLitW_renameM']; omega)
  have hLitR' : compLitW RL.resume ≤ 3 * compLitW R.resume :=
    hLitR.trans (by dsimp only [elimDynRed2, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compLitW_renameM']; omega)
  have hLitO' : compLitW RL.handlePost ≤ 3 * compLitW R.handlePost :=
    hLitO.trans (by dsimp only [elimDynRed2, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compLitW_renameM']; omega)
  have hLitF' : compLitW RL.finish ≤ 3 * compLitW R.finish :=
    hLitF.trans (by dsimp only [elimDynRed2, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compLitW_renameM']; omega)
  exact ⟨by omega, by omega⟩

private theorem fsLiftCoin_elimDynRed2_bounds {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hw0 : 0 < w)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      G Cd rIn aIn .bool .unit .unit .bool) :
    let pe := primEmbR (sessPrimSpec ℓ Pt)
    let RL := fsLiftCoin2R ℓ Pt C encT w hw0
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R))
    let fL := fun {Γ t} (c : Comp _ (coinOnlyBaseIface ℓ Pt) Γ t) =>
      liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (coinOnlyBaseIface ℓ Pt))
        (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c
    tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.init +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handlePre +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.resume +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handlePost +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.chDone +
        tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.finish ≤
      fL R.init + fL R.handlePre + fL R.resume + fL R.handlePost + fL R.chDone + fL R.finish + 1500 ∧
    (compLitW RL.init + compLitW RL.handlePre + compLitW RL.resume +
          compLitW RL.handlePost + compLitW RL.chDone + compLitW RL.finish) +
        (compOpW (fsOpWTight ℓ) RL.init + compOpW (fsOpWTight ℓ) RL.handlePre +
          compOpW (fsOpWTight ℓ) RL.resume + compOpW (fsOpWTight ℓ) RL.handlePost +
          compOpW (fsOpWTight ℓ) RL.chDone + compOpW (fsOpWTight ℓ) RL.finish) ≤
      3 * (compLitW R.init + compLitW R.handlePre + compLitW R.resume +
            compLitW R.handlePost + compLitW R.chDone + compLitW R.finish) +
        (compOpW (dynOpW (fsOpWTight ℓ)) R.init + compOpW (dynOpW (fsOpWTight ℓ)) R.handlePre +
          compOpW (dynOpW (fsOpWTight ℓ)) R.resume + compOpW (dynOpW (fsOpWTight ℓ)) R.handlePost +
          compOpW (dynOpW (fsOpWTight ℓ)) R.chDone + compOpW (dynOpW (fsOpWTight ℓ)) R.finish) := by
  intro pe RL fL
  let f := fsSampFn ℓ Pt w hw0
  have hreL : ∀ {Γ' u} (cm : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ' u),
      liftCompLen (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
        (fsTblCoin ℓ Pt C encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw0)) fsOpLenTight 75
        (fun _ => 1100) (reSampC f cm) =
      liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (fsTbl ℓ Pt pe C encT) (noStbl (coinOnlyBaseIface ℓ Pt)) fsOpLenTight 75 (fun _ => 1100) cm := by
    intro Γ' u cm
    induction cm with
    | ret _ | sample _ _ | query _ _ => rfl
    | bind _ _ ih1 ih2 => dsimp only [reSampC, liftCompLen]; rw [ih1, ih2]
    | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        dsimp only [reSampC, liftCompLen]; rw [ih1, ih2]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => dsimp only [reSampC, liftCompLen]; rw [ih]
  have hStep : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t),
      let cL := Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTblCoin ℓ Pt C encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw0)) (reSampC f c))
      tightCompLen fsOpLenTight 75 (fun _ => 1100) cL ≤
        liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTbl ℓ Pt pe C encT) (noStbl (coinOnlyBaseIface ℓ Pt)) fsOpLenTight 75 (fun _ => 1100) c ∧
      compOpW (fsOpWTight ℓ) cL ≤ compOpW (fsOpWTight ℓ) c ∧
      compLitW cL ≤ 3 * compLitW c := by
    intro Γ t c cL
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [cL]; rw [tightCompLen_inlR]
      exact (tightCompLen_liftC_le _ _ _ _ _ _ _ (fsTbl_postLen6 _ _) _).trans (le_of_eq (hreL c))
    · dsimp only [cL]; rw [compOpW_inlR]
      exact (compOpW_liftC_le _ _ _ _ _ (fsTbl_postOpW0 _ _) _).trans (le_of_eq (compOpW_reSampC f _ c))
    · dsimp only [cL]; rw [compLitW_inlR]
      exact (compLitW_liftC_le' _ _ _ _ (fsTbl_postLitW0 _) _).trans (by rw [compLitW_reSampC])
  have hElim : ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t),
      liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (fsTbl ℓ Pt pe C encT) (noStbl (coinOnlyBaseIface ℓ Pt)) fsOpLenTight 75 (fun _ => 1100)
        (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) ≤ fL c ∧
      compOpW (fsOpWTight ℓ) (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) ≤
        compOpW (dynOpW (fsOpWTight ℓ)) c ∧
      compLitW (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) = compLitW c := by
    intro Γ t c
    have h2 := liftCompLen_elimDynComp_le (pureOpLiftFs ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt)
      (coinEmb (sessPrimSpec ℓ Pt)) (fsTbl ℓ Pt pe C encT) (noStbl (coinOnlyBaseIface ℓ Pt))
      fsOpLenTight 75 (fun _ => 1100) (pureOpLiftFs_hPure pe) pureOpLiftFs_hSerLen
      pureOpLiftFs_hCatLen c
    have h2' := liftCompLen_mono (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (coinOnlyBaseIface ℓ Pt))
      (opL₁ := dynOpLen fsOpLenTight) (sL₁ := 75)
      (qL₁ := Computational.Proofs.WordRAM.Session.TightAdviceMacro.dynTagQL
        (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (fsTbl ℓ Pt pe C encT) (noStbl (coinOnlyBaseIface ℓ Pt)) (fun _ => 1100))
      (qL₂ := fun _ => 1100)
      (fun _ => le_rfl) le_rfl (fun g => by
        rcases g with ⟨o | _, h⟩ | _
        · exact le_rfl
        · exact nomatch h
        · exact le_rfl) c
    exact ⟨h2.trans h2',
      compOpW_elimDynComp_le _ _ pureOpLiftFs_hSerW pureOpLiftFs_hCatW c,
      compLitW_elimDynComp_eq' _ pureOpLiftFs_hSerLit pureOpLiftFs_hCatLit c⟩
  obtain ⟨hLI, hWI, hLitI⟩ := hStep (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).init
  obtain ⟨hLP, hWP, hLitP⟩ := hStep (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).handlePre
  obtain ⟨hLC, hWC, hLitC⟩ := hStep (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).chDone
  obtain ⟨hLR, hWR, hLitR⟩ := hStep (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).resume
  obtain ⟨hLO, hWO, hLitO⟩ := hStep (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).handlePost
  obtain ⟨hLF, hWF, hLitF⟩ := hStep (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).finish
  obtain ⟨hEI, hEWI, hELitI⟩ := hElim R.init
  obtain ⟨hEP, hEWP, hELitP⟩ := hElim R.handlePre
  obtain ⟨hEC, hEWC, hELitC⟩ := hElim R.chDone
  obtain ⟨hER, hEWR, hELitR⟩ := hElim R.resume
  obtain ⟨hEO, hEWO, hELitO⟩ := hElim R.handlePost
  obtain ⟨hEF, hEWF, hELitF⟩ := hElim R.finish
  have hLI' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.init ≤ fL R.init + 200 :=
    hLI.trans (by dsimp only [elimDynRed2, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, tightExprLen]; rw [liftCompLen_renameM]; simp only [Bool.and_true, ↓reduceIte]; omega)
  have hLP' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handlePre ≤ fL R.handlePre + 400 :=
    hLP.trans (by dsimp only [elimDynRed2, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, tightExprLen]; rw [liftCompLen_renameM]; simp only [Bool.and_true, ↓reduceIte]; omega)
  have hLC' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.chDone ≤ fL R.chDone + 150 :=
    hLC.trans (by dsimp only [elimDynRed2, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, tightExprLen]; rw [liftCompLen_renameM]; simp only [↓reduceIte]; omega)
  have hLR' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.resume ≤ fL R.resume + 400 :=
    hLR.trans (by dsimp only [elimDynRed2, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, tightExprLen]; rw [liftCompLen_renameM]; simp only [Bool.and_true, ↓reduceIte]; omega)
  have hLO' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handlePost ≤ fL R.handlePost + 200 :=
    hLO.trans (by dsimp only [elimDynRed2, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, tightExprLen]; rw [liftCompLen_renameM]; simp only [Bool.and_true, ↓reduceIte]; omega)
  have hLF' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.finish ≤ fL R.finish + 150 :=
    hLF.trans (by dsimp only [elimDynRed2, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, tightExprLen]; rw [liftCompLen_renameM]; simp only [↓reduceIte]; omega)
  have hWI' : compOpW (fsOpWTight ℓ) RL.init ≤ compOpW (dynOpW (fsOpWTight ℓ)) R.init :=
    hWI.trans (by dsimp only [elimDynRed2, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compOpW_renameM]; omega)
  have hWP' : compOpW (fsOpWTight ℓ) RL.handlePre ≤ compOpW (dynOpW (fsOpWTight ℓ)) R.handlePre :=
    hWP.trans (by dsimp only [elimDynRed2, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compOpW_renameM]; omega)
  have hWC' : compOpW (fsOpWTight ℓ) RL.chDone ≤ compOpW (dynOpW (fsOpWTight ℓ)) R.chDone :=
    hWC.trans (by dsimp only [elimDynRed2, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compOpW_renameM]; omega)
  have hWR' : compOpW (fsOpWTight ℓ) RL.resume ≤ compOpW (dynOpW (fsOpWTight ℓ)) R.resume :=
    hWR.trans (by dsimp only [elimDynRed2, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compOpW_renameM]; omega)
  have hWO' : compOpW (fsOpWTight ℓ) RL.handlePost ≤ compOpW (dynOpW (fsOpWTight ℓ)) R.handlePost :=
    hWO.trans (by dsimp only [elimDynRed2, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compOpW_renameM]; omega)
  have hWF' : compOpW (fsOpWTight ℓ) RL.finish ≤ compOpW (dynOpW (fsOpWTight ℓ)) R.finish :=
    hWF.trans (by dsimp only [elimDynRed2, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compOpW_renameM]; omega)
  have hLitI' : compLitW RL.init ≤ 3 * compLitW R.init :=
    hLitI.trans (by dsimp only [elimDynRed2, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compLitW_renameM']; omega)
  have hLitP' : compLitW RL.handlePre ≤ 3 * compLitW R.handlePre :=
    hLitP.trans (by dsimp only [elimDynRed2, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compLitW_renameM']; omega)
  have hLitC' : compLitW RL.chDone ≤ 3 * compLitW R.chDone :=
    hLitC.trans (by dsimp only [elimDynRed2, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compLitW_renameM']; omega)
  have hLitR' : compLitW RL.resume ≤ 3 * compLitW R.resume :=
    hLitR.trans (by dsimp only [elimDynRed2, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compLitW_renameM']; omega)
  have hLitO' : compLitW RL.handlePost ≤ 3 * compLitW R.handlePost :=
    hLitO.trans (by dsimp only [elimDynRed2, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compLitW_renameM']; omega)
  have hLitF' : compLitW RL.finish ≤ 3 * compLitW R.finish :=
    hLitF.trans (by dsimp only [elimDynRed2, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; rw [compLitW_renameM']; omega)
  exact ⟨by omega, by omega⟩

private theorem redOps_elimDynRed_small {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I G Cd rIn aIn aOut out}
    (h : RedOps fsSmallHmacOpExt R) :
    RedOps fsSmallHmacOp (elimDynRed (pureOpLiftFs ℓ Pt C encT) R) :=
  Computational.Proofs.WordRAM.Session.DynIdBase.redOps_elimDynRed (pureOpLiftFs ℓ Pt C encT)
    (fun p hp => by rcases hp with rfl | rfl <;> exact ⟨trivial, trivial⟩) h

private theorem red2Ops_elimDynRed2_small {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    {R : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I G Cd rIn aIn aOut ch rIn2 out}
    (h : Red2Ops fsSmallHmacOpExt R) :
    Red2Ops fsSmallHmacOp (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R) :=
  Computational.Proofs.WordRAM.Session.DynIdBase.red2Ops_elimDynRed2 (pureOpLiftFs ℓ Pt C encT)
    (fun p hp => by rcases hp with rfl | rfl <;> exact ⟨trivial, trivial⟩) h

private theorem compOps_liftStaticC_small {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFsOps ℓ Pt C encT) I Γ t} (h : CompOps fsSmallHmacOp c) :
    CompOps fsSmallHmacOpExt (liftStaticC c) := by
  have he : ∀ {Δ u} {e : Expr (atomicFsOps ℓ Pt C encT) Δ u},
      ExprOps fsSmallHmacOp e → ExprOps fsSmallHmacOpExt (liftStaticE e) := by
    intro Δ u e he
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
  induction c with
  | ret _ | sample _ _ | query _ _ => exact he h
  | bind _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨he h.1, ih1 h.2.1, ih2 h.2.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih => exact ⟨he h.1, ih h.2⟩
  | consumeFirstM _ _ _ _ ih => exact ⟨he h.1, ih h.2.1, he h.2.2⟩
  | foldM _ _ _ _ ih => exact ⟨he h.1, he h.2.1, ih h.2.2⟩

private theorem sLayPtPlainLen_dynInTy_unit {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    sLayPtPlainLen (dynInTy (.unit : Ty (atomicSig ℓ Pt))) ≤ 3500 := by
  dsimp only [dynInTy, IdsT, IdKey, sLayPtPlainLen, aSortDesLen]; omega

private theorem sLayPtPlainLen_dynInTy_bv2 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    sLayPtPlainLen (dynInTy (BV256 (ℓ := ℓ) (Pt := Pt) |>.prod BV256)) ≤ 3500 := by
  dsimp only [dynInTy, IdsT, IdKey, BV256, sLayPtPlainLen, aSortDesLen]; omega

private theorem hyb_otherPhases_caps
    {CK MK AD M C : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    [SampleableType MK] [SampleableType CK]
    {ae : CryptoGames.AEADScheme MK (ℕ × AD) M C}
    {G : ℕ → PRGScheme CK (CK × MK)}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sLit : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qLit : I₀.Tag → ℕ}
    (hsBoolL : sL (.inr .bool) ≤ 100) (hsBoolW : sW (.inr .bool) = 0)
    (hsBoolLit : sLit (.inr .bool) = 0)
    (la : Bool) :
    let cCD := CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC (I := I₀.withSamp _) ae G 1 1
    let cPO := CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC (I := I₀.withSamp _) ae G 1 1
    let cF1 := CryptoGames.FSAEAD.Thm5.Costed.hybFinishC (I := I₀.withSamp _) ae G 1 1 la
    let cF2 := CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC (I := I₀.withSamp _) ae G 1 1
    (macroCompLen hybOpLBound sL qL cCD + macroCompLen hybOpLBound sL qL cPO +
        max (macroCompLen hybOpLBound sL qL cF1) (macroCompLen hybOpLBound sL qL cF2) ≤ 1000) ∧
    (compOpW hybOpWBound cCD + compSQWeight sW qW cCD) +
      (compOpW hybOpWBound cPO + compSQWeight sW qW cPO) +
      max (compOpW hybOpWBound cF1 + compSQWeight sW qW cF1)
          (compOpW hybOpWBound cF2 + compSQWeight sW qW cF2) = 0 ∧
    (compLitW cCD + compOpW (fun _ => 80) cCD + compSQWeight sLit qLit cCD) +
      (compLitW cPO + compOpW (fun _ => 80) cPO + compSQWeight sLit qLit cPO) +
      max (compLitW cF1 + compOpW (fun _ => 80) cF1 + compSQWeight sLit qLit cF1)
          (compLitW cF2 + compOpW (fun _ => 80) cF2 + compSQWeight sLit qLit cF2) = 0 ∧
    (∀ (k : ℕ), bits k ≤ 200 →
      let cInitPrg : Comp (HOps ae G)
          (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
          [.prod (.base .ss) (.base .rs)]
          (.prod .unit CryptoGames.FSAEAD.Thm5.Costed.stTy) :=
        .bind (.sample (Sum.inr ReductionDsl.UniformSamplerTag.bool) .unit)
          (.ret (.pair .unit (.pair (CryptoGames.FSAEAD.Thm5.Costed.initHSE .v0)
            (.inr (.inr (.pair (.nat k) .v1))))))
      macroCompLen hybOpLBound sL qL cInitPrg ≤ 1500 ∧
      compOpW hybOpWBound cInitPrg + compSQWeight sW qW cInitPrg = 0 ∧
      compLitW cInitPrg + compOpW (fun _ => 80) cInitPrg + compSQWeight sLit qLit cInitPrg ≤ 500) ∧
    (let cInitMulti : Comp (HOps ae G)
        (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        [.unit] (.prod .unit CryptoGames.FSAEAD.Thm5.Costed.stTy) :=
      .bind (.sample (Sum.inr ReductionDsl.UniformSamplerTag.bool) .unit)
        (.ret (.pair .unit (.pair (CryptoGames.FSAEAD.Thm5.Costed.initHSE .v0) (.inl .unit))))
     macroCompLen hybOpLBound sL qL cInitMulti ≤ 1500 ∧
     compOpW hybOpWBound cInitMulti + compSQWeight sW qW cInitMulti = 0 ∧
     compLitW cInitMulti + compOpW (fun _ => 80) cInitMulti + compSQWeight sLit qLit cInitMulti ≤ 100) := by
  have hb0 : bits 0 = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC,
      CryptoGames.FSAEAD.Thm5.Costed.hybFinishC, CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC,
      CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsB,
      CryptoGames.FSAEAD.Thm5.Costed.hsWin, CryptoGames.FSAEAD.Thm5.Costed.orE,
      CryptoGames.FSAEAD.Thm5.Costed.beqBoolE,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, macroCompLen, macroExprLen]
    omega
  · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC,
      CryptoGames.FSAEAD.Thm5.Costed.hybFinishC, CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC,
      CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsB,
      CryptoGames.FSAEAD.Thm5.Costed.hsWin, CryptoGames.FSAEAD.Thm5.Costed.orE,
      CryptoGames.FSAEAD.Thm5.Costed.beqBoolE,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, compOpW, exprOpW, compSQWeight]
    simp only [Nat.add_zero, max_self]
  · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC,
      CryptoGames.FSAEAD.Thm5.Costed.hybFinishC, CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC,
      CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsB,
      CryptoGames.FSAEAD.Thm5.Costed.hsWin, CryptoGames.FSAEAD.Thm5.Costed.orE,
      CryptoGames.FSAEAD.Thm5.Costed.beqBoolE,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, compLitW, exprLitW, compOpW, exprOpW, compSQWeight]
    simp only [Nat.add_zero, max_self]
  · intro k hbk
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
        Expr.v0, Expr.v1, macroCompLen, macroExprLen]; omega
    · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
        Expr.v0, Expr.v1, compOpW, exprOpW, compSQWeight]; omega
    · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
        Expr.v0, Expr.v1, compLitW, exprLitW, compOpW, exprOpW, compSQWeight]; omega
  · refine ⟨?_, ?_, ?_⟩
    · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
        Expr.v0, Expr.v1, macroCompLen, macroExprLen]; omega
    · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
        Expr.v0, Expr.v1, compOpW, exprOpW, compSQWeight]; omega
    · dsimp only [CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
        Expr.v0, Expr.v1, compLitW, exprLitW, compOpW, exprOpW, compSQWeight]; omega

private theorem fs_hIdealSlot {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    (hℓ : ℓ < 10 ^ 6) :
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
    let c := liftStaticC (sampleIdealComp ℓ Pt C encT
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (ReductionDsl.UniformSamplerTag.base b) .unit))
    liftCompLen (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (slotOtccaTargetIface ℓ Pt))
      (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c + 6 ≤ 6600 ∧
    compOpW (dynOpW (fsOpWTight ℓ)) c ≤ 34000 ∧
    compLitW c ≤ 120 ∧
    CompOps fsSmallHmacOpExt c := by
  intro pe c
  have hfnL : (fun o => fsOpWLenExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (.inl o)) = fsOpWLen := rfl
  have hfnW : (fun o => dynOpW (fsOpWTight ℓ (Pt := Pt) (C := C) (encT := encT)) (.inl o)) = fsOpWTight ℓ := rfl
  obtain ⟨hl, hw, hlit, hh⟩ := fsMacro_sampleIdeal (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
    (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (ReductionDsl.UniformSamplerTag.base b) .unit)
    (fun b => by dsimp only [macroCompLen, macroExprLen]; omega)
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial)
  refine ⟨?_, ?_, ?_, compOps_liftStaticC_small hh⟩
  · have h1 : liftCompLen (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (slotOtccaTargetIface ℓ Pt))
        (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c ≤ 6550 :=
      (liftCompLen_fsExt_le_macro (slotOtccaTargetIface ℓ Pt) _ pe c).trans
        (by dsimp only [c]; rw [macroCompLen_liftStaticC, hfnL]; exact hl)
    omega
  · dsimp only [c]; rw [compOpW_liftStaticC, hfnW]; exact hw
  · dsimp only [c]; rw [compLitW_liftStaticC]; exact hlit

private theorem fs_hIdealSalt {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    (hℓ : ℓ < 10 ^ 6) :
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) SaltPrfG
    let c := liftStaticC (sampleIdealComp ℓ Pt C encT
      (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (ReductionDsl.UniformSamplerTag.base b) .unit))
    liftCompLen (saltPrfTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG)
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (saltPrfTargetIface ℓ Pt))
      (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c + 6 ≤ 6600 ∧
    compOpW (dynOpW (fsOpWTight ℓ)) c ≤ 34000 ∧
    compLitW c ≤ 120 ∧
    CompOps fsSmallHmacOpExt c := by
  intro pe c
  have hfnL : (fun o => fsOpWLenExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (.inl o)) = fsOpWLen := rfl
  have hfnW : (fun o => dynOpW (fsOpWTight ℓ (Pt := Pt) (C := C) (encT := encT)) (.inl o)) = fsOpWTight ℓ := rfl
  obtain ⟨hl, hw, hlit, hh⟩ := fsMacro_sampleIdeal (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
    (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (ReductionDsl.UniformSamplerTag.base b) .unit)
    (fun b => by dsimp only [macroCompLen, macroExprLen]; omega)
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial)
  refine ⟨?_, ?_, ?_, compOps_liftStaticC_small hh⟩
  · have h1 : liftCompLen (saltPrfTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG)
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (saltPrfTargetIface ℓ Pt))
        (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c ≤ 6550 :=
      (liftCompLen_fsExt_le_macro (saltPrfTargetIface ℓ Pt) _ pe c).trans
        (by dsimp only [c]; rw [macroCompLen_liftStaticC, hfnL]; exact hl)
    omega
  · dsimp only [c]; rw [compOpW_liftStaticC, hfnW]; exact hw
  · dsimp only [c]; rw [compLitW_liftStaticC]; exact hlit

private theorem fs_hIdealCoin {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    (hℓ : ℓ < 10 ^ 6) :
    let pe := primEmbR (sessPrimSpec ℓ Pt)
    let c := liftStaticC (sampleIdealComp ℓ Pt C encT
      (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (ReductionDsl.UniformSamplerTag.base b) .unit))
    liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (coinOnlyBaseIface ℓ Pt))
      (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c + 6 ≤ 6600 ∧
    compOpW (dynOpW (fsOpWTight ℓ)) c ≤ 34000 ∧
    compLitW c ≤ 120 ∧
    CompOps fsSmallHmacOpExt c := by
  intro pe c
  have hfnL : (fun o => fsOpWLenExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (.inl o)) = fsOpWLen := rfl
  have hfnW : (fun o => dynOpW (fsOpWTight ℓ (Pt := Pt) (C := C) (encT := encT)) (.inl o)) = fsOpWTight ℓ := rfl
  obtain ⟨hl, hw, hlit, hh⟩ := fsMacro_sampleIdeal (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
    (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (ReductionDsl.UniformSamplerTag.base b) .unit)
    (fun b => by dsimp only [macroCompLen, macroExprLen]; omega)
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial)
  refine ⟨?_, ?_, ?_, compOps_liftStaticC_small hh⟩
  · have h1 : liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (coinOnlyBaseIface ℓ Pt))
        (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c ≤ 6550 :=
      (liftCompLen_fsExt_le_macro (coinOnlyBaseIface ℓ Pt) _ pe c).trans
        (by dsimp only [c]; rw [macroCompLen_liftStaticC, hfnL]; exact hl)
    omega
  · dsimp only [c]; rw [compOpW_liftStaticC, hfnW]; exact hw
  · dsimp only [c]; rw [compLitW_liftStaticC]; exact hlit

private theorem fs_hMsgKeySlot {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey} :
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
    let c := liftStaticC (sampleMsgKeyComp ℓ Pt C encT (Γ := [.unit])
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (ReductionDsl.UniformSamplerTag.base b) .unit))
    liftCompLen (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (slotOtccaTargetIface ℓ Pt))
      (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c + 6 ≤ 450 ∧
    compOpW (dynOpW (fsOpWTight ℓ)) c = 0 ∧
    compLitW c = 0 ∧
    CompOps fsSmallHmacOpExt c := by
  intro pe c
  have hfnL : (fun o => fsOpWLenExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (.inl o)) = fsOpWLen := rfl
  have hfnW : (fun o => dynOpW (fsOpWTight ℓ (Pt := Pt) (C := C) (encT := encT)) (.inl o)) = fsOpWTight ℓ := rfl
  obtain ⟨hl, hw, hlit, hh⟩ := fsMacro_sampleMsgKey (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
    (Γ := [.unit])
    (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (ReductionDsl.UniformSamplerTag.base b) .unit)
    (fun b => by dsimp only [macroCompLen, macroExprLen]; omega)
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial)
  refine ⟨?_, ?_, ?_, compOps_liftStaticC_small hh⟩
  · have h1 : liftCompLen (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (slotOtccaTargetIface ℓ Pt))
        (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c ≤ 420 :=
      (liftCompLen_fsExt_le_macro (slotOtccaTargetIface ℓ Pt) _ pe c).trans
        (by dsimp only [c]; rw [macroCompLen_liftStaticC, hfnL]; exact hl)
    omega
  · dsimp only [c]; rw [compOpW_liftStaticC, hfnW]; exact hw
  · dsimp only [c]; rw [compLitW_liftStaticC]; exact hlit

private theorem fs_hAdv1Dyn {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW κ : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn J)
    (hJ : (reSampI J f).smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0))
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (hER : ExtR 7 E) (hEL : ExtOpLen fsOpLenTight E) (hEW : ExtWOp (2 ^ 192) (fsOpWTight ℓ) E)
    (hOp0 : ∀ o ra, fsOpLenTight o = 0 → E.opReq o ra ≤ ra)
    (qc : QueryCode (fsPadIface ℓ Pt C encT W (reSampI J f)))
    (hQC : FsQCTightCaps fsSmallAdvTag qc)
    (cc : CodecCode (atomicSig ℓ Pt)) (hccS : CodecSmall cc (2 ^ 192))
    (hDesLe : ∀ t, cc.desLen t ≤ 3600) (hSerLe : ∀ t, cc.serLen t ≤ 2000)
    (xM : ℕ)
    (R_ext : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) J G Cd .unit .unit .bool .bool)
    (hSm : RedOps fsSmallHmacOpExt R_ext)
    (hL :
      let pe := TEmbed.primL (sessPrimSpec ℓ Pt) W
      let fL := fun {Γ t} (c : Comp _ J Γ t) =>
        liftCompLen J (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl J) (dynOpLen fsOpLenTight) 75
          (fun _ => 1100) c
      fL R_ext.init + fL R_ext.handle + fL R_ext.finish ≤ 100000)
    (hW2 :
      3 * (compLitW R_ext.init + compLitW R_ext.handle + compLitW R_ext.finish) +
        (compOpW (dynOpW (fsOpWTight ℓ)) R_ext.init +
          compOpW (dynOpW (fsOpWTight ℓ)) R_ext.handle +
          compOpW (dynOpW (fsOpWTight ℓ)) R_ext.finish) ≤ 500000) :
    let RL := fsLiftRest1 ℓ Pt C encT W (reSampI J f)
      (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext))
    let sc := fsAdvSampCode ℓ Pt C encT W (J := reSampI J f) w hw0 hJ
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let rc := nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xM xM xM
    Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
      (compileRedB 35 w E EC RL rc) := by
  obtain ⟨hBndL, hBndW⟩ := fsLiftAdv_elimDynRed_bounds W f R_ext
  exact compileFsAdv1_tight C encT hw0 hWin hℓ hW W f hJ E hER hEL hEW hOp0 qc hQC cc hccS
    hDesLe hSerLe xM (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext) (redOps_elimDynRed_small hSm)
    (Lbody := 100500) (Wtot := 500000)
    (hBndL.trans (by omega)) (hBndW.trans hW2)
    (by dsimp only [SessChainBudget.tight36]; norm_num)
    (by dsimp only [SessChainBudget.tight36]; norm_num)
    (by norm_num)

private theorem fs_hAdv2Dyn {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
      (slotOtccaTargetIface ℓ Pt) _ (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool)
    (hSm : Red2Ops fsSmallHmacOpExt R_ext)
    (hL :
      let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
      let fL := fun {Γ t} (c : Comp _ (slotOtccaTargetIface ℓ Pt) Γ t) =>
        liftCompLen (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (slotOtccaTargetIface ℓ Pt))
          (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c
      fL R_ext.init + fL R_ext.handlePre + fL R_ext.resume + fL R_ext.handlePost +
        fL R_ext.chDone + fL R_ext.finish ≤ 261700)
    (hW2 :
      3 * (compLitW R_ext.init + compLitW R_ext.handlePre + compLitW R_ext.resume +
            compLitW R_ext.handlePost + compLitW R_ext.chDone + compLitW R_ext.finish) +
        (compOpW (dynOpW (fsOpWTight ℓ)) R_ext.init +
          compOpW (dynOpW (fsOpWTight ℓ)) R_ext.handlePre +
          compOpW (dynOpW (fsOpWTight ℓ)) R_ext.resume +
          compOpW (dynOpW (fsOpWTight ℓ)) R_ext.handlePost +
          compOpW (dynOpW (fsOpWTight ℓ)) R_ext.chDone +
          compOpW (dynOpW (fsOpWTight ℓ)) R_ext.finish) ≤ 800000) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    let sc := fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0
    let EC := asmExtCodeC sc (slotOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode
    let rc := fsRatchet2StageRC (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ w hw0 n q E EC RL
    Red2StaticCap SessChainBudget.tight36.tierS_B SessChainBudget.tight36.tierS_L
      (compileRed2B 35 w E EC RL rc) := by
  intro E RL sc EC rc
  have hcap : wordCap w ≤ 2 ^ 192 := by
    dsimp only [wordCap]; have := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2; omega
  have hN512 : 512 ≤ (2 : ℕ) ^ 192 := by norm_num
  have hQCSlot := slotOtccaQC_tightCaps C encT hw0 hWin hℓ hW hPt (Pt := Pt)
  let R0 := elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext
  have hSm' : Red2Ops fsSmallHmacOp R0 := red2Ops_elimDynRed2_small hSm
  obtain ⟨hBndL, hBndW⟩ := fsLiftSlot_elimDynRed2_bounds hw0 R_ext
  have hscW : SampW (2 ^ 192) sc :=
    fsAdvSampCode_W ℓ Pt C encT (SlotG Pt ℓ)
      (J := slotOtccaTargetIfaceR ℓ Pt w hw0) hw0
      (by have := hWin.1; omega) hcap hN512 rfl
  have hscL : SampL 75 sc :=
    fsAdvSampCode_L ℓ Pt C encT (SlotG Pt ℓ)
      (J := slotOtccaTargetIfaceR ℓ Pt w hw0)
      (by have := hWin.1; omega) le_rfl rfl
  have hscR : SampR 32 sc :=
    fsAdvSampCode_R ℓ Pt C encT (SlotG Pt ℓ)
      (J := slotOtccaTargetIfaceR ℓ Pt w hw0) hw0
      (C_R := 32) (by decide) rfl
  have hQ : RedQueriesIn2 (fun g => fsSmallAdvTag g = true) RL :=
    ⟨queriesIn_fsLiftSlot_of_small hw0 R0.init hSm'.1,
     queriesIn_fsLiftSlot_of_small hw0 R0.handlePre hSm'.2.1,
     queriesIn_fsLiftSlot_of_small hw0 R0.chDone hSm'.2.2.1,
     queriesIn_fsLiftSlot_of_small hw0 R0.resume hSm'.2.2.2.1,
     queriesIn_fsLiftSlot_of_small hw0 R0.handlePost hSm'.2.2.2.2.1,
     queriesIn_fsLiftSlot_of_small hw0 R0.finish hSm'.2.2.2.2.2⟩
  exact compileFs2Stage_tight C encT hw0 hWin hℓ hW hPt
    (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ sLayPtPlainLen_dynInTy_unit
    sc hscW hscL hscR (slotOtccaQC ℓ Pt C encT w hw0 n) fsSmallAdvTag hQCSlot RL hQ
    (Lbody := 263200) (Wtot := 800000)
    (hBndL.trans (by omega)) (hBndW.trans hW2)
    (by dsimp only [SessChainBudget.tight36]; norm_num)
    (by dsimp only [SessChainBudget.tight36]; norm_num)
    (by norm_num)

private theorem fs_hCoin2Dyn {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
      (coinOnlyBaseIface ℓ Pt) _ (fsaeadRatchetCodec ℓ Pt)
      (.prod BV256 BV256) .unit .bool .unit .unit .bool)
    (hSm : Red2Ops fsSmallHmacOpExt R_ext)
    (hL :
      let pe := primEmbR (sessPrimSpec ℓ Pt)
      let fL := fun {Γ t} (c : Comp _ (coinOnlyBaseIface ℓ Pt) Γ t) =>
        liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (coinOnlyBaseIface ℓ Pt))
          (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c
      fL R_ext.init + fL R_ext.handlePre + fL R_ext.resume + fL R_ext.handlePost +
        fL R_ext.chDone + fL R_ext.finish ≤ 261700)
    (hW2 :
      3 * (compLitW R_ext.init + compLitW R_ext.handlePre + compLitW R_ext.resume +
            compLitW R_ext.handlePost + compLitW R_ext.chDone + compLitW R_ext.finish) +
        (compOpW (dynOpW (fsOpWTight ℓ)) R_ext.init +
          compOpW (dynOpW (fsOpWTight ℓ)) R_ext.handlePre +
          compOpW (dynOpW (fsOpWTight ℓ)) R_ext.resume +
          compOpW (dynOpW (fsOpWTight ℓ)) R_ext.handlePost +
          compOpW (dynOpW (fsOpWTight ℓ)) R_ext.chDone +
          compOpW (dynOpW (fsOpWTight ℓ)) R_ext.finish) ≤ 800000) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let RL := fsLiftCoin2R ℓ Pt C encT w hw0
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    let sc := fsCoinSampCode ℓ Pt C encT w hw0
    let EC := asmExtCodeC sc (fsCoinQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode
    let rc := fsRatchet2StageRC (dynInTy (.prod BV256 BV256))
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ w hw0 n q E EC RL
    Red2StaticCap SessChainBudget.tight36.tierS_B SessChainBudget.tight36.tierS_L
      (compileRed2B 35 w E EC RL rc) := by
  intro E RL sc EC rc
  have hcap : wordCap w ≤ 2 ^ 192 := by
    dsimp only [wordCap]; have := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2; omega
  have hN512 : 512 ≤ (2 : ℕ) ^ 192 := by norm_num
  have hQCCoin := fsCoinQC_tightCaps C encT hw0 hWin hℓ hW hPt (Pt := Pt)
  have hscCoinW : SampW (2 ^ 192) sc := fsCoinSampCode_W ℓ Pt C encT hw0 (by have := hWin.1; omega) hcap hN512
  have hscCoinL : SampL 75 sc :=
    fsCoinSampCode_L ℓ Pt C encT (hw0 := hw0) (by have := hWin.1; omega) le_rfl
  have hscCoinR : SampR 32 sc := fsCoinSampCode_R ℓ Pt C encT hw0 (C_R := 32) (by decide)
  let R0 := elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext
  have hSm' : Red2Ops fsSmallHmacOp R0 := red2Ops_elimDynRed2_small hSm
  obtain ⟨hBndL, hBndW⟩ := fsLiftCoin_elimDynRed2_bounds hw0 R_ext
  have hQ : RedQueriesIn2 (fun g => fsSmallCoinTag g = true) RL :=
    ⟨queriesIn_fsLiftCoin_of_small hw0 R0.init hSm'.1,
     queriesIn_fsLiftCoin_of_small hw0 R0.handlePre hSm'.2.1,
     queriesIn_fsLiftCoin_of_small hw0 R0.chDone hSm'.2.2.1,
     queriesIn_fsLiftCoin_of_small hw0 R0.resume hSm'.2.2.2.1,
     queriesIn_fsLiftCoin_of_small hw0 R0.handlePost hSm'.2.2.2.2.1,
     queriesIn_fsLiftCoin_of_small hw0 R0.finish hSm'.2.2.2.2.2⟩
  exact compileFs2Stage_tight C encT hw0 hWin hℓ hW hPt
    (dynInTy (.prod BV256 BV256)) ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ sLayPtPlainLen_dynInTy_bv2
    sc hscCoinW hscCoinL hscCoinR
    (fsCoinQC ℓ Pt C encT w hw0 n) fsSmallCoinTag hQCCoin RL hQ
    (Lbody := 263200) (Wtot := 800000)
    (hBndL.trans (by omega)) (hBndW.trans hW2)
    (by dsimp only [SessChainBudget.tight36]; norm_num)
    (by dsimp only [SessChainBudget.tight36]; norm_num)
    (by norm_num)

private theorem compSQWeight_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Δ : List (Ty S)} {u : Ty S} (cm : Comp O I Δ u) :
    compSQWeight (fun _ => 0) (fun _ => 0) cm = 0 := by
  induction cm <;> simp only [compSQWeight, *]

private theorem compOpW_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Δ : List (Ty S)} {u : Ty S} (cm : Comp O I Δ u) :
    compOpW (fun _ => 0) cm = 0 := by
  have he : ∀ {Δ' u'} (e : Expr O Δ' u'), exprOpW (fun _ => 0) e = 0 := by
    intro Δ' u' e; induction e <;> simp only [exprOpW, *]
  induction cm <;> simp only [compOpW, *]

private theorem fs_hPubBundle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey}
    {Γ t} (c : Comp _ _ Γ t) :
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ)
    liftCompLen (fsaeadPubTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
      (fsTbl ℓ Pt pe C encT) (noStbl (fsaeadPubTargetIface ℓ Pt)) fsOpLenTight 75 (fun _ => 1100)
      (compilePureComp (pubMacroBundle (Pt := Pt) C ℓ encT) c) ≤
      macroCompLen (fun _ => 2100) (fun _ => 0) (fun _ => 1130) c ∧
    compOpW (fsOpWTight ℓ) (compilePureComp (pubMacroBundle (Pt := Pt) C ℓ encT) c) ≤
      compOpW (fun _ => 7200) c ∧
    compLitW (compilePureComp (pubMacroBundle (Pt := Pt) C ℓ encT) c) = compLitW c := by
  intro pe
  obtain ⟨hlp, hwp, hlitp, _⟩ := fsMacro_lPubOf (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
    (Γ := [.prod .nat wireSaltCtT]) (.snd (.var .zero)) trivial
  dsimp only [macroExprLen, exprOpW, exprLitW] at hlp hwp hlitp
  refine ⟨?_, ?_, ?_⟩
  · refine (liftCompLen_compilePureComp_le (pubMacroBundle (Pt := Pt) C ℓ encT) _ _ _ _ _ _ c).trans ?_
    refine macroCompLen_mono (fun o => ?_) (fun s => Empty.elim s) (fun g => ?_) c
    · cases o; dsimp only [pubMacroBundle]
      exact Nat.add_le_add_right ((liftExprLen_fs_le_macro pe _).trans (by omega)) 6 |>.trans (by omega)
    · cases g <;> (simp only [pubMacroBundle, liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte]; omega)
  · rw [compOpW_compilePureComp_eq]
    have hsq : compSQWeight (fun s => compOpW (fsOpWTight ℓ) ((pubMacroBundle (Pt := Pt) C ℓ encT).sampMacro s))
        (fun g => compOpW (fsOpWTight ℓ) ((pubMacroBundle (Pt := Pt) C ℓ encT).queryMacro g)) c = 0 := by
      have h0 : compSQWeight (fun s => compOpW (fsOpWTight ℓ) ((pubMacroBundle (Pt := Pt) C ℓ encT).sampMacro s))
          (fun g => compOpW (fsOpWTight ℓ) ((pubMacroBundle (Pt := Pt) C ℓ encT).queryMacro g)) c ≤
          compSQWeight (fun _ => 0) (fun _ => 0) c :=
        compSQWeight_mono (fun s => Empty.elim s) (fun g => by cases g <;> exact le_rfl) c
      rw [compSQWeight_zero] at h0; omega
    rw [hsq, Nat.add_zero]
    exact compOpW_mono (fun o => by cases o; dsimp only [pubMacroBundle]; omega) c
  · rw [compLitW_compilePureComp_eq]
    have ho0 : compOpW (fun o => exprLitW ((pubMacroBundle (Pt := Pt) C ℓ encT).opMacro o)) c = 0 := by
      have h0 : compOpW (fun o => exprLitW ((pubMacroBundle (Pt := Pt) C ℓ encT).opMacro o)) c ≤
          compOpW (fun _ => 0) c :=
        compOpW_mono (fun o => by cases o; dsimp only [pubMacroBundle]; omega) c
      rw [compOpW_zero] at h0; omega
    have hsq0 : compSQWeight (fun s => compLitW ((pubMacroBundle (Pt := Pt) C ℓ encT).sampMacro s))
        (fun g => compLitW ((pubMacroBundle (Pt := Pt) C ℓ encT).queryMacro g)) c = 0 := by
      have h0 : compSQWeight (fun s => compLitW ((pubMacroBundle (Pt := Pt) C ℓ encT).sampMacro s))
          (fun g => compLitW ((pubMacroBundle (Pt := Pt) C ℓ encT).queryMacro g)) c ≤
          compSQWeight (fun _ => 0) (fun _ => 0) c :=
        compSQWeight_mono (fun s => Empty.elim s) (fun g => by cases g <;> exact le_rfl) c
      rw [compSQWeight_zero] at h0; omega
    omega

private theorem fs_hSwSlotBundle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey}
    (hℓ : ℓ < 10 ^ 6) {Γ t} (c : Comp _ _ Γ t) :
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
    let cC := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c
    liftCompLen (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (slotOtccaTargetIface ℓ Pt))
      (dynOpLen fsOpLenTight) 75 (fun _ => 1100) cC ≤
      macroCompLen swOpLBound (slotSampLBound C encT) (fun _ => 1130) c ∧
    compOpW (dynOpW (fsOpWTight ℓ)) cC ≤
      compOpW swOpWBound c + compSQWeight (slotSampWBound C encT) (fun _ => 0) c ∧
    compLitW cC ≤
      compLitW c + compOpW (fun _ => 80) c + compSQWeight (slotSampLitBound C encT) (fun _ => 0) c := by
  intro pe cC
  obtain ⟨hIdL, hIdW, hIdLit, _⟩ := fs_hIdealSlot (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
  obtain ⟨hMkL, hMkW, hMkLit, _⟩ := fs_hMsgKeySlot (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  refine ⟨?_, ?_, ?_⟩
  · refine (liftCompLen_compilePureComp_le (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) _ _ _ _ _ _ c).trans ?_
    refine macroCompLen_mono (fun o => (swOpMacroExt_caps hℓ pe o).1) (fun s => ?_) (fun g => ?_) c
    · rcases s with ⟨⟩ | (⟨⟩ | N | b)
      · dsimp only [slotSwMacroBundleExt, slotSwMacroBundle, slotSampLBound]; exact hIdL
      · simp only [slotSwMacroBundleExt, slotSwMacroBundle, slotSampLBound, liftStaticC, liftStaticE,
          noStbl, Option.isSome, Bool.false_eq_true, liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte, ↓reduceDIte]; omega
      · simp only [slotSwMacroBundleExt, slotSwMacroBundle, slotSampLBound, liftStaticC, liftStaticE,
          noStbl, Option.isSome, Bool.false_eq_true, liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte, ↓reduceDIte]; omega
      · cases b
        · dsimp only [slotSwMacroBundleExt, slotSwMacroBundle, slotSampLBound]; exact hMkL
        · simp only [slotSwMacroBundleExt, slotSwMacroBundle, slotSampLBound, liftStaticC, liftStaticE,
            noStbl, Option.isSome, Bool.false_eq_true, liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte, ↓reduceDIte]; omega
    · cases g <;> (simp only [slotSwMacroBundleExt, slotSwMacroBundle, liftStaticC, liftStaticE,
        liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte]; omega)
  · rw [compOpW_compilePureComp_eq]
    refine Nat.add_le_add
      (compOpW_mono (fun o => (swOpMacroExt_caps hℓ pe o).2.1) c)
      (compSQWeight_mono (fun s => ?_) (fun g => by cases g <;> rfl) c)
    rcases s with ⟨⟩ | (⟨⟩ | N | b)
    · exact hIdW
    · rfl
    · rfl
    · cases b
      · exact le_of_eq hMkW
      · rfl
  · rw [compLitW_compilePureComp_eq]
    refine Nat.add_le_add (Nat.add_le_add le_rfl
      (compOpW_mono (fun o => (swOpMacroExt_caps hℓ pe o).2.2.1) c))
      (compSQWeight_mono (fun s => ?_) (fun g => by cases g <;> rfl) c)
    rcases s with ⟨⟩ | (⟨⟩ | N | b)
    · exact hIdLit
    · rfl
    · rfl
    · cases b
      · exact le_of_eq hMkLit
      · rfl

private theorem fs_hSwSlotSmall {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey}
    (hℓ : ℓ < 10 ^ 6) {Γ t} (c : Comp _ _ Γ t) :
    CompOps fsSmallHmacOpExt (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c) := by
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  obtain ⟨_, _, _, hIdH⟩ := fs_hIdealSlot (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
  obtain ⟨_, _, _, hMkH⟩ := fs_hMsgKeySlot (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  exact Computational.Proofs.WordRAM.Session.FsExtCode.compOps_compilePureComp
    (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (fun o => (swOpMacroExt_caps hℓ pe o).2.2.2)
    (fun s => by
      rcases s with ⟨⟩ | (⟨⟩ | N | b)
      · exact hIdH
      · trivial
      · trivial
      · cases b
        · exact hMkH
        · trivial)
    (fun g => by cases g <;> trivial) c

private def prgSampLBound {α β : Type} : (α ⊕ Unit) ⊕ β → ℕ
  | .inl (.inr ()) => 6600
  | _ => 100

private def prgSampWBound {α β : Type} : (α ⊕ Unit) ⊕ β → ℕ
  | .inl (.inr ()) => 34000
  | _ => 0

private def prgSampLitBound {α β : Type} : (α ⊕ Unit) ⊕ β → ℕ
  | .inl (.inr ()) => 120
  | _ => 0

private def multiSampLBound {β : Type} : Unit ⊕ β → ℕ
  | .inl () => 6600
  | _ => 100

private def multiSampWBound {β : Type} : Unit ⊕ β → ℕ
  | .inl () => 34000
  | _ => 0

private def multiSampLitBound {β : Type} : Unit ⊕ β → ℕ
  | .inl () => 120
  | _ => 0

private theorem fs_hPrgBundle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey}
    (hℓ : ℓ < 10 ^ 6) {Γ t} (c : Comp _ _ Γ t) :
    let pe := primEmbR (sessPrimSpec ℓ Pt)
    let cC := compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c
    liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (coinOnlyBaseIface ℓ Pt))
      (dynOpLen fsOpLenTight) 75 (fun _ => 1100) cC ≤
      macroCompLen hybOpLBound prgSampLBound (fun _ => 1130) c ∧
    compOpW (dynOpW (fsOpWTight ℓ)) cC ≤
      compOpW hybOpWBound c + compSQWeight prgSampWBound (fun _ => 0) c ∧
    compLitW cC ≤
      compLitW c + compOpW (fun _ => 80) c + compSQWeight prgSampLitBound (fun _ => 0) c := by
  intro pe cC
  obtain ⟨hIdL, hIdW, hIdLit, _⟩ := fs_hIdealCoin (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
  refine ⟨?_, ?_, ?_⟩
  · refine (liftCompLen_compilePureComp_le (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) _ _ _ _ _ _ c).trans ?_
    refine macroCompLen_mono (fun o => (hybOpMacroExt_caps pe o).1) (fun s => ?_) (fun g => Empty.elim g) c
    rcases s with (e | ⟨⟩) | (⟨⟩ | N | b)
    · exact nomatch e
    · dsimp only [prgZeroMacroBundleExt, prgZeroMacroBundle, prgSampLBound]; exact hIdL
    · simp only [prgZeroMacroBundleExt, prgZeroMacroBundle, prgSampLBound, liftStaticC, liftStaticE, noStbl,
        Option.isSome, Bool.false_eq_true, liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte, ↓reduceDIte]; omega
    · simp only [prgZeroMacroBundleExt, prgZeroMacroBundle, prgSampLBound, liftStaticC, liftStaticE, noStbl,
        Option.isSome, Bool.false_eq_true, liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte, ↓reduceDIte]; omega
    · cases b <;> (simp only [prgZeroMacroBundleExt, prgZeroMacroBundle, prgSampLBound, liftStaticC, liftStaticE,
        noStbl, Option.isSome, Bool.false_eq_true, liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte, ↓reduceDIte]; omega)
  · rw [compOpW_compilePureComp_eq]
    refine Nat.add_le_add
      (compOpW_mono (fun o => (hybOpMacroExt_caps pe o).2.1) c)
      (compSQWeight_mono (fun s => ?_) (fun g => Empty.elim g) c)
    rcases s with (e | ⟨⟩) | (⟨⟩ | N | b)
    · exact nomatch e
    · exact hIdW
    · rfl
    · rfl
    · cases b <;> rfl
  · rw [compLitW_compilePureComp_eq]
    refine Nat.add_le_add (Nat.add_le_add le_rfl
      (compOpW_mono (fun o => (hybOpMacroExt_caps pe o).2.2.1) c))
      (compSQWeight_mono (fun s => ?_) (fun g => Empty.elim g) c)
    rcases s with (e | ⟨⟩) | (⟨⟩ | N | b)
    · exact nomatch e
    · exact hIdLit
    · rfl
    · rfl
    · cases b <;> rfl

private theorem fs_hPrgSmall {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey}
    (hℓ : ℓ < 10 ^ 6) {Γ t} (c : Comp _ _ Γ t) :
    CompOps fsSmallHmacOpExt (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c) := by
  have pe := primEmbR (sessPrimSpec ℓ Pt)
  obtain ⟨_, _, _, hIdH⟩ := fs_hIdealCoin (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
  exact Computational.Proofs.WordRAM.Session.FsExtCode.compOps_compilePureComp
    (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
    (fun o => (hybOpMacroExt_caps pe o).2.2.2)
    (fun s => by
      rcases s with (e | ⟨⟩) | (⟨⟩ | N | b)
      · exact nomatch e
      · exact hIdH
      · trivial
      · trivial
      · cases b <;> trivial)
    (fun g => Empty.elim g) c

private theorem fs_hMultiBundle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey}
    (hℓ : ℓ < 10 ^ 6) {Γ t} (c : Comp _ _ Γ t) :
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
    let cC := compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c
    liftCompLen (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (slotOtccaTargetIface ℓ Pt))
      (dynOpLen fsOpLenTight) 75 (fun _ => 1100) cC ≤
      macroCompLen hybOpLBound multiSampLBound (fun _ => 1130) c ∧
    compOpW (dynOpW (fsOpWTight ℓ)) cC ≤
      compOpW hybOpWBound c + compSQWeight multiSampWBound (fun _ => 0) c ∧
    compLitW cC ≤
      compLitW c + compOpW (fun _ => 80) c + compSQWeight multiSampLitBound (fun _ => 0) c := by
  intro pe cC
  obtain ⟨hIdL, hIdW, hIdLit, _⟩ := fs_hIdealSlot (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
  refine ⟨?_, ?_, ?_⟩
  · refine (liftCompLen_compilePureComp_le (multiMacroBundleExt (Pt := Pt) ℓ C encT) _ _ _ _ _ _ c).trans ?_
    refine macroCompLen_mono (fun o => (hybOpMacroExt_caps pe o).1) (fun s => ?_) (fun g => ?_) c
    · rcases s with ⟨⟩ | (⟨⟩ | N | b)
      · dsimp only [multiMacroBundleExt, multiMacroBundle, multiSampLBound]; exact hIdL
      · simp only [multiMacroBundleExt, multiMacroBundle, multiSampLBound, liftStaticC, liftStaticE, noStbl,
          Option.isSome, Bool.false_eq_true, liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte, ↓reduceDIte]; omega
      · simp only [multiMacroBundleExt, multiMacroBundle, multiSampLBound, liftStaticC, liftStaticE, noStbl,
          Option.isSome, Bool.false_eq_true, liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte, ↓reduceDIte]; omega
      · cases b <;> (simp only [multiMacroBundleExt, multiMacroBundle, multiSampLBound, liftStaticC, liftStaticE,
          noStbl, Option.isSome, Bool.false_eq_true, liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte, ↓reduceDIte]; omega)
    · cases g <;> (simp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, liftStaticE,
        liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte]; omega)
  · rw [compOpW_compilePureComp_eq]
    refine Nat.add_le_add
      (compOpW_mono (fun o => (hybOpMacroExt_caps pe o).2.1) c)
      (compSQWeight_mono (fun s => ?_) (fun g => by cases g <;> rfl) c)
    rcases s with ⟨⟩ | (⟨⟩ | N | b)
    · exact hIdW
    · rfl
    · rfl
    · cases b <;> rfl
  · rw [compLitW_compilePureComp_eq]
    refine Nat.add_le_add (Nat.add_le_add le_rfl
      (compOpW_mono (fun o => (hybOpMacroExt_caps pe o).2.2.1) c))
      (compSQWeight_mono (fun s => ?_) (fun g => by cases g <;> rfl) c)
    rcases s with ⟨⟩ | (⟨⟩ | N | b)
    · exact hIdLit
    · rfl
    · rfl
    · cases b <;> rfl

private theorem fs_hMultiSmall {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey}
    (hℓ : ℓ < 10 ^ 6) {Γ t} (c : Comp _ _ Γ t) :
    CompOps fsSmallHmacOpExt (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c) := by
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  obtain ⟨_, _, _, hIdH⟩ := fs_hIdealSlot (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
  exact Computational.Proofs.WordRAM.Session.FsExtCode.compOps_compilePureComp
    (multiMacroBundleExt (Pt := Pt) ℓ C encT)
    (fun o => (hybOpMacroExt_caps pe o).2.2.2)
    (fun s => by
      rcases s with ⟨⟩ | (⟨⟩ | N | b)
      · exact hIdH
      · trivial
      · trivial
      · cases b <;> trivial)
    (fun g => by cases g <;> trivial) c

private theorem fs_pubRed_tight36 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
      (dynFsCompiledReds ℓ Pt C encT w hw0 n q).pubRed := by
  have hw64 : 64 ≤ w := hWin.1
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have hN15 : 15 ≤ (2 : ℕ) ^ 192 := by norm_num
  have hN512 : 512 ≤ (2 : ℕ) ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans hN512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile]
  have hPubEq : dynFsPubRed (Pt := Pt) ℓ C encT = prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT) := by
    dsimp only [dynFsPubRed]; simp only [hℓ, ↓reduceIte]
  have hPreBnd : ∀ (R : CostedReduction (atomicFsOps ℓ Pt C encT) (fsaeadPubTargetIface ℓ Pt)
        _ (fsaeadPubCodec ℓ Pt) .unit .unit .bool .bool),
      let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ)
      let RL := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ)
        (reSampI (fsaeadPubTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
        (reSampR (fsSampFn ℓ Pt w hw0) (prependIdsRed R))
      let fL := fun {Γ t} (c : Comp _ (fsaeadPubTargetIface ℓ Pt) Γ t) =>
        liftCompLen (fsaeadPubTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
          (fsTbl ℓ Pt pe C encT) (noStbl (fsaeadPubTargetIface ℓ Pt)) fsOpLenTight 75 (fun _ => 1100) c
      tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.init +
          tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handle +
          tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.finish ≤
        fL R.init + fL R.handle + fL R.finish + 200 ∧
      (compLitW RL.init + compLitW RL.handle + compLitW RL.finish) +
          (compOpW (fsOpWTight ℓ) RL.init + compOpW (fsOpWTight ℓ) RL.handle +
            compOpW (fsOpWTight ℓ) RL.finish) ≤
        3 * (compLitW R.init + compLitW R.handle + compLitW R.finish) +
          (compOpW (fsOpWTight ℓ) R.init + compOpW (fsOpWTight ℓ) R.handle +
            compOpW (fsOpWTight ℓ) R.finish) := by
    intro R pe RL fL
    have hreL : ∀ {Γ' u} (cm : Comp (atomicFsOps ℓ Pt C encT) (fsaeadPubTargetIface ℓ Pt) Γ' u),
        liftCompLen (reSampI (fsaeadPubTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ))
          (noStbl (reSampI (fsaeadPubTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0)))
          fsOpLenTight 75 (fun _ => 1100) (reSampC (fsSampFn ℓ Pt w hw0) cm) = fL cm := by
      intro Γ' u cm
      induction cm with
      | ret _ | sample _ _ | query _ _ => rfl
      | bind _ _ ih1 ih2 => dsimp only [reSampC, liftCompLen, fL]; rw [ih1, ih2]
      | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
          dsimp only [reSampC, liftCompLen, fL]; rw [ih1, ih2]
      | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
      | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => dsimp only [reSampC, liftCompLen, fL]; rw [ih]
    have hStep : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (fsaeadPubTargetIface ℓ Pt) Γ t),
        let cL := Comp.inlR _ (padRestL ℓ Pt (FsPubG Pt ℓ) fsCov)
          (liftC (reSampI (fsaeadPubTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
            (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ))
            (noStbl (reSampI (fsaeadPubTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0)))
            (reSampC (fsSampFn ℓ Pt w hw0) c))
        tightCompLen fsOpLenTight 75 (fun _ => 1100) cL ≤ fL c ∧
        compOpW (fsOpWTight ℓ) cL ≤ compOpW (fsOpWTight ℓ) c ∧
        compLitW cL ≤ 3 * compLitW c := by
      intro Γ t c cL
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [cL]; rw [tightCompLen_inlR]
        exact (tightCompLen_liftC_le _ _ _ _ _ _ _ (fsTbl_postLen6 _ _) _).trans (le_of_eq (hreL c))
      · dsimp only [cL]; rw [compOpW_inlR]
        exact (compOpW_liftC_le _ _ _ _ _ (fsTbl_postOpW0 _ _) _).trans (le_of_eq (compOpW_reSampC _ _ c))
      · dsimp only [cL]; rw [compLitW_inlR]
        exact (compLitW_liftC_le' _ _ _ _ (fsTbl_postLitW0 _) _).trans (by rw [compLitW_reSampC])
    obtain ⟨hLI, hWI, hLitI⟩ := hStep (prependIdsRed R).init
    obtain ⟨hLH, hWH, hLitH⟩ := hStep (prependIdsRed R).handle
    obtain ⟨hLF, hWF, hLitF⟩ := hStep (prependIdsRed R).finish
    have hLI' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.init ≤ fL R.init + 150 :=
      hLI.trans (by simp only [prependIdsRed, fL, liftCompLen, liftExprLen, qFree, Expr.v0, ↓reduceIte, tightExprLen, liftCompLen_renameM]; omega)
    have hWI' : compOpW (fsOpWTight ℓ) RL.init ≤ compOpW (fsOpWTight ℓ) R.init :=
      hWI.trans (by simp only [prependIdsRed, compOpW, exprOpW, Expr.v0, compOpW_renameM]; omega)
    have hLitI' : compLitW RL.init ≤ 3 * compLitW R.init :=
      hLitI.trans (by simp only [prependIdsRed, compLitW, exprLitW, Expr.v0, compLitW_renameM']; omega)
    have hLH' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.handle ≤ fL R.handle := hLH
    have hLF' : tightCompLen fsOpLenTight 75 (fun _ => 1100) RL.finish ≤ fL R.finish := hLF
    have hWH' : compOpW (fsOpWTight ℓ) RL.handle ≤ compOpW (fsOpWTight ℓ) R.handle := hWH
    have hWF' : compOpW (fsOpWTight ℓ) RL.finish ≤ compOpW (fsOpWTight ℓ) R.finish := hWF
    have hLitH' : compLitW RL.handle ≤ 3 * compLitW R.handle := hLitH
    have hLitF' : compLitW RL.finish ≤ 3 * compLitW R.finish := hLitF
    exact ⟨by omega, by omega⟩
  let pubP := CryptoGames.FSAEAD.Costed.pubRedProg
    (SS := CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
    (RS := CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
    (AD := CryptoGames.SM.Construction.Header Pt) (M := CryptoGames.CBC.Plain ℓ)
    (fun c : ℕ × CryptoVerification.LibsignalSession.LCt =>
      CryptoGames.Ratchet.LibsignalInst.lPubOf CryptoVerification.LibsignalProtoCodec.protoSignalCodec c.2) 1
  obtain ⟨hPL, hPW, hPLit⟩ := pubRedProg_caps
    (SS := CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
    (RS := CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
    (AD := CryptoGames.SM.Construction.Header Pt) (M := CryptoGames.CBC.Plain ℓ)
    (fun c : ℕ × CryptoVerification.LibsignalSession.LCt =>
      CryptoGames.Ratchet.LibsignalInst.lPubOf CryptoVerification.LibsignalProtoCodec.protoSignalCodec c.2)
  obtain ⟨hBI1, hBI2, hBI3⟩ := fs_hPubBundle (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pubP.init
  obtain ⟨hBH1, hBH2, hBH3⟩ := fs_hPubBundle (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pubP.handle
  obtain ⟨hBF1, hBF2, hBF3⟩ := fs_hPubBundle (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pubP.finish
  apply compileFsAdv1_tight C encT hw0 hWin hℓ hW (FsPubG Pt ℓ) (fsSampFn ℓ Pt w hw0) rfl
    _ (fsEMF_sigParse_extR C encT hw64 (ℓ := ℓ) (Pt := Pt))
    (fsEMF_sigParse_extOpLen C encT hw64 (ℓ := ℓ) (Pt := Pt))
    (fsEMF_sigParse_extWOp_tight C encT hw64 hN15 hwN (ℓ := ℓ) (Pt := Pt))
    (fs_sumInl_opReq0 _) _ (fsaeadPubQC_tightCaps C encT hw0 hWin hℓ hW hPt (Pt := Pt))
    _ (dynFsPubCC_small hw0 hwN hN512 hPtN hℓN (Pt := Pt) (n := n) (q := q))
    (dynFsPubCC_desLen_le hw0 (Pt := Pt) (n := n) (q := q))
    (dynFsPubCC_serLen_le hw0 (Pt := Pt) (n := n) (q := q))
    (fsPubXMax ℓ n q) (dynFsPubRed (Pt := Pt) ℓ C encT)
    (by
      rw [hPubEq]
      refine Computational.Proofs.WordRAM.Session.DynIdBase.redOps_prependIdsRed ?_
      exact redOps_compilePureRed (fsaeadPubCodec ℓ Pt) (pubMacroBundle (Pt := Pt) C ℓ encT)
        pubP rfl rfl
        (fun _ => (fsMacro_lPubOf (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
          (Γ := [.prod .nat wireSaltCtT]) (.snd (.var .zero)) trivial).2.2.2)
        (fun s => Empty.elim s) (fun g => by cases g <;> trivial))
    (Lbody := 26000) (Wtot := 30000)
  · rw [hPubEq]
    refine (hPreBnd (fsPubRedAtomic (Pt := Pt) C ℓ encT)).1.trans ?_
    dsimp only [fsPubRedAtomic, compilePureRed,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
    have h1 : _ ≤ 25000 := (Nat.add_le_add (Nat.add_le_add hBI1 hBH1) hBF1).trans hPL
    exact (Nat.add_le_add_right h1 200).trans (by decide)
  · rw [hPubEq]
    refine (hPreBnd (fsPubRedAtomic (Pt := Pt) C ℓ encT)).2.trans ?_
    dsimp only [fsPubRedAtomic, compilePureRed,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
    have h1 : _ ≤ 20000 := (Nat.add_le_add (Nat.add_le_add hBI2 hBH2) hBF2).trans hPW
    have h2 : compLitW (compilePureComp (pubMacroBundle (Pt := Pt) C ℓ encT) pubP.init) +
        compLitW (compilePureComp (pubMacroBundle (Pt := Pt) C ℓ encT) pubP.handle) +
        compLitW (compilePureComp (pubMacroBundle (Pt := Pt) C ℓ encT) pubP.finish) = 0 := by
      rw [hBI3, hBH3, hBF3]; exact hPLit
    have h3 : 3 * (compLitW (compilePureComp (pubMacroBundle (Pt := Pt) C ℓ encT) pubP.init) +
        compLitW (compilePureComp (pubMacroBundle (Pt := Pt) C ℓ encT) pubP.handle) +
        compLitW (compilePureComp (pubMacroBundle (Pt := Pt) C ℓ encT) pubP.finish)) = 0 := by
      rw [h2]
    exact (Nat.add_le_add h3.le h1).trans (by decide)
  · dsimp only [SessChainBudget.tight36]; norm_num
  · dsimp only [SessChainBudget.tight36]; norm_num
  · norm_num

private theorem hyb_sum6_L1 {lI lHP lR lPO lCD lF1 lF2 : ℕ}
    (hI : lI ≤ 1500) (hPR : lHP + lR ≤ 259200) (hOth : lCD + lPO + max lF1 lF2 ≤ 1000) :
    lI + lHP + lR + lPO + lCD + lF1 ≤ 261700 := by omega

private theorem hyb_sum6_L2 {lI lHP lR lPO lCD lF1 lF2 : ℕ}
    (hI : lI ≤ 1500) (hPR : lHP + lR ≤ 259200) (hOth : lCD + lPO + max lF1 lF2 ≤ 1000) :
    lI + lHP + lR + lPO + lCD + lF2 ≤ 261700 := by omega

private theorem hyb_sum6_W1 {litI litHP litR litPO litCD litF1 litF2 wI wHP wR wPO wCD wF1 wF2 : ℕ}
    (hIL : litI ≤ 500) (hPRL : litHP + litR ≤ 30000) (hOL : litCD + litPO + max litF1 litF2 = 0)
    (hIW : wI = 0) (hPRW : wHP + wR ≤ 550000) (hOW : wCD + wPO + max wF1 wF2 = 0) :
    3 * (litI + litHP + litR + litPO + litCD + litF1) +
      (wI + wHP + wR + wPO + wCD + wF1) ≤ 800000 := by omega

private theorem hyb_sum6_W2 {litI litHP litR litPO litCD litF1 litF2 wI wHP wR wPO wCD wF1 wF2 : ℕ}
    (hIL : litI ≤ 500) (hPRL : litHP + litR ≤ 30000) (hOL : litCD + litPO + max litF1 litF2 = 0)
    (hIW : wI = 0) (hPRW : wHP + wR ≤ 550000) (hOW : wCD + wPO + max wF1 wF2 = 0) :
    3 * (litI + litHP + litR + litPO + litCD + litF2) +
      (wI + wHP + wR + wPO + wCD + wF2) ≤ 800000 := by omega

private theorem fs_prgRed_tight36 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red2StaticCap SessChainBudget.tight36.tierS_B SessChainBudget.tight36.tierS_L
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).prgRedZero m) ∧
    Red2StaticCap SessChainBudget.tight36.tierS_B SessChainBudget.tight36.tierS_L
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).prgRedAuth m) := by
  obtain ⟨_, _, _, _, _, _, hfqLt, hfuelLt⟩ := fs_hWidth_caps hWin hℓ hW
  have hbq200 : bits (fsQ q) ≤ 200 := (bits_le_of_lt_two_pow (by decide) hfqLt).trans (by omega)
  have hbfuel200 : bits ((maxForwardJumps + 1) * fsQ q) ≤ 200 :=
    (bits_le_of_lt_two_pow (by decide) hfuelLt).trans (by omega)
  have hbM : bits maxForwardJumps ≤ 200 := by
    unfold maxForwardJumps; exact (bits_le_of_lt_two_pow (by decide) (by norm_num : 25000 < 2 ^ 15)).trans (by omega)
  have hbM1 : bits (maxForwardJumps + 1) ≤ 200 := by
    unfold maxForwardJumps; exact (bits_le_of_lt_two_pow (by decide) (by norm_num : 25001 < 2 ^ 15)).trans (by omega)
  have hbm : bits (m / 2) ≤ 200 := by
    have hlt : m / 2 < 2 ^ 193 := by
      have hmf : maxForwardJumps = 25000 := rfl
      have : 2 ^ 192 + 25002 < 2 ^ 193 := by norm_num
      omega
    exact (bits_le_of_lt_two_pow (by decide) hlt).trans (by omega)
  have hb0 : bits 0 ≤ 200 := by decide
  let I₀ := Iface.withSamp
    (CryptoGames.PRG.Costed.prgIface
      (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
        Unit (CryptoGames.CBC.Plain ℓ) CryptoVerification.LibsignalSession.LCt))
    (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct)
      (CryptoGames.Ratchet.LibsignalInst.lIdeal C
        Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT) 1)
  have hPR :
      let ae := CryptoGames.Ratchet.LibsignalInst.lAeadR C
        Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT defaultIdOf
      let G := CryptoGames.Ratchet.LibsignalInst.lChainPRG C.F
      let cP := CryptoGames.FSAEAD.Thm5.Costed.hybHandlePreC (I₀ := I₀) ae G 1 1 maxForwardJumps
        (fsQ q) (m / 2) 0 (CryptoGames.FSAEAD.Thm5.isLookaheadHop m)
        (fun {_} ia => Comp.sample (I := I₀.withSamp _) (Sum.inl (Sum.inr ())) ia) none none
      let cR := CryptoGames.FSAEAD.Thm5.Costed.hybResumeC (I₀ := I₀) ae G 1 1 maxForwardJumps
        (fsQ q) (CryptoGames.FSAEAD.Thm5.isLookaheadHop m)
      macroCompLen hybOpLBound prgSampLBound (fun _ => 1130) cP +
        macroCompLen hybOpLBound prgSampLBound (fun _ => 1130) cR ≤ 259200 ∧
      (compOpW hybOpWBound cP + compSQWeight prgSampWBound (fun _ => 0) cP) +
        (compOpW hybOpWBound cR + compSQWeight prgSampWBound (fun _ => 0) cR) ≤ 550000 ∧
      (compLitW cP + compOpW (fun _ => 80) cP + compSQWeight prgSampLitBound (fun _ => 0) cP) +
        (compLitW cR + compOpW (fun _ => 80) cR + compSQWeight prgSampLitBound (fun _ => 0) cR) ≤
          30000 := by
    intro ae G cP cR
    refine ⟨?_, ?_, ?_⟩
    · rw [TightAdviceAstBridge.macroCompLen_eq_ast hybOpLBound prgSampLBound _ cP,
        TightAdviceAstBridge.macroCompLen_eq_ast hybOpLBound prgSampLBound _ cR]
      dsimp only [cP, cR, ae, G]; auto_ast
    · rw [TightAdviceAstBridge.compOpW_eq_ast hybOpWBound cP,
        TightAdviceAstBridge.compOpW_eq_ast hybOpWBound cR,
        TightAdviceAstBridge.compSQWeight_eq_ast prgSampWBound _ cP,
        TightAdviceAstBridge.compSQWeight_eq_ast prgSampWBound _ cR]
      dsimp only [cP, cR, ae, G]; auto_ast
    · rw [TightAdviceAstBridge.compLitW_eq_ast cP, TightAdviceAstBridge.compLitW_eq_ast cR,
        TightAdviceAstBridge.compOpW_eq_ast _ cP, TightAdviceAstBridge.compOpW_eq_ast _ cR,
        TightAdviceAstBridge.compSQWeight_eq_ast prgSampLitBound _ cP,
        TightAdviceAstBridge.compSQWeight_eq_ast prgSampLitBound _ cR]
      dsimp only [cP, cR, ae, G]; auto_ast
  have hOth := hyb_otherPhases_caps
    (ae := CryptoGames.Ratchet.LibsignalInst.lAeadR C
      Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT defaultIdOf)
    (G := CryptoGames.Ratchet.LibsignalInst.lChainPRG C.F)
    (I₀ := I₀)
    (sL := prgSampLBound)
    (sW := prgSampWBound)
    (sLit := prgSampLitBound)
    (qL := fun _ => 1130) (qW := fun _ => 0) (qLit := fun _ => 0)
    le_rfl rfl rfl (CryptoGames.FSAEAD.Thm5.isLookaheadHop m)
  dsimp only [I₀] at hPR hOth
  constructor
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst,
      Computational.Proofs.WordRAM.Session.FsReSamp.FsCoin2CodeR.compile, dynFsPrgRedZero]
    by_cases hm' : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
    · have hEq : dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m =
          fsPrgRedZeroAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m := by
        unfold dynFsPrgRedZeroExt guardTwoStageRed; simp only [hℓ, hm', and_self, ↓reduceIte]
      rw [hEq]
      apply fs_hCoin2Dyn C encT hw0 hWin hℓ hW hPt (fsPrgRedZeroAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m)
      · exact ⟨fs_hPrgSmall hℓ _, fs_hPrgSmall hℓ _, fs_hPrgSmall hℓ _,
               fs_hPrgSmall hℓ _, fs_hPrgSmall hℓ _, fs_hPrgSmall hℓ _⟩
      · intro pe fL
        dsimp only [pe, fL, fsPrgRedZeroAtomicExt, compilePureTwoStageRed,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume]
        refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (fs_hPrgBundle (C := C) (encT := encT) hℓ _).1
          (fs_hPrgBundle (C := C) (encT := encT) hℓ _).1)
          (fs_hPrgBundle (C := C) (encT := encT) hℓ _).1)
          (fs_hPrgBundle (C := C) (encT := encT) hℓ _).1)
          (fs_hPrgBundle (C := C) (encT := encT) hℓ _).1)
          (fs_hPrgBundle (C := C) (encT := encT) hℓ _).1).trans ?_
        dsimp only [CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg]
        exact hyb_sum6_L1 (hOth.2.2.2.1 (m / 2) hbm).1 hPR.1 hOth.1
      · dsimp only [fsPrgRedZeroAtomicExt, compilePureTwoStageRed,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume]
        refine (Nat.add_le_add
          (Nat.mul_le_mul_left 3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.2
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.2)
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.2)
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.2)
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.2)
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.2))
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.1
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.1)
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.1)
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.1)
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.1)
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.1)).trans ?_
        dsimp only [CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg]
        exact hyb_sum6_W1 (hOth.2.2.2.1 (m / 2) hbm).2.2 hPR.2.2 hOth.2.2.1
          (hOth.2.2.2.1 (m / 2) hbm).2.1 hPR.2.1 hOth.2.1
    · have hEq : dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m =
          dummyTwoStageRed (O := dynExtOps (atomicFsOps ℓ Pt C encT)) (I := coinOnlyBaseIface ℓ Pt)
            (C := fsaeadRatchetCodec ℓ Pt) .unit (.inl .none) .unit (.bool false) := by
        unfold dynFsPrgRedZeroExt guardTwoStageRed; simp only [hm', and_false, ↓reduceIte]
      rw [hEq]
      apply fs_hCoin2Dyn C encT hw0 hWin hℓ hW hPt _
      · dsimp only [dummyTwoStageRed, Expr.wkClosed, Expr.renameM, CompOps, ExprOps]
        exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
      · intro pe fL
        simp only [pe, fL, dummyTwoStageRed, Expr.wkClosed, Expr.renameM,
          liftCompLen, liftExprLen, qFree, tightExprLen, Bool.and_self, ↓reduceIte]
        omega
      · dsimp only [dummyTwoStageRed, Expr.wkClosed, Expr.renameM,
          compLitW, compOpW, exprLitW, exprOpW]
        omega
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst,
      Computational.Proofs.WordRAM.Session.FsReSamp.FsCoin2CodeR.compile, dynFsPrgRedAuth]
    by_cases hm' : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
    · have hEq : dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m =
          fsPrgRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m := by
        unfold dynFsPrgRedAuthExt guardTwoStageRed; simp only [hℓ, hm', and_self, ↓reduceIte]
      rw [hEq]
      apply fs_hCoin2Dyn C encT hw0 hWin hℓ hW hPt (fsPrgRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m)
      · exact ⟨fs_hPrgSmall hℓ _, fs_hPrgSmall hℓ _, fs_hPrgSmall hℓ _,
               fs_hPrgSmall hℓ _, fs_hPrgSmall hℓ _, fs_hPrgSmall hℓ _⟩
      · intro pe fL
        dsimp only [pe, fL, fsPrgRedAuthAtomicExt, compilePureTwoStageRed,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume]
        refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (fs_hPrgBundle (C := C) (encT := encT) hℓ _).1
          (fs_hPrgBundle (C := C) (encT := encT) hℓ _).1)
          (fs_hPrgBundle (C := C) (encT := encT) hℓ _).1)
          (fs_hPrgBundle (C := C) (encT := encT) hℓ _).1)
          (fs_hPrgBundle (C := C) (encT := encT) hℓ _).1)
          (fs_hPrgBundle (C := C) (encT := encT) hℓ _).1).trans ?_
        dsimp only [CryptoGames.FSAEAD.Thm5.Costed.prgRedAuthProg]
        exact hyb_sum6_L2 (hOth.2.2.2.1 (m / 2) hbm).1 hPR.1 hOth.1
      · dsimp only [fsPrgRedAuthAtomicExt, compilePureTwoStageRed,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume]
        refine (Nat.add_le_add
          (Nat.mul_le_mul_left 3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.2
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.2)
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.2)
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.2)
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.2)
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.2))
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.1
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.1)
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.1)
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.1)
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.1)
            (fs_hPrgBundle (C := C) (encT := encT) hℓ _).2.1)).trans ?_
        dsimp only [CryptoGames.FSAEAD.Thm5.Costed.prgRedAuthProg]
        exact hyb_sum6_W2 (hOth.2.2.2.1 (m / 2) hbm).2.2 hPR.2.2 hOth.2.2.1
          (hOth.2.2.2.1 (m / 2) hbm).2.1 hPR.2.1 hOth.2.1
    · have hEq : dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m =
          dummyTwoStageRed (O := dynExtOps (atomicFsOps ℓ Pt C encT)) (I := coinOnlyBaseIface ℓ Pt)
            (C := fsaeadRatchetCodec ℓ Pt) .unit (.inl .none) .unit (.bool false) := by
        unfold dynFsPrgRedAuthExt guardTwoStageRed; simp only [hm', and_false, ↓reduceIte]
      rw [hEq]
      apply fs_hCoin2Dyn C encT hw0 hWin hℓ hW hPt _
      · dsimp only [dummyTwoStageRed, Expr.wkClosed, Expr.renameM, CompOps, ExprOps]
        exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
      · intro pe fL
        simp only [pe, fL, dummyTwoStageRed, Expr.wkClosed, Expr.renameM,
          liftCompLen, liftExprLen, qFree, tightExprLen, Bool.and_self, ↓reduceIte]
        omega
      · dsimp only [dummyTwoStageRed, Expr.wkClosed, Expr.renameM,
          compLitW, compOpW, exprLitW, exprOpW]
        omega

private theorem fs_multiRed_tight36 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (la : Bool) :
    Red2StaticCap SessChainBudget.tight36.tierS_B SessChainBudget.tight36.tierS_L
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).multiRed la) ∧
    Red2StaticCap SessChainBudget.tight36.tierS_B SessChainBudget.tight36.tierS_L
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).multiRedAuth la) := by
  obtain ⟨_, _, _, _, _, _, hfqLt, hfuelLt⟩ := fs_hWidth_caps hWin hℓ hW
  have hbq200 : bits (fsQ q) ≤ 200 := (bits_le_of_lt_two_pow (by decide) hfqLt).trans (by omega)
  have hbfuel200 : bits ((maxForwardJumps + 1) * fsQ q) ≤ 200 :=
    (bits_le_of_lt_two_pow (by decide) hfuelLt).trans (by omega)
  have hbM : bits maxForwardJumps ≤ 200 := by
    unfold maxForwardJumps; exact (bits_le_of_lt_two_pow (by decide) (by norm_num : 25000 < 2 ^ 15)).trans (by omega)
  have hbM1 : bits (maxForwardJumps + 1) ≤ 200 := by
    unfold maxForwardJumps; exact (bits_le_of_lt_two_pow (by decide) (by norm_num : 25001 < 2 ^ 15)).trans (by omega)
  have hbLa : bits (fsQ q + (maxForwardJumps + 1)) ≤ 200 := by
    have hlt : fsQ q + (maxForwardJumps + 1) < 2 ^ 193 := by
      have hm : maxForwardJumps = 25000 := rfl
      have : 2 ^ 192 + 25001 < 2 ^ 193 := by norm_num
      omega
    exact (bits_le_of_lt_two_pow (by decide) hlt).trans (by omega)
  have hbN : bits (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) ≤ 200 := by
    cases la
    · exact hbq200
    · exact hbLa
  let I₀ := CryptoGames.OTCCA.Costed.otccaIface
    (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
      Unit (CryptoGames.CBC.Plain ℓ) CryptoVerification.LibsignalSession.LCt)
    (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
    (CryptoGames.Ratchet.LibsignalInst.lIdeal C
      Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT) 1
  have hPR :
      let ae := CryptoGames.Ratchet.LibsignalInst.lAeadR C
        Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT defaultIdOf
      let G := CryptoGames.Ratchet.LibsignalInst.lChainPRG C.F
      let idl := CryptoGames.Ratchet.LibsignalInst.lIdeal C
        Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT
      let N := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
      let cP := CryptoGames.FSAEAD.Thm5.Costed.hybHandlePreC (I₀ := I₀) ae G 1 1 maxForwardJumps
        (fsQ q) N N la
        (fun {_} ia => Comp.sample (I := I₀.withSamp _) (Sum.inl ()) ia)
        (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialEncC ae G 1 1 idl 1))
        (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialDecC ae G 1 1 idl 1))
      let cR := CryptoGames.FSAEAD.Thm5.Costed.hybResumeC (I₀ := I₀) ae G 1 1 maxForwardJumps
        (fsQ q) la
      macroCompLen hybOpLBound multiSampLBound (fun _ => 1130) cP +
        macroCompLen hybOpLBound multiSampLBound (fun _ => 1130) cR ≤ 259200 ∧
      (compOpW hybOpWBound cP + compSQWeight multiSampWBound (fun _ => 0) cP) +
        (compOpW hybOpWBound cR + compSQWeight multiSampWBound (fun _ => 0) cR) ≤ 550000 ∧
      (compLitW cP + compOpW (fun _ => 80) cP + compSQWeight multiSampLitBound (fun _ => 0) cP) +
        (compLitW cR + compOpW (fun _ => 80) cR + compSQWeight multiSampLitBound (fun _ => 0) cR) ≤
          30000 := by
    intro ae G idl N cP cR
    refine ⟨?_, ?_, ?_⟩
    · rw [TightAdviceAstBridge.macroCompLen_eq_ast hybOpLBound multiSampLBound _ cP,
        TightAdviceAstBridge.macroCompLen_eq_ast hybOpLBound multiSampLBound _ cR]
      dsimp only [cP, cR, ae, G, idl, N]; auto_ast
    · rw [TightAdviceAstBridge.compOpW_eq_ast hybOpWBound cP,
        TightAdviceAstBridge.compOpW_eq_ast hybOpWBound cR,
        TightAdviceAstBridge.compSQWeight_eq_ast multiSampWBound _ cP,
        TightAdviceAstBridge.compSQWeight_eq_ast multiSampWBound _ cR]
      dsimp only [cP, cR, ae, G, idl, N]; auto_ast
    · rw [TightAdviceAstBridge.compLitW_eq_ast cP, TightAdviceAstBridge.compLitW_eq_ast cR,
        TightAdviceAstBridge.compOpW_eq_ast _ cP, TightAdviceAstBridge.compOpW_eq_ast _ cR,
        TightAdviceAstBridge.compSQWeight_eq_ast multiSampLitBound _ cP,
        TightAdviceAstBridge.compSQWeight_eq_ast multiSampLitBound _ cR]
      dsimp only [cP, cR, ae, G, idl, N]; auto_ast
  have hOth := hyb_otherPhases_caps
    (ae := CryptoGames.Ratchet.LibsignalInst.lAeadR C
      Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT defaultIdOf)
    (G := CryptoGames.Ratchet.LibsignalInst.lChainPRG C.F)
    (I₀ := I₀)
    (sL := multiSampLBound)
    (sW := multiSampWBound)
    (sLit := multiSampLitBound)
    (qL := fun _ => 1130) (qW := fun _ => 0) (qLit := fun _ => 0)
    le_rfl rfl rfl la
  dsimp only [I₀] at hPR hOth
  constructor
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv2Code.compile, dynFsMultiRed]
    have hEq : dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la =
        fsMultiRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la := by
      unfold dynFsMultiRedExt guardTwoStageRed; simp only [hℓ, ↓reduceIte]
    rw [hEq]
    apply fs_hAdv2Dyn C encT hw0 hWin hℓ hW hPt (fsMultiRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la)
    · exact ⟨fs_hMultiSmall hℓ _, fs_hMultiSmall hℓ _, fs_hMultiSmall hℓ _,
             fs_hMultiSmall hℓ _, fs_hMultiSmall hℓ _, fs_hMultiSmall hℓ _⟩
    · intro pe fL
      dsimp only [pe, fL, fsMultiRedAtomicExt, compilePureTwoStageRed,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume]
      refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (fs_hMultiBundle (C := C) (encT := encT) hℓ _).1
        (fs_hMultiBundle (C := C) (encT := encT) hℓ _).1)
        (fs_hMultiBundle (C := C) (encT := encT) hℓ _).1)
        (fs_hMultiBundle (C := C) (encT := encT) hℓ _).1)
        (fs_hMultiBundle (C := C) (encT := encT) hℓ _).1)
        (fs_hMultiBundle (C := C) (encT := encT) hℓ _).1).trans ?_
      dsimp only [CryptoGames.FSAEAD.Thm5.Costed.multiRedProg]
      exact hyb_sum6_L1 hOth.2.2.2.2.1 hPR.1 hOth.1
    · dsimp only [fsMultiRedAtomicExt, compilePureTwoStageRed,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume]
      refine (Nat.add_le_add
        (Nat.mul_le_mul_left 3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.2
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.2)
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.2)
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.2)
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.2)
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.2))
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.1
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.1)
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.1)
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.1)
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.1)
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.1)).trans ?_
      dsimp only [CryptoGames.FSAEAD.Thm5.Costed.multiRedProg]
      exact hyb_sum6_W1 (hOth.2.2.2.2.2.2.trans (by decide)) hPR.2.2 hOth.2.2.1
        hOth.2.2.2.2.2.1 hPR.2.1 hOth.2.1
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv2Code.compile, dynFsMultiRedAuth]
    have hEq : dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la =
        fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la := by
      unfold dynFsMultiRedAuthExt guardTwoStageRed; simp only [hℓ, ↓reduceIte]
    rw [hEq]
    apply fs_hAdv2Dyn C encT hw0 hWin hℓ hW hPt (fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la)
    · exact ⟨fs_hMultiSmall hℓ _, fs_hMultiSmall hℓ _, fs_hMultiSmall hℓ _,
             fs_hMultiSmall hℓ _, fs_hMultiSmall hℓ _, fs_hMultiSmall hℓ _⟩
    · intro pe fL
      dsimp only [pe, fL, fsMultiRedAuthAtomicExt, compilePureTwoStageRed,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume]
      refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (fs_hMultiBundle (C := C) (encT := encT) hℓ _).1
        (fs_hMultiBundle (C := C) (encT := encT) hℓ _).1)
        (fs_hMultiBundle (C := C) (encT := encT) hℓ _).1)
        (fs_hMultiBundle (C := C) (encT := encT) hℓ _).1)
        (fs_hMultiBundle (C := C) (encT := encT) hℓ _).1)
        (fs_hMultiBundle (C := C) (encT := encT) hℓ _).1).trans ?_
      dsimp only [CryptoGames.FSAEAD.Thm5.Costed.multiRedAuthProg]
      exact hyb_sum6_L2 hOth.2.2.2.2.1 hPR.1 hOth.1
    · dsimp only [fsMultiRedAuthAtomicExt, compilePureTwoStageRed,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume]
      refine (Nat.add_le_add
        (Nat.mul_le_mul_left 3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.2
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.2)
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.2)
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.2)
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.2)
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.2))
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.1
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.1)
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.1)
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.1)
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.1)
          (fs_hMultiBundle (C := C) (encT := encT) hℓ _).2.1)).trans ?_
      dsimp only [CryptoGames.FSAEAD.Thm5.Costed.multiRedAuthProg]
      exact hyb_sum6_W2 (hOth.2.2.2.2.2.2.trans (by decide)) hPR.2.2 hOth.2.2.1
        hOth.2.2.2.2.2.1 hPR.2.1 hOth.2.1

private theorem fs_slotSW_tight36 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).slotSaltRed m) ∧
    Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).slotWireRed m) := by
  have hw64 : 64 ≤ w := hWin.1
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have hN15 : 15 ≤ (2 : ℕ) ^ 192 := by norm_num
  have hN512 : 512 ≤ (2 : ℕ) ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans hN512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  obtain ⟨_, _, _, _, _, _, hfqLt, _⟩ := fs_hWidth_caps hWin hℓ hW
  have hbq200 : bits (fsQ q) ≤ 200 := (bits_le_of_lt_two_pow (by decide) hfqLt).trans (by omega)
  have hbLa : bits (fsQ q + (maxForwardJumps + 1)) ≤ 200 := by
    have hlt : fsQ q + (maxForwardJumps + 1) < 2 ^ 193 := by
      have hm0 : maxForwardJumps = 25000 := rfl
      have : 2 ^ 192 + 25001 < 2 ^ 193 := by norm_num
      omega
    exact (bits_le_of_lt_two_pow (by decide) hlt).trans (by omega)
  have hbk : bits (m / 2) ≤ 200 := by
    have hlt : m / 2 < 2 ^ 193 := by
      have hmf : maxForwardJumps = 25000 := rfl
      have : 2 ^ 192 + 25002 < 2 ^ 193 := by norm_num
      omega
    exact (bits_le_of_lt_two_pow (by decide) hlt).trans (by omega)
  have hbk1 : bits (m / 2 + 1) ≤ 200 := by
    have hlt : m / 2 + 1 < 2 ^ 193 := by
      have hmf : maxForwardJumps = 25000 := rfl
      have : 2 ^ 192 + 25003 < 2 ^ 193 := by norm_num
      omega
    exact (bits_le_of_lt_two_pow (by decide) hlt).trans (by omega)
  have hER := fsEMF_sigParse_extR C encT hw64 (ℓ := ℓ) (Pt := Pt)
  have hEL := fsEMF_sigParse_extOpLen C encT hw64 (ℓ := ℓ) (Pt := Pt)
  have hEW := fsEMF_sigParse_extWOp_tight C encT hw64 hN15 hwN (ℓ := ℓ) (Pt := Pt)
  have hQCSlot := slotOtccaQC_tightCaps C encT hw0 hWin hℓ hW hPt (Pt := Pt)
  have hccSlotS := dynFsSlotCC_small hw0 hwN hN512 hPtN hℓN (Pt := Pt) (n := n) (q := q)
  constructor
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile]
    by_cases hmS : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
    · have hEq : dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT (fsQ q) m =
          fsSlotSaltRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m := by
        dsimp only [dynFsSlotSaltRedExt]; simp only [hℓ, hmS, and_self, ↓reduceIte]
      dsimp only [dynFsSlotSaltRed]; rw [hEq]
      apply fs_hAdv1Dyn C encT hw0 hWin hℓ hW (SlotG Pt ℓ) (fsSampFn ℓ Pt w hw0) rfl _ hER hEL hEW
        (fs_sumInl_opReq0 _) _ hQCSlot _ hccSlotS
        (dynFsSlotCC_desLen_le hw0 (Pt := Pt) (n := n) (q := q))
        (dynFsSlotCC_serLen_le hw0 (Pt := Pt) (n := n) (q := q)) (fsOtherXMax ℓ n q)
        (fsSlotSaltRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m)
      · exact ⟨fs_hSwSlotSmall hℓ _, fs_hSwSlotSmall hℓ _, fs_hSwSlotSmall hℓ _⟩
      · have hbN : bits (if CryptoGames.FSAEAD.Thm5.isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q) ≤ 200 := by
          split_ifs; exact hbLa; exact hbq200
        let sP := CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltRedProg (Pt := Pt) C
          Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT defaultIdOf 1 1
          (if CryptoGames.FSAEAD.Thm5.isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q)
          (m / 2) (fsQ q)
        obtain ⟨hSL, _, _⟩ := slotSaltRedProg_caps (ℓ := ℓ) (Pt := Pt) C encT
          (if CryptoGames.FSAEAD.Thm5.isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q)
          (m / 2) (fsQ q) hbN hbk hbk1 hbq200
        dsimp only [fsSlotSaltRedAtomicExt, compilePureRed,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
        have h1 := (fs_hSwSlotBundle (C := C) (encT := encT) hℓ sP.init).1
        have h2 := (fs_hSwSlotBundle (C := C) (encT := encT) hℓ sP.handle).1
        have h3 := (fs_hSwSlotBundle (C := C) (encT := encT) hℓ sP.finish).1
        exact (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans (hSL.trans (by decide : 98000 ≤ 100000))
      · have hbN : bits (if CryptoGames.FSAEAD.Thm5.isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q) ≤ 200 := by
          split_ifs; exact hbLa; exact hbq200
        let sP := CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltRedProg (Pt := Pt) C
          Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT defaultIdOf 1 1
          (if CryptoGames.FSAEAD.Thm5.isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q)
          (m / 2) (fsQ q)
        obtain ⟨_, hSW, hSLit⟩ := slotSaltRedProg_caps (ℓ := ℓ) (Pt := Pt) C encT
          (if CryptoGames.FSAEAD.Thm5.isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q)
          (m / 2) (fsQ q) hbN hbk hbk1 hbq200
        dsimp only [fsSlotSaltRedAtomicExt, compilePureRed,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
        obtain ⟨_, hW1, hL1⟩ := fs_hSwSlotBundle (C := C) (encT := encT) hℓ sP.init
        obtain ⟨_, hW2, hL2⟩ := fs_hSwSlotBundle (C := C) (encT := encT) hℓ sP.handle
        obtain ⟨_, hW3, hL3⟩ := fs_hSwSlotBundle (C := C) (encT := encT) hℓ sP.finish
        have hLitSum : _ ≤ 8000 := (Nat.add_le_add (Nat.add_le_add hL1 hL2) hL3).trans (by linarith)
        have hWSum : _ ≤ 180000 := (Nat.add_le_add (Nat.add_le_add hW1 hW2) hW3).trans (by linarith)
        exact (Nat.add_le_add (Nat.mul_le_mul_left 3 hLitSum) hWSum).trans (by decide : 3 * 8000 + 180000 ≤ 500000)
    · let R_d := Computational.Proofs.WordRAM.Session.DynIdsFsSim.liftStaticRed
        ((fsCostedRedsBoundedWitness (Pt := Pt) C CryptoVerification.LibsignalProtoCodec.protoSignalCodec
          ℓ encT defaultIdOf).slotSaltRed m)
      have hEq : dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT (fsQ q) m = R_d := by
        dsimp only [dynFsSlotSaltRedExt, R_d]; simp only [hmS, and_false, ↓reduceIte]
      dsimp only [dynFsSlotSaltRed]; rw [hEq]
      apply fs_hAdv1Dyn C encT hw0 hWin hℓ hW (SlotG Pt ℓ) (fsSampFn ℓ Pt w hw0) rfl _ hER hEL hEW
        (fs_sumInl_opReq0 _) _ hQCSlot _ hccSlotS
        (dynFsSlotCC_desLen_le hw0 (Pt := Pt) (n := n) (q := q))
        (dynFsSlotCC_serLen_le hw0 (Pt := Pt) (n := n) (q := q)) (fsOtherXMax ℓ n q) R_d
      · dsimp only [R_d, Computational.Proofs.WordRAM.Session.DynIdsFsSim.liftStaticRed,
          fsCostedRedsBoundedWitness, liftStaticC, liftStaticE, CompOps, ExprOps]
        exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
      · dsimp only [R_d, Computational.Proofs.WordRAM.Session.DynIdsFsSim.liftStaticRed,
          fsCostedRedsBoundedWitness, liftStaticC, liftStaticE, liftCompLen, liftExprLen, qFree,
          tightExprLen]; simp only [Bool.and_true, ↓reduceIte]; omega
      · dsimp only [R_d, Computational.Proofs.WordRAM.Session.DynIdsFsSim.liftStaticRed,
          fsCostedRedsBoundedWitness, liftStaticC, liftStaticE, compLitW, compOpW, exprLitW, exprOpW]; omega
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile]
    by_cases hmS : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
    · have hEq : dynFsSlotWireRedExt (Pt := Pt) ℓ C encT (fsQ q) m =
          fsSlotWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m := by
        dsimp only [dynFsSlotWireRedExt]; simp only [hℓ, hmS, and_self, ↓reduceIte]
      dsimp only [dynFsSlotWireRed]; rw [hEq]
      apply fs_hAdv1Dyn C encT hw0 hWin hℓ hW (SlotG Pt ℓ) (fsSampFn ℓ Pt w hw0) rfl _ hER hEL hEW
        (fs_sumInl_opReq0 _) _ hQCSlot _ hccSlotS
        (dynFsSlotCC_desLen_le hw0 (Pt := Pt) (n := n) (q := q))
        (dynFsSlotCC_serLen_le hw0 (Pt := Pt) (n := n) (q := q)) (fsOtherXMax ℓ n q)
        (fsSlotWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m)
      · exact ⟨fs_hSwSlotSmall hℓ _, fs_hSwSlotSmall hℓ _, fs_hSwSlotSmall hℓ _⟩
      · let swP := CryptoGames.Ratchet.LibsignalInst.Costed.slotWireRedProg (Pt := Pt) C
          Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT defaultIdOf 1 1
          (m / 2) (fsQ q)
        obtain ⟨hSL, _, _⟩ := slotWireRedProg_caps (ℓ := ℓ) (Pt := Pt) C encT (m / 2) (fsQ q) hbk hbk1 hbq200
        dsimp only [fsSlotWireRedAtomicExt, compilePureRed,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
        have h1 := (fs_hSwSlotBundle (C := C) (encT := encT) hℓ swP.init).1
        have h2 := (fs_hSwSlotBundle (C := C) (encT := encT) hℓ swP.handle).1
        have h3 := (fs_hSwSlotBundle (C := C) (encT := encT) hℓ swP.finish).1
        exact (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans (hSL.trans (by decide : 98000 ≤ 100000))
      · let swP := CryptoGames.Ratchet.LibsignalInst.Costed.slotWireRedProg (Pt := Pt) C
          Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT defaultIdOf 1 1
          (m / 2) (fsQ q)
        obtain ⟨_, hSW, hSLit⟩ := slotWireRedProg_caps (ℓ := ℓ) (Pt := Pt) C encT (m / 2) (fsQ q) hbk hbk1 hbq200
        dsimp only [fsSlotWireRedAtomicExt, compilePureRed,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
        obtain ⟨_, hW1, hL1⟩ := fs_hSwSlotBundle (C := C) (encT := encT) hℓ swP.init
        obtain ⟨_, hW2, hL2⟩ := fs_hSwSlotBundle (C := C) (encT := encT) hℓ swP.handle
        obtain ⟨_, hW3, hL3⟩ := fs_hSwSlotBundle (C := C) (encT := encT) hℓ swP.finish
        have hLitSum : _ ≤ 8000 := (Nat.add_le_add (Nat.add_le_add hL1 hL2) hL3).trans (by linarith)
        have hWSum : _ ≤ 180000 := (Nat.add_le_add (Nat.add_le_add hW1 hW2) hW3).trans (by linarith)
        exact (Nat.add_le_add (Nat.mul_le_mul_left 3 hLitSum) hWSum).trans (by decide : 3 * 8000 + 180000 ≤ 500000)
    · let R_d := Computational.Proofs.WordRAM.Session.DynIdsFsSim.liftStaticRed
        ((fsCostedRedsBoundedWitness (Pt := Pt) C CryptoVerification.LibsignalProtoCodec.protoSignalCodec
          ℓ encT defaultIdOf).slotWireRed m)
      have hEq : dynFsSlotWireRedExt (Pt := Pt) ℓ C encT (fsQ q) m = R_d := by
        dsimp only [dynFsSlotWireRedExt, R_d]; simp only [hmS, and_false, ↓reduceIte]
      dsimp only [dynFsSlotWireRed]; rw [hEq]
      apply fs_hAdv1Dyn C encT hw0 hWin hℓ hW (SlotG Pt ℓ) (fsSampFn ℓ Pt w hw0) rfl _ hER hEL hEW
        (fs_sumInl_opReq0 _) _ hQCSlot _ hccSlotS
        (dynFsSlotCC_desLen_le hw0 (Pt := Pt) (n := n) (q := q))
        (dynFsSlotCC_serLen_le hw0 (Pt := Pt) (n := n) (q := q)) (fsOtherXMax ℓ n q) R_d
      · dsimp only [R_d, Computational.Proofs.WordRAM.Session.DynIdsFsSim.liftStaticRed,
          fsCostedRedsBoundedWitness, liftStaticC, liftStaticE, CompOps, ExprOps]
        exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
      · dsimp only [R_d, Computational.Proofs.WordRAM.Session.DynIdsFsSim.liftStaticRed,
          fsCostedRedsBoundedWitness, liftStaticC, liftStaticE, liftCompLen, liftExprLen, qFree,
          tightExprLen]; simp only [Bool.and_true, ↓reduceIte]; omega
      · dsimp only [R_d, Computational.Proofs.WordRAM.Session.DynIdsFsSim.liftStaticRed,
          fsCostedRedsBoundedWitness, liftStaticC, liftStaticE, compLitW, compOpW, exprLitW, exprOpW]; omega

private theorem fs_lSalt_lWire_tight36 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
      (dynFsCompiledReds ℓ Pt C encT w hw0 n q).lSaltRed ∧
    Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
      (dynFsCompiledReds ℓ Pt C encT w hw0 n q).lWireRed := by
  have hw64 : 64 ≤ w := hWin.1
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have hN15 : 15 ≤ (2 : ℕ) ^ 192 := by norm_num
  have hN512 : 512 ≤ (2 : ℕ) ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans hN512
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)
  obtain ⟨_, _, _, _, _, _, hfqLt, _⟩ := fs_hWidth_caps hWin hℓ hW
  have hbq192 : bits (fsQ q) ≤ 192 := bits_le_of_lt_two_pow (by decide) hfqLt
  have hccSlotS := dynFsSlotCC_small hw0 hwN hN512 hPtN hℓN (Pt := Pt) (n := n) (q := q)
  constructor
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile]
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) SaltPrfG
    obtain ⟨hIdL, hIdW, hIdLit, hIdH⟩ := fs_hIdealSalt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
    have hLSaltBundle : ∀ {Γ t} (c : Comp _ _ Γ t),
        let cC := compilePureComp (lSaltMacroBundleExt (Pt := Pt) ℓ C encT) c
        let sL : _ → ℕ := fun s => match s with | .inl (.inr ()) => 6600 | _ => 100
        let sW : _ → ℕ := fun s => match s with | .inl (.inr ()) => 34000 | _ => 0
        let sLit : _ → ℕ := fun s => match s with | .inl (.inr ()) => 120 | _ => 0
        liftCompLen (saltPrfTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG)
          (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (saltPrfTargetIface ℓ Pt))
          (dynOpLen fsOpLenTight) 75 (fun _ => 1100) cC ≤
          macroCompLen swOpLBound sL (fun _ => 1130) c ∧
        compOpW (dynOpW (fsOpWTight ℓ)) cC ≤
          compOpW swOpWBound c + compSQWeight sW (fun _ => 0) c ∧
        compLitW cC ≤
          compLitW c + compOpW (fun _ => 80) c + compSQWeight sLit (fun _ => 0) c := by
      intro Γ t c cC sL sW sLit
      refine ⟨?_, ?_, ?_⟩
      · refine (liftCompLen_compilePureComp_le (lSaltMacroBundleExt (Pt := Pt) ℓ C encT) _ _ _ _ _ _ c).trans ?_
        refine macroCompLen_mono (fun o => (swOpMacroExt_caps hℓ pe o).1) (fun s => ?_) (fun g => ?_) c
        · rcases s with (e | ⟨⟩) | (⟨⟩ | N | e)
          · exact nomatch e
          · dsimp only [lSaltMacroBundleExt, lSaltMacroBundle, sL]; exact hIdL
          · simp only [lSaltMacroBundleExt, lSaltMacroBundle, sL, liftStaticC, liftStaticE, noStbl,
              Option.isSome, Bool.false_eq_true, liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte, ↓reduceDIte]; omega
          · simp only [lSaltMacroBundleExt, lSaltMacroBundle, sL, liftStaticC, liftStaticE, noStbl,
              Option.isSome, Bool.false_eq_true, liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte, ↓reduceDIte]; omega
          · exact nomatch e
        · simp only [lSaltMacroBundleExt, lSaltMacroBundle, liftStaticC, liftStaticE,
            liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte]; omega
      · rw [compOpW_compilePureComp_eq]
        refine Nat.add_le_add
          (compOpW_mono (fun o => (swOpMacroExt_caps hℓ pe o).2.1) c)
          (compSQWeight_mono (fun s => ?_) (fun _ => le_rfl) c)
        rcases s with (e | ⟨⟩) | (⟨⟩ | N | e)
        · exact nomatch e
        · exact hIdW
        · exact le_rfl
        · exact le_rfl
        · exact nomatch e
      · rw [compLitW_compilePureComp_eq]
        refine Nat.add_le_add (Nat.add_le_add le_rfl
          (compOpW_mono (fun o => (swOpMacroExt_caps hℓ pe o).2.2.1) c))
          (compSQWeight_mono (fun s => ?_) (fun _ => le_rfl) c)
        rcases s with (e | ⟨⟩) | (⟨⟩ | N | e)
        · exact nomatch e
        · exact hIdLit
        · exact le_rfl
        · exact le_rfl
        · exact nomatch e
    let lSP := CryptoGames.Ratchet.LibsignalInst.Costed.lSaltRedProg (Pt := Pt) C
      Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT defaultIdOf 1 1
    obtain ⟨hLL, hLW, hLLit⟩ := lSaltRedProg_caps (ℓ := ℓ) (Pt := Pt) C encT
    have hEqS : dynFsLSaltRedExt (Pt := Pt) ℓ C encT = fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT := by
      dsimp only [dynFsLSaltRedExt]; simp only [hℓ, ↓reduceIte]
    dsimp only [dynFsLSaltRed]; rw [hEqS]
    apply fs_hAdv1Dyn C encT hw0 hWin hℓ hW SaltPrfG (fsSampFn ℓ Pt w hw0) rfl _
      (fsEMF_sigParse_extR C encT hw64 (ℓ := ℓ) (Pt := Pt))
      (fsEMF_sigParse_extOpLen C encT hw64 (ℓ := ℓ) (Pt := Pt))
      (fsEMF_sigParse_extWOp_tight C encT hw64 hN15 hwN (ℓ := ℓ) (Pt := Pt))
      (fs_sumInl_opReq0 _) _ (saltPrfQC_tightCaps C encT hw0 hWin hℓ hW hPt (Pt := Pt)) _
      hccSlotS (dynFsSlotCC_desLen_le hw0 (Pt := Pt) (n := n) (q := q))
      (dynFsSlotCC_serLen_le hw0 (Pt := Pt) (n := n) (q := q)) (fsOtherXMax ℓ n q)
      (fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT)
    · have hSmC : ∀ {Γ t} (c : Comp _ _ Γ t),
          CompOps fsSmallHmacOpExt (compilePureComp (lSaltMacroBundleExt (Pt := Pt) ℓ C encT) c) :=
        fun c => Computational.Proofs.WordRAM.Session.FsExtCode.compOps_compilePureComp
          (lSaltMacroBundleExt (Pt := Pt) ℓ C encT)
          (fun o => (swOpMacroExt_caps hℓ pe o).2.2.2)
          (fun s => by
            rcases s with (e | ⟨⟩) | (⟨⟩ | N | e)
            · exact nomatch e
            · exact hIdH
            · trivial
            · trivial
            · exact nomatch e)
          (fun _ => trivial) c
      exact ⟨hSmC _, hSmC _, hSmC _⟩
    · dsimp only [fsLSaltRedAtomicExt, compilePureRed,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
      exact (Nat.add_le_add (Nat.add_le_add (hLSaltBundle lSP.init).1 (hLSaltBundle lSP.handle).1)
        (hLSaltBundle lSP.finish).1).trans (hLL.trans (by decide : 50000 ≤ 100000))
    · dsimp only [fsLSaltRedAtomicExt, compilePureRed,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
      obtain ⟨_, hW1, hL1⟩ := hLSaltBundle lSP.init
      obtain ⟨_, hW2, hL2⟩ := hLSaltBundle lSP.handle
      obtain ⟨_, hW3, hL3⟩ := hLSaltBundle lSP.finish
      have hLitSum : _ ≤ 4000 := (Nat.add_le_add (Nat.add_le_add hL1 hL2) hL3).trans (by linarith)
      have hWSum : _ ≤ 120000 := (Nat.add_le_add (Nat.add_le_add hW1 hW2) hW3).trans (by linarith)
      exact (Nat.add_le_add (Nat.mul_le_mul_left 3 hLitSum) hWSum).trans (by decide : 3 * 4000 + 120000 ≤ 500000)
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile]
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (WireG ℓ)
    have hLWireBundle : ∀ {Γ t} (c : Comp _ _ Γ t),
        let cC := compilePureComp (lWireMacroBundleExt (Pt := Pt) ℓ C encT) c
        liftCompLen (wireOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl (wireOtccaTargetIface ℓ Pt))
          (dynOpLen fsOpLenTight) 75 (fun _ => 1100) cC ≤
          macroCompLen swOpLBound (fun _ => 100) (fun _ => 1130) c ∧
        compOpW (dynOpW (fsOpWTight ℓ)) cC ≤ compOpW swOpWBound c ∧
        compLitW cC ≤ compLitW c + compOpW (fun _ => 80) c := by
      intro Γ t c cC
      refine ⟨?_, ?_, ?_⟩
      · refine (liftCompLen_compilePureComp_le (lWireMacroBundleExt (Pt := Pt) ℓ C encT) _ _ _ _ _ _ c).trans ?_
        refine macroCompLen_mono (fun o => (swOpMacroExt_caps hℓ pe o).1) (fun s => ?_) (fun g => ?_) c
        · rcases s with e | (⟨⟩ | N | e)
          · exact nomatch e
          · simp only [lWireMacroBundleExt, lWireMacroBundle, liftStaticC, liftStaticE, noStbl,
              Option.isSome, Bool.false_eq_true, liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte, ↓reduceDIte]; omega
          · simp only [lWireMacroBundleExt, lWireMacroBundle, liftStaticC, liftStaticE, noStbl,
              Option.isSome, Bool.false_eq_true, liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte, ↓reduceDIte]; omega
          · exact nomatch e
        · cases g <;> (simp only [lWireMacroBundleExt, lWireMacroBundle, liftStaticC, liftStaticE,
            liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte]; omega)
      · rw [compOpW_compilePureComp_eq]
        have hsq : compSQWeight (fun s => compOpW (dynOpW (fsOpWTight ℓ)) ((lWireMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
            (fun g => compOpW (dynOpW (fsOpWTight ℓ)) ((lWireMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) c = 0 := by
          have h0 : compSQWeight (fun s => compOpW (dynOpW (fsOpWTight ℓ)) ((lWireMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
              (fun g => compOpW (dynOpW (fsOpWTight ℓ)) ((lWireMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) c ≤
              compSQWeight (fun _ => 0) (fun _ => 0) c :=
            compSQWeight_mono
              (fun s => by rcases s with e | (⟨⟩ | N | e); exact nomatch e; exact le_rfl; exact le_rfl; exact nomatch e)
              (fun g => by cases g <;> exact le_rfl) c
          rw [compSQWeight_zero] at h0; omega
        rw [hsq, Nat.add_zero]
        exact compOpW_mono (fun o => (swOpMacroExt_caps hℓ pe o).2.1) c
      · rw [compLitW_compilePureComp_eq]
        have hsq : compSQWeight (fun s => compLitW ((lWireMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
            (fun g => compLitW ((lWireMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) c = 0 := by
          have h0 : compSQWeight (fun s => compLitW ((lWireMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
              (fun g => compLitW ((lWireMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) c ≤
              compSQWeight (fun _ => 0) (fun _ => 0) c :=
            compSQWeight_mono
              (fun s => by rcases s with e | (⟨⟩ | N | e); exact nomatch e; exact le_rfl; exact le_rfl; exact nomatch e)
              (fun g => by cases g <;> exact le_rfl) c
          rw [compSQWeight_zero] at h0; omega
        rw [hsq, Nat.add_zero]
        exact Nat.add_le_add le_rfl (compOpW_mono (fun o => (swOpMacroExt_caps hℓ pe o).2.2.1) c)
    let lwP := CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg (Pt := Pt) C
      Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT defaultIdOf 1 0 (fsQ q)
    obtain ⟨hLL, hLW, hLLit⟩ := lWireRedProg_caps (ℓ := ℓ) (Pt := Pt) C encT (fsQ q) hbq192
    have hEqW : dynFsLWireRedExt (Pt := Pt) ℓ C encT (fsQ q) = fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) := by
      dsimp only [dynFsLWireRedExt]; simp only [hℓ, ↓reduceIte]
    dsimp only [dynFsLWireRed]; rw [hEqW]
    apply fs_hAdv1Dyn C encT hw0 hWin hℓ hW (WireG ℓ) (fsSampFn ℓ Pt w hw0) rfl _
      (fsEMF0_extR ℓ Pt C encT w hw64)
      (fsEMF0_extOpLen C encT hw64 (ℓ := ℓ) (Pt := Pt))
      (fsEMF0_extWOp_tight C encT hw64 hN15 hwN (ℓ := ℓ) (Pt := Pt))
      (fs_sumInl_opReq0 _) _ (wireOtccaQC_tightCaps C encT hw0 hWin hℓ hW hPt (Pt := Pt)) _
      hccSlotS (dynFsSlotCC_desLen_le hw0 (Pt := Pt) (n := n) (q := q))
      (dynFsSlotCC_serLen_le hw0 (Pt := Pt) (n := n) (q := q)) (fsOtherXMax ℓ n q)
      (fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q))
    · have hSmC : ∀ {Γ t} (c : Comp _ _ Γ t),
          CompOps fsSmallHmacOpExt (compilePureComp (lWireMacroBundleExt (Pt := Pt) ℓ C encT) c) :=
        fun c => Computational.Proofs.WordRAM.Session.FsExtCode.compOps_compilePureComp
          (lWireMacroBundleExt (Pt := Pt) ℓ C encT)
          (fun o => (swOpMacroExt_caps hℓ pe o).2.2.2)
          (fun s => by
            rcases s with e | (⟨⟩ | N | e)
            · exact nomatch e
            · trivial
            · trivial
            · exact nomatch e)
          (fun g => by cases g <;> trivial) c
      exact ⟨hSmC _, hSmC _, hSmC _⟩
    · dsimp only [fsLWireRedAtomicExt, compilePureRed,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
      exact (Nat.add_le_add (Nat.add_le_add (hLWireBundle lwP.init).1 (hLWireBundle lwP.handle).1)
        (hLWireBundle lwP.finish).1).trans (hLL.trans (by decide : 30000 ≤ 100000))
    · dsimp only [fsLWireRedAtomicExt, compilePureRed,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
      obtain ⟨_, hW1, hL1⟩ := hLWireBundle lwP.init
      obtain ⟨_, hW2, hL2⟩ := hLWireBundle lwP.handle
      obtain ⟨_, hW3, hL3⟩ := hLWireBundle lwP.finish
      have hLitSum : _ ≤ 4000 := (Nat.add_le_add (Nat.add_le_add hL1 hL2) hL3).trans (by linarith)
      have hWSum : _ ≤ 120000 := (Nat.add_le_add (Nat.add_le_add hW1 hW2) hW3).trans (by linarith)
      exact (Nat.add_le_add (Nat.mul_le_mul_left 3 hLitSum) hWSum).trans (by decide : 3 * 4000 + 120000 ≤ 500000)

/-- **All 9 / 9 `fs` reductions satisfy their `SessChainBudget.tight36` tiers** (`XS` for the
5 one-stage reductions, `S` for the 4 two-stage reductions). -/
theorem dynFsCompiledReds_tight36 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512) :
    let F := dynFsCompiledReds ℓ Pt C encT w hw0 n q
    let B := SessChainBudget.tight36
    Red1StaticCap B.tierXS_B B.tierXS_L F.pubRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), Red2StaticCap B.tierS_B B.tierS_L (F.prgRedZero m)) ∧
    (∀ la : Bool, Red2StaticCap B.tierS_B B.tierS_L (F.multiRed la)) ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), Red1StaticCap B.tierXS_B B.tierXS_L (F.slotSaltRed m)) ∧
    Red1StaticCap B.tierXS_B B.tierXS_L F.lSaltRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), Red1StaticCap B.tierXS_B B.tierXS_L (F.slotWireRed m)) ∧
    Red1StaticCap B.tierXS_B B.tierXS_L F.lWireRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), Red2StaticCap B.tierS_B B.tierS_L (F.prgRedAuth m)) ∧
    (∀ la : Bool, Red2StaticCap B.tierS_B B.tierS_L (F.multiRedAuth la)) :=
  let hLS := fs_lSalt_lWire_tight36 C encT w hw0 n qep q hWin hℓ hW hPt
  ⟨fs_pubRed_tight36 C encT w hw0 n qep q hWin hℓ hW hPt,
   fun m hm => (fs_prgRed_tight36 C encT w hw0 n qep q hWin hℓ hW hPt m hm).1,
   fun la => (fs_multiRed_tight36 C encT w hw0 n qep q hWin hℓ hW hPt la).1,
   fun m hm => (fs_slotSW_tight36 C encT w hw0 n qep q hWin hℓ hW hPt m hm).1,
   hLS.1,
   fun m hm => (fs_slotSW_tight36 C encT w hw0 n qep q hWin hℓ hW hPt m hm).2,
   hLS.2,
   fun m hm => (fs_prgRed_tight36 C encT w hw0 n qep q hWin hℓ hW hPt m hm).2,
   fun la => (fs_multiRed_tight36 C encT w hw0 n qep q hWin hℓ hW hPt la).2⟩

end TightClosers

end Computational.Proofs.WordRAM.Session.TightAdviceS2
