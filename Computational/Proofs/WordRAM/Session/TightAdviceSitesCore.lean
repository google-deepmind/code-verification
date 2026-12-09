/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase  -- proof-setup: allow-public-import PureMacroBundle / compilePureComp appear in exported compQueries transfer theorems
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import liftC / OpQTbl / SampQTbl appear in exported compQueries transfer theorems
public import Computational.Proofs.ReductionDsl.OpQueryRest  -- proof-setup: allow-public-import Comp.inlR appears in exported compQueries transfer theorems
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift  -- proof-setup: allow-public-import PureAuxBundle / compilePureAuxComp appear in exported compQueries transfer theorems
public import Computational.Proofs.WordRAM.Compile.CompMFTable  -- proof-setup: allow-public-import compMFTbl / compEMF appear in exported NoQHM theorems
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import compileRedB appears in exported site-count theorems
public import Computational.Proofs.WordRAM.Compile.CompileSim2  -- proof-setup: allow-public-import compileRed2B appears in exported site-count theorems
public import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse  -- proof-setup: allow-public-import atomicSignalMsgParseTbl appears in exported NoQHM theorems
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import atomicSpqrStateSplitTbl appears in exported NoQHM theorems
public import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM  -- proof-setup: allow-public-import GenNoQHM / InlineTblNoQHM / PhaseCodeNoQHM / NSerNoQHM appear in exported definitions and theorems
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import atomicSampCodeR appears in exported SampNoQHM theorems
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc  -- proof-setup: allow-public-import compQueries appears in exported site-count and transfer theorems
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import elimDynComp appears in exported compQueries transfer theorems
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynSessPhaseCodecCode / dynFig8SmCodecCode / dynFig8SmDFCodecCode / dynFsPubCC / dynFsSlotCC appear in exported CodecCodeNoQHM theorems
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import codeQueryNPost / sLayPtDesCodeCap appear in exported NoQHM / QueryCodeQHLe theorems
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import Fig8Compile.dropSamplePtC / inlOpsC appear in exported compQueries transfer theorems
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import sessPureExtCode / sessBaseSampCode / reSampQC / mkSessQueryCodeOfChal appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import clampQueryCode / fig8SmCodecCode / fig8SmDFCodecCode appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8TightCodecs  -- proof-setup: allow-public-import mkSessQueryCodeOfChal_cap / mkSessQueryCodeAll_cap / fsChalQC_tight / f8ChalQC_tight appear in exported theorems
public import Computational.Proofs.WordRAM.Session.FsCodeDefs  -- proof-setup: allow-public-import fsaeadPubQC / slotOtccaQC / saltPrfQC / wireOtccaQC / fsCoinQC / nativeRC2 / fsPubCC / fsSlotCC / fsRatchet2StageRC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.FsExtCode  -- proof-setup: allow-public-import ExtCode.sumInl / fsEMF0 / fsEMF / fsAdvSampCode / fsCoinSampCode appear in exported theorems
public import Computational.Proofs.WordRAM.Session.FsPhaseCodec  -- proof-setup: allow-public-import TSerI / nwTSerCode / oneStageGameCodecCode / singlePhaseCodecCode appear in exported theorems
public import Computational.Proofs.WordRAM.Session.LiftCompileSessPt  -- proof-setup: allow-public-import LiftCompileSessPt.dropSamplePtC / inlOpsC appear in exported compQueries transfer theorems
public import Computational.Proofs.WordRAM.Session.OuterDFChalAt  -- proof-setup: allow-public-import f8ChalQC_at / dfChalQC_at appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase  -- proof-setup: allow-public-import sessPhaseCodecCode appears in exported CodecCodeNoQHM theorems
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr  -- proof-setup: allow-public-import mkSessQueryCodeAll / spqrChainAddEpochDomSer appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps  -- proof-setup: allow-public-import sessSpqrExtCode appears in exported ExtNoQHM theorems
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import *_opCap QueryCodes appear in exported QueryCodeQHLe theorems
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import sessLiftExtCode / nativeRC / preReSampAtomicSampCode appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit  -- proof-setup: allow-public-import hop2ExtCode / unqueryPtEqC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkLeakUSim  -- proof-setup: allow-public-import flatPtCodecCode / spkPureRestQueryCode appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkSessCodec  -- proof-setup: allow-public-import sessGameCodecCode appears in exported CodecCodeNoQHM theorems
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import sessBasePtPrfQueryCodeTight / sessCoinBaseQueryCodeTight appear in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceMacro  -- proof-setup: allow-public-import compSQWeight appears in exported compQueries transfer theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy  -- proof-setup: allow-public-import relocTightPolicy / red1QSites / red1HSites / red2QSites / red2HSites appear in exported site-cap helpers
import Computational.Proofs.WordRAM.Compile.CompConsumeFirst
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompLoops
import Computational.Proofs.WordRAM.Compile.CompMapM
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.InlinePartneredInner
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.FinVal
import Computational.Proofs.WordRAM.Compile.Templates.ListMap
import Computational.Proofs.WordRAM.Compile.Templates.ListSearch
import Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse
import Computational.Proofs.WordRAM.Compile.Templates.SignalMsgOut
import Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse
import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin
import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse
import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut
import Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey
import Computational.Proofs.WordRAM.Session.SessCapTagEntry
import Computational.Proofs.WordRAM.Session.TightAdviceCore

/-!
# Shared Query/Halt Site-Count Combinators for `D_sess = 2 ^ 33` (`TightAdviceSitesCore`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to
`Computational/Specifications/` or `Computational/Theorems/`).

Supplies reusable syntactic `.query` and `.halt` site-count upper bounds (`red1QSites`,
`red1HSites`, `red2QSites`, `red2HSites`) across the entire Session compiler stack:

1. **§1 Core Site-Count Bridges & Generic `compileRedB` / `compileRed2B` Closers**:
   * Exact bridge `(advQuerySitesAux pc xs).length = countQuery xs` and
     `(advHaltSitesAux pc xs).length = countHalt xs`.
   * Generic `ExtNoQHM`, `SampNoQHM`, `QueryCodeQH1`, and `QueryCodeQHLe L_min` predicates giving:
     - **AST-exact** site counts (`red1QSites ≤ compQueries_sum3`, `red1HSites ≤ red1QSites + 3`,
       and 2-stage counterparts);
     - **Zero-AST-walk length-ratio** site bounds (`L_min * red1QSites ≤ red1Len`,
       `red1HSites ≤ red1QSites + 3`, and 2-stage counterparts), closing `Red1RelocCap` /
       `Red2RelocCap` under `relocTightPolicy` directly from any existing `Red1StaticCap` /
       `Red2StaticCap`.
2. **§2 Polymorphic `ExtNoQHM` for All Session `ExtCode`s**:
   `compMFTbl ℓ Pt w`, `atomicSpqrStateSplitTbl ℓ Pt w`, `atomicSignalMsgParseTbl ℓ Pt w`,
   `compEMF`, `fsEMF0`, `fsEMF`, `fig8PureExtCode`, `Fig8ExtCode.sessPureExtCode`,
   `SpkExtCode.sessPureExtCode`, `sessSpqrExtCode`, and `hop2ExtCode`.
3. **§3 `SampNoQHM` & `QueryCodeQHLe` for All Session `SampCode`s and `QueryCode`s**:
   Covers every FS, SPK, Fig8, OuterDF, and Simulator query/sampler code (`fsaeadPubQC`,
   `slotOtccaQC`, `saltPrfQC`, `wireOtccaQC`, `fsCoinQC`, `spkPureRestQueryCode`,
   `sessCoinBaseQueryCodeTight`, `sessBasePtPrfQueryCodeTight`, `mkSessQueryCodeOfChal*`,
   `mkSessQueryCodeAll*`, and all `*_opCap` query codes).
4. **§4 `CodecCodeNoQHM` & `PhaseCodeNoQHM` for All Session Phase Codecs**:
   Covers `nativeRC`, `nativeRC2`, `flatPtCodecCode`, `sessGameCodecCode`, `sessPhaseCodecCode`,
   `dynSessPhaseCodecCode`, `fig8SmCodecCode`, `fig8SmDFCodecCode`, `dynFig8SmCodecCode`,
   `dynFig8SmDFCodecCode`, `dynFsPubCC`, `dynFsSlotCC`, `fsPubCC`, `fsSlotCC`, and
   `fsRatchet2StageRC`.
5. **§5 `compQueries` Transfer Lemmas Across All Session DSL Passes**:
   Exact transfers across `renameM`, `reSampC`, `dropSamplePtC`, `Comp.inlR`, `inlOpsC`,
   `unqueryPtEqC`, `liftC`, `compilePureComp`, `compilePureAuxComp`, and `elimDynComp`.
-/

public section

namespace Computational.Proofs.WordRAM.Session.TightAdviceSitesCore

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG FsPubG PrngG PtPrfG SaltPrfG SlotG WireG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMCond RAMInstr RAMProgram
  TwoStageRAMTransducer natToBits)
open _root_.ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPureOp AtomicSpqrKemOp AtomicSymOp
  Comp CostedReduction Expr GameCodec Iface OTCCATag Ops Sig SigCodec TwoStageCostedReduction Ty
  Var atomicFig8Ops atomicFsOps atomicPureOps atomicSessionOps atomicSig ckaTargetIface
  extractPtPrfBaseIface fig8SmIface fig8SmIfaceDF fsaeadHeaderIface fsaeadPubTargetIface
  prngTargetIface saltPrfTargetIface slotOtccaTargetIface wireOtccaTargetIface)
open SessionPrim (SessOp curveOpList grpOpList sessPrimSpec spqrOpList symOpList)

open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compilePureComp)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl
  TEmbed WireBij guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compileComp)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (codeConsumeFirstM)
open Computational.Proofs.WordRAM.Compile.CompFoldM (codeFoldM)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim)
open Computational.Proofs.WordRAM.Compile.CompIter (codeIter)
open Computational.Proofs.WordRAM.Compile.CompLoops (codeLoopM)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compBlobEqTbl compEMF compLitAllTbl
  compMFTbl compMFTbl0 compMFTblX compPreKeyTbl)
open Computational.Proofs.WordRAM.Compile.CompMapM (codeMapM)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase
  compilePhase_length phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen codeBin codeCaseOpt codeCaseSum
  codeIte codeLet codeTern codeUn compileExpr exprLen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.InlineBeConvOps (atomicBeConvTbl codeBeConv u32BeBytesOp)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (blobEqOp blobEqTbl inlineE)
open Computational.Proofs.WordRAM.Compile.InlineBv512Lit (atomicBv512LitTbl)
open Computational.Proofs.WordRAM.Compile.InlineBvXor (atomicBvXorTbl bvXorFin)
open Computational.Proofs.WordRAM.Compile.InlineBytesAppend (atomicBytesAppendTbl)
open Computational.Proofs.WordRAM.Compile.InlineBytesLt (atomicBytesLtTbl)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (atomicBytesTbl)
open Computational.Proofs.WordRAM.Compile.InlineCheckShortCt (atomicCheckShortCtTbl)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (atomicConvTbl codeConv convOp)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (atomicDeconvTbl)
open Computational.Proofs.WordRAM.Compile.InlineFinVal (atomicFinValTbl finValOp)
open Computational.Proofs.WordRAM.Compile.InlineFixedLitOps (atomicFixedLitTbl)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (codeGhostStateJoin emitRecvChainsCode
  emitScCode ghostStateJoinFin ghostStateJoinOp rcBody rcLoop scSomeCode)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (atomicGhostStateFullTbl
  cEpsBodyCode cEpsLoop codeGhostStateSplit ghostStateSplitFin ghostStateSplitOp mksBodyCode
  mksLoop rcBodyCode readCEpsStageCode readCkOptCode readEpStageCode readMksCode readPqStStageCode
  readRcsStageCode readRcsTake5Code readScStageCode scSomeBuildCode skipRcBodyCode skipRcLoop
  skipRcTailCode)
open Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps (atomicKeyDeserTbl)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (atomicKeySerTbl)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl litFin litOp storeWords)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineParsePreKey (atomicParsePreKeyTbl parsePreKeyFin
  parsePreKeyOut parsePreKeySome)
open Computational.Proofs.WordRAM.Compile.InlinePartneredInner (atomicPartneredInnerTbl partPrekey
  partSel partneredInnerFin)
open Computational.Proofs.WordRAM.Compile.InlinePlainOps (atomicPlainTbl btpFin)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (atomicScalarWordTbl swOp)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  isValidSignalWireFin isValidSignalWireStore signalMsgParseFin)
open Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps (atomicSplitWhisperTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble (atomicSpqrAssembleTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble (atomicSpqrPreambleTbl
  spqrInnerIte spqrParseNonEmpty spqrPreambleFin spqrValidTail)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin (atomicSpqrStateJoinTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  spqrStateSplitFin)
open Computational.Proofs.WordRAM.Compile.InlineVarintOps (atomicVarintTbl)
open Computational.Proofs.WordRAM.Compile.InlineWireInner (atomicWireInnerTbl wireInnerFin)
open Computational.Proofs.WordRAM.Compile.InlineWordConvExtra (atomicWordConvExtraTbl)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (atomicWordTbl copyOp headOp)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (atomicL1bTbl atomicScalarTbl wordBlobOp)
open Computational.Proofs.WordRAM.Compile.Templates.UnaryWord (copyCode headCode wordBlobCode)
open Computational.Proofs.WordRAM.Compile.InlineWrapPreKey (atomicWrapPreKeyTbl)
open Computational.Proofs.WordRAM.Compile.InlineWrapWhisper (atomicWrapWhisperTbl)
open Computational.Proofs.WordRAM.Compile.Interface (Slots numRegs regHp)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode navSteps rI)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Compile.Phase (regX)
open Computational.Proofs.WordRAM.Compile.Prims (storeSlot)
open Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM (GenNoQHM InlineOpNoQHM InlineTblNoQHM
  NSerNoQHM PhaseCodeNoQHM noQHM_ndes noQHM_nserBase noQHM_nserBool noQHM_nserNat noQHM_nserOpt
  noQHM_nserPrefixed noQHM_nserProd noQHM_nserSum noQHM_nserUnit noQHM_ntag noQHM_nwCode
  noQHM_nwSerCode)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (NoQHM countHalt countHalt_append
  countMacro countMacro_append countQuery countQuery_append isQHM noQHM_append noQHM_cons
  noQHM_nil noQHM_of_all)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.QueryG (qSeg1 regD regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (codeQueryN codeQueryN_length qSeg3N)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (BlobEqSpec codeBlobEq)
open Computational.Proofs.WordRAM.Compile.Templates.FinVal (codeFinVal)
open Computational.Proofs.WordRAM.Compile.Templates.ListMap (codeFoldrB codeMapB)
open Computational.Proofs.WordRAM.Compile.Templates.ListSearch (codeAnyB codeFindB)
open Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse (pkBody pkBodyCore pkInBounds
  pkLoop pkParse)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgOut (smOut smOutSome)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse (dispBlock smBody smLoop
  smParseBlock termArm)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin (addBytesLen addI32Len
  addOptDirLen addOptParamsLen addPrevLen addU32Len addU64Len chRawLen dirRawLen emitBytesField
  emitI32Field emitLinksBody emitLinksLoop emitLinksWhile emitOptDir emitOptParams emitPrevBody
  emitPrevEntries emitPrevField emitSubHdr emitU32Field emitU64Field linkRawLen linksLenBody
  linksLenLoop linksLenStepPost linksLenWhile loadU64 m64Code paramsRawLen segCh segV1 segVn
  sext32Code spqrJoinFin varLenCode vnRawLen whenNeZero)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (enterRowSub enterRowSubIte
  keyDisp keyDispIte loopCode postTopIte proPatchAll proPatchRest proSetup spqrBody spqrByteIte
  spqrLoop spqrParseBlock spqrPostCheck spqrPrologue spqrTermArm termKeyIte termMergeIte termValIte
  valDisp valDispIte valLt400 valLt400Ite)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut (buildOptChCode
  buildOptDirCode buildOptV1Code buildOptVnCode calcAuthAndUcLenCode calcChkLenCode
  calcEncDecLenCode emitCRepBody emitCRepLoop emitCRepSlices emitCSliceUncond emitEncDecPhaseBody
  emitEncDecPhaseLoop emitPhaseRepBody emitPhaseRepLoop emitPhaseScBody emitPhaseScLoop
  emitUc5BytesBody emitUc5BytesLoop emitV1EncDecCode emitV1UcCode linkSideBody linkSideLoop
  linksOuterBody linksOuterLoop prevEntryBody prevEntryLoop spqrOutNone spqrOutSome spqrSplitOut
  v1NonZeroArm)
open Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey (nonEmptyPreKey segEk segIk
  segKemCt wrapPreKeyFin)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (UnifBaseRand randBaseBlk unifSampCodeR
  unifSamplersR wordsBlk)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.Code (loopC wrConst)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nwSerCode nwSerCode_length wrConstSeq)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPtDesCode sLayPtDesCode_length sLayPtDesLen)
open Computational.Proofs.WordRAM.Native.SessQuerySer (ckaChalPrefix ckaChalSer curveOpDomSer
  extractPtPrfChalSer fig8SmChalPrefix fig8SmChalSer fig8SmDFChalPrefix fig8SmDFChalSer
  fsaeadChalPrefix fsaeadHeaderChalSer fsaeadPubChalSer grpOpDomSer otccaChalPrefix prefixedFlatSer
  prngChalPrefix prngChalSer ptDecDomSer ptEncDomSer regQ_ge13 saltPrfChalSer samplePtDomSer
  sessDomSer sessDomTy sessOpFlat sessOpTagBits sessOpTagBits_eq slotOtccaChalSer spqrFlatOpDomSer
  symOpDomSer tyFlat)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift elimDynComp elimDynExpr liftStaticC
  liftStaticE)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8SmCodecCode
  dynFig8SmDFCodecCode dynFsPubCC dynFsSlotCC dynOneStageGameCodecCode dynSessPhaseCodecCode)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (NDesCap codeQueryNPost
  fsChalQC_at ndesListCap ndesNatCap ndesOptCap ndesProdCap ndesSumCap sLayPtCap sLayPtDesCodeCap
  sLayPtDesCodeCap_length sLayPtDesLenCap)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8PureExtCode mkNativeChalQueryCode
  mkSessPrimTagCode mkSessQueryCodeOfChal reSampQC sessBaseSampCode)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (TSer4 aSortDesLen clampQueryCode
  fig8SmCodecCode fig8SmDFCodecCode fig8SmDFDesCode fig8SmDFQDesCode fig8SmDesCode fig8SmQDesCode
  fig8SmRSerCode fig8SmRTSer fig8SmSer fig8StSer fig8StTailSer flatSerLen navLen navStepsLen
  nwTSer4Code optRecvSer prefixedFlatSer_len_eq sLayPtCapLen sLayPtDesLenCap_eq sLayPtDesLen_eq
  sLayPtPlainLen tser4Opt tser4Prod tser4TblPrefixRest tser4UntaggedSum)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (f8ChalQC_tight fsChalQC_tight
  mkSessQueryCodeAll_cap mkSessQueryCodeOfChal_cap)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN copyBitsFromBlob fin2PCN fsCoinQC
  fsCovPrimCode fsPubCC fsRatchet2StageRC fsRatchetPreBitTSer fsSlotCC fsaeadPubQC nativeRC2
  prePCN resPCN saltPrfQC slotOtccaQC wireByte66Step wireBytesVec66SerCode wireOtccaChalSerCode
  wireOtccaChalSerCode_length wireOtccaChalSerLen wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (ExtCode.sumInl fsAdvSampCode fsCoinSampCode
  fsEMF fsEMF0)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI assoc6Code assocSumCode flatNSer
  fsCrOptTSer fsPubRTSer fsRatchetRTSer fsRecvStTSer noWriteReg nwTSerCode ofNSerI
  oneStageGameCodecCode phaseDesAssoc6Code phaseDesAssoc6Code_length phaseDesCode
  phaseDesCode_length singlePhaseCodecCode slotRTSer tserList tserListStep tserOpt tserPrefixed
  tserProd tserUntaggedSum)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalQC_at f8ChalQC_at
  mkNativeChalQueryCodeCap_at)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (boolPhaseDesCode boolPhaseSerCode
  heapSumIdx leftTagPhaseDesCode ndesLeftTagCode rdLeftTag sessPhaseCodecCode smQTPhaseDesCode
  smRTSerCode unitPhaseDesCode unitPhaseSerCode)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (KSerI kFlatSer kserBase kserListGen
  kserListInner kserListOuter kserOpt kserPrefixed kserProd listBodyK listCodeK mkSessPrimTagCodePt
  mkSessQueryCodeAll navCodeK navStepK spqrChainAddEpochDomSer spqrChainKSer spqrDirKSer
  spqrEpochLinkKSer wrConstK wrConstSeqK)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SessCapTagEntry (mkCapTagEntry_lQ sessDomSer_len_eq'
  spqrChainAddEpochDomSer_len_eq spqrChainAddEpoch_cod_plainLen)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaSessQueryCode_opCap dfChalQC_tight
  dfSessQueryCodeAll_opCap dfSessQueryCode_opCap f8ChalQC_tight35 f8SessQueryCodeAll_opCap
  f8SessQueryCode_opCap fsSessQueryCode_opCap mkSessQueryCodeAll_opCap mkSessQueryCodeOfChal_opCap
  prngSessQueryCode_opCap)
open Computational.Proofs.WordRAM.Session.SpkExtCode (finishPCN handlePCN initPCN nativeRC
  preReSampAtomicSampCode sLayPtPhaseDesCode sessLiftExtCode)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (hop2ExtCode unqueryPtEqC)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode spkPureRestQueryCode)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (serSumStepCode sessGameCodecCode
  smQDesCode smRArm0Code smRArm1Code smRArm2Code smRBodyCode smRSerCode)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (sessBasePtPrfQueryCodeTight
  sessCoinBaseQueryCodeTight)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (mkCapTagEntry)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap Red2StaticCap red1Bits
  red1Len red2Bits red2Len)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1RelocCap Red2RelocCap)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (compSQWeight)
open Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy (red1HSites red1QSites
  red1RelocCap_relocTight_of_sites red2HSites red2QSites red2RelocCap_relocTight_of_sites
  relocTightPolicy)

/-! ## §1. Site-Count Bridges, `ExtNoQHM`, `QueryCodeQHLe`, & Generic Compiler Site Bounds -/

section CoreBridges

theorem advQuerySitesAux_length_eq_countQuery {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : RAMProgram r₀), (advQuerySitesAux pc xs).length = countQuery xs
  | _, [] => rfl
  | pc, x :: rest => by
      have ih := advQuerySitesAux_length_eq_countQuery (pc + 1) rest
      cases x <;> simp only [advQuerySitesAux, countQuery, List.length_cons, ih]

theorem advHaltSitesAux_length_eq_countHalt {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : RAMProgram r₀), (advHaltSitesAux pc xs).length = countHalt xs
  | _, [] => rfl
  | pc, x :: rest => by
      have ih := advHaltSitesAux_length_eq_countHalt (pc + 1) rest
      cases x <;> simp only [advHaltSitesAux, countHalt, List.length_cons, ih]

theorem red1QSites_eq_countQuery (R : OracleRAMTransducer) :
    red1QSites R = countQuery R.initP + countQuery R.handleP + countQuery R.finishP := by
  dsimp only [red1QSites]
  rw [advQuerySitesAux_length_eq_countQuery, advQuerySitesAux_length_eq_countQuery,
    advQuerySitesAux_length_eq_countQuery]

theorem red1HSites_eq_countHalt (R : OracleRAMTransducer) :
    red1HSites R = countHalt R.initP + countHalt R.handleP + countHalt R.finishP := by
  dsimp only [red1HSites]
  rw [advHaltSitesAux_length_eq_countHalt, advHaltSitesAux_length_eq_countHalt,
    advHaltSitesAux_length_eq_countHalt]

theorem red2QSites_eq_countQuery (R : TwoStageRAMTransducer) :
    red2QSites R =
      countQuery R.initP + countQuery R.handlePreP + countQuery R.resumeP +
        countQuery R.handlePostP + countQuery R.chDoneP + countQuery R.finishP := by
  dsimp only [red2QSites]
  simp only [advQuerySitesAux_length_eq_countQuery]

theorem red2HSites_eq_countHalt (R : TwoStageRAMTransducer) :
    red2HSites R =
      countHalt R.initP + countHalt R.handlePreP + countHalt R.resumeP +
        countHalt R.handlePostP + countHalt R.chDoneP + countHalt R.finishP := by
  dsimp only [red2HSites]
  simp only [advHaltSitesAux_length_eq_countHalt]

/-- `NoQHM` preservation for an arbitrary `ExtCode`. -/
structure ExtNoQHM {S : Sig} {O : Ops S} (E : ExtCode O) : Prop where
  findB : ∀ K gl ll gq lq, GenNoQHM gl → GenNoQHM gq → GenNoQHM (E.findB K gl ll gq lq)
  anyB : ∀ K gl ll gq lq, GenNoQHM gl → GenNoQHM gq → GenNoQHM (E.anyB K gl ll gq lq)
  mapB : ∀ K gl ll gf lf, GenNoQHM gl → GenNoQHM gf → GenNoQHM (E.mapB K gl ll gf lf)
  foldrB : ∀ K gl ll gz lz gf lf,
    GenNoQHM gl → GenNoQHM gz → GenNoQHM gf → GenNoQHM (E.foldrB K gl ll gz lz gf lf)
  op : ∀ o ga la, GenNoQHM ga → GenNoQHM (E.op o ga la)

/-- `NoQHM` for every sampler of a `SampCode`. -/
@[expose] def SampNoQHM {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (sc : SampCode I) : Prop :=
  ∀ s, GenNoQHM (sc.gS s)

/-- Every query primitive emits at most `1` `.query`, at most `1` `.halt`, and `0` `.macro`. -/
@[expose] def QueryCodeQH1 {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qc : QueryCode I) : Prop :=
  ∀ g offs dst o,
    countQuery (qc.gQ g offs dst o) ≤ 1 ∧
    countHalt (qc.gQ g offs dst o) ≤ countQuery (qc.gQ g offs dst o) ∧
    countMacro (qc.gQ g offs dst o) = 0

/-- Stronger site-density property on a `QueryCode`: every query primitive emits `≤ 1` `.query`,
`countHalt ≤ countQuery`, `0` `.macro`, and every `.query`-emitting tag has `p.length + 6 ≥ L_min`. -/
@[expose] def QueryCodeQHLe {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (L_min : ℕ) (qc : QueryCode I) : Prop :=
  ∀ g offs dst o,
    let p := qc.gQ g offs dst o
    countQuery p ≤ 1 ∧
    countHalt p ≤ countQuery p ∧
    countMacro p = 0 ∧
    L_min * countQuery p ≤ p.length + 6

theorem QueryCodeQHLe.toQH1 {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {L_min : ℕ} {qc : QueryCode I} (h : QueryCodeQHLe L_min qc) : QueryCodeQH1 qc :=
  fun g offs dst o => let ⟨h1, h2, h3, _⟩ := h g offs dst o; ⟨h1, h2, h3⟩

theorem QueryCodeQHLe.mono {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {L₁ L₂ : ℕ} {qc : QueryCode I} (hLe : L₁ ≤ L₂) (h : QueryCodeQHLe L₂ qc) :
    QueryCodeQHLe L₁ qc := fun g offs dst o => by
  obtain ⟨h1, h2, h3, h4⟩ := h g offs dst o
  exact ⟨h1, h2, h3, (Nat.mul_le_mul_right _ hLe).trans h4⟩

private theorem noQHM_iteCode (cnd : RAMCond numRegs) {e t : List (RAMInstr numRegs)} (o : Nat)
    (he : NoQHM e) (ht : NoQHM t) : NoQHM (iteCode cnd e t o) :=
  noQHM_cons rfl (noQHM_append he (noQHM_cons rfl ht))

private theorem noQHM_iteC (cnd : RAMCond numRegs) (o : Nat)
    {E T : Nat → List (RAMInstr numRegs)}
    (hE : ∀ o', NoQHM (E o')) (hT : ∀ o', NoQHM (T o')) :
    NoQHM (iteC cnd o E T) :=
  noQHM_cons rfl (noQHM_append (hE _) (noQHM_cons rfl (hT _)))

private theorem noQHM_loopC (cnd : RAMCond numRegs) (o : Nat)
    {B : Nat → List (RAMInstr numRegs)} (hB : ∀ o', NoQHM (B o')) :
    NoQHM (loopC cnd o B) :=
  noQHM_cons rfl (noQHM_append (hB _) (noQHM_of_all rfl))

private theorem noQHM_codeUn {ga : Gen} {la : Nat}
    {fin : Slots → Nat → Nat → List (RAMInstr numRegs)}
    (ha : GenNoQHM ga) (hf : ∀ offs dst o, NoQHM (fin offs dst o)) :
    GenNoQHM (codeUn ga la fin) := fun offs dst o =>
  noQHM_append (ha offs (dst + 1) o) (hf offs dst (o + la))

private theorem noQHM_codeIte {gc ga gb : Gen} {lc la lb : Nat}
    (hc : GenNoQHM gc) (ha : GenNoQHM ga) (hb : GenNoQHM gb) :
    GenNoQHM (codeIte gc ga gb lc la lb) := fun offs dst o => by
  unfold codeIte
  refine noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_append ?_ ?_) ?_) ?_) ?_) ?_
  · exact hc _ _ _
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact hb _ _ _
  · exact noQHM_of_all rfl
  · exact ha _ _ _

private theorem noQHM_codeLet {gx gb : Gen} {lx lb : Nat}
    (hx : GenNoQHM gx) (hb : GenNoQHM gb) :
    GenNoQHM (codeLet gx gb lx lb) := fun offs dst o => by
  unfold codeLet
  exact noQHM_append (noQHM_append (hx _ _ _) (hb _ _ _)) (noQHM_of_all rfl)

private theorem noQHM_codeCaseOpt {ge gn gs : Gen} {le ln ls : Nat}
    (he : GenNoQHM ge) (hn : GenNoQHM gn) (hs : GenNoQHM gs) :
    GenNoQHM (codeCaseOpt ge gn gs le ln ls) := fun offs dst o => by
  unfold codeCaseOpt
  refine noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_append
    (noQHM_append (noQHM_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact he _ _ _
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact hn _ _ _
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact hs _ _ _
  · exact noQHM_of_all rfl

private theorem noQHM_codeCaseSum {ge gl gr : Gen} {le ll lr : Nat}
    (he : GenNoQHM ge) (hl : GenNoQHM gl) (hr : GenNoQHM gr) :
    GenNoQHM (codeCaseSum ge gl gr le ll lr) := fun offs dst o => by
  unfold codeCaseSum
  refine noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_append
    (noQHM_append (noQHM_append (noQHM_append (noQHM_append ?_ ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_
  · exact he _ _ _
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact hl _ _ _
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact hr _ _ _
  · exact noQHM_of_all rfl

private theorem noQHM_codeFindB (K : Nat) {gl gq : Gen} {ll lq : Nat}
    (hl : GenNoQHM gl) (hq : GenNoQHM gq) :
    GenNoQHM (codeFindB K gl ll gq lq) := fun offs dst o => by
  unfold codeFindB
  refine noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_append ?_ ?_) ?_) ?_) ?_) ?_
  · exact hl _ _ _
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact hq _ _ _
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl

private theorem noQHM_codeAnyB (K : Nat) {gl gq : Gen} {ll lq : Nat}
    (hl : GenNoQHM gl) (hq : GenNoQHM gq) :
    GenNoQHM (codeAnyB K gl ll gq lq) := fun offs dst o =>
  noQHM_append (noQHM_codeFindB K hl hq offs dst o) (noQHM_of_all rfl)

private theorem noQHM_codeMapB (K : Nat) {gl gf : Gen} {ll lf : Nat}
    (hl : GenNoQHM gl) (hf : GenNoQHM gf) :
    GenNoQHM (codeMapB K gl ll gf lf) := fun offs dst o => by
  unfold codeMapB
  refine noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_append
    (noQHM_append (noQHM_append (noQHM_append (noQHM_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact hl _ _ _
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact hf _ _ _
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl

private theorem noQHM_codeFoldrB (K : Nat) {gl gz gf : Gen} {ll lz lf : Nat}
    (hl : GenNoQHM gl) (hz : GenNoQHM gz) (hf : GenNoQHM gf) :
    GenNoQHM (codeFoldrB K gl ll gz lz gf lf) := fun offs dst o => by
  unfold codeFoldrB
  refine noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_append
    (noQHM_append (noQHM_append (noQHM_append (noQHM_append ?_ ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_
  · exact hz _ _ _
  · exact hl _ _ _
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact hf _ _ _
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl

theorem extNoQHM_loopBase {S : Sig} (O : Ops S) : ExtNoQHM (loopBase O) where
  findB K _ _ _ _ hl hq := noQHM_codeFindB K hl hq
  anyB K _ _ _ _ hl hq := noQHM_codeAnyB K hl hq
  mapB K _ _ _ _ hl hf := noQHM_codeMapB K hl hf
  foldrB K _ _ _ _ _ _ hl hz hf := noQHM_codeFoldrB K hl hz hf
  op _ _ _ ha := ha

theorem extNoQHM_inlineE {S : Sig} {O : Ops S} {t : InlineTbl O} (ht : InlineTblNoQHM t) :
    ExtNoQHM (inlineE t) where
  findB K _ _ _ _ hl hq := noQHM_codeFindB K hl hq
  anyB K _ _ _ _ hl hq := noQHM_codeAnyB K hl hq
  mapB K _ _ _ _ hl hf := noQHM_codeMapB K hl hf
  foldrB K _ _ _ _ _ _ hl hz hf := noQHM_codeFoldrB K hl hz hf
  op o ga la ha := by
    change GenNoQHM ((withInlineE (loopBase O) t).op o ga la)
    unfold withInlineE
    dsimp only
    cases hto : t o with
    | some io => exact ht o io hto ga la ha
    | none => exact ha

theorem extNoQHM_sumInl {S : Sig} {O₁ : Ops S} (O₂ : Ops S) {E₁ : ExtCode O₁}
    (h₁ : ExtNoQHM E₁) : ExtNoQHM (ExtCode.sumInl O₂ E₁) where
  findB := h₁.findB
  anyB := h₁.anyB
  mapB := h₁.mapB
  foldrB := h₁.foldrB
  op o ga la ha := by
    cases o with
    | inl o₁ => exact h₁.op o₁ ga la ha
    | inr _ => exact fun _ _ _ => noQHM_nil

theorem compileExpr_noQHM {S : Sig} {O : Ops S} (w : Nat) {E : ExtCode O} (hE : ExtNoQHM E) :
    ∀ {Γ : List (Ty S)} {u : Ty S} (e : Expr O Γ u), GenNoQHM (compileExpr w E e) := by
  intro Γ u e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      intro offs dst o; exact noQHM_of_all rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih
  | len _ ih | tconst _ ih =>
      intro offs dst o; dsimp only [compileExpr, codeUn]
      exact noQHM_append (ih _ _ _) (noQHM_of_all rfl)
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      intro offs dst o; dsimp only [compileExpr, codeBin]
      exact noQHM_append (noQHM_append (iha _ _ _) (ihb _ _ _)) (noQHM_of_all rfl)
  | tset _ _ _ iha ihb ihc =>
      intro offs dst o; dsimp only [compileExpr, codeTern]
      exact noQHM_append (noQHM_append (noQHM_append (iha _ _ _) (ihb _ _ _)) (ihc _ _ _))
        (noQHM_of_all rfl)
  | ite _ _ _ ihc iha ihb => exact noQHM_codeIte ihc iha ihb
  | letE _ _ ihx ihb => exact noQHM_codeLet ihx ihb
  | caseOpt _ _ _ ihe ihn ihs => exact noQHM_codeCaseOpt ihe ihn ihs
  | caseSum _ _ _ ihe ihl ihr => exact noQHM_codeCaseSum ihe ihl ihr
  | findB K _ _ ihl ihq => exact hE.findB K _ _ _ _ ihl ihq
  | anyB K _ _ ihl ihq => exact hE.anyB K _ _ _ _ ihl ihq
  | mapB K _ _ ihl ihf => exact hE.mapB K _ _ _ _ ihl ihf
  | foldrB K _ _ _ ihl ihz ihf => exact hE.foldrB K _ _ _ _ _ _ ihl ihz ihf
  | op o _ iha => exact hE.op o _ _ iha

private def GenCountsBnd (g : Gen) (qCap L_min : ℕ) : Prop :=
  ∀ offs dst o,
    let p := g offs dst o
    countQuery p ≤ qCap ∧
    countHalt p ≤ countQuery p ∧
    countMacro p = 0 ∧
    L_min * countQuery p ≤ p.length

private theorem genBnd_of_noQHM {g : Gen} (h : GenNoQHM g) (L_min : ℕ) :
    GenCountsBnd g 0 L_min := fun offs dst o => by
  obtain ⟨h1, h2, h3⟩ := h offs dst o
  exact ⟨by omega, by omega, h3, by rw [h1, Nat.mul_zero]; exact Nat.zero_le _⟩

private theorem genBnd_append {r : ℕ} {p₁ p₂ : RAMProgram r} {q₁ q₂ L_min : ℕ}
    (hp₁ : countQuery p₁ ≤ q₁ ∧ countHalt p₁ ≤ countQuery p₁ ∧ countMacro p₁ = 0 ∧
      L_min * countQuery p₁ ≤ p₁.length)
    (hp₂ : countQuery p₂ ≤ q₂ ∧ countHalt p₂ ≤ countQuery p₂ ∧ countMacro p₂ = 0 ∧
      L_min * countQuery p₂ ≤ p₂.length) :
    countQuery (p₁ ++ p₂) ≤ q₁ + q₂ ∧
    countHalt (p₁ ++ p₂) ≤ countQuery (p₁ ++ p₂) ∧
    countMacro (p₁ ++ p₂) = 0 ∧
    L_min * countQuery (p₁ ++ p₂) ≤ (p₁ ++ p₂).length := by
  rw [countQuery_append, countHalt_append, countMacro_append, List.length_append, Nat.mul_add]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem genBnd_append_noQHM_right {r : ℕ} {p₁ p₂ : RAMProgram r} {q L_min : ℕ}
    (hp₁ : countQuery p₁ ≤ q ∧ countHalt p₁ ≤ countQuery p₁ ∧ countMacro p₁ = 0 ∧
      L_min * countQuery p₁ ≤ p₁.length)
    (hp₂ : NoQHM p₂) :
    countQuery (p₁ ++ p₂) ≤ q ∧
    countHalt (p₁ ++ p₂) ≤ countQuery (p₁ ++ p₂) ∧
    countMacro (p₁ ++ p₂) = 0 ∧
    L_min * countQuery (p₁ ++ p₂) ≤ (p₁ ++ p₂).length := by
  rw [countQuery_append, countHalt_append, countMacro_append, List.length_append,
    hp₂.1, hp₂.2.1, hp₂.2.2, Nat.add_zero, Nat.add_zero, Nat.add_zero]
  exact ⟨hp₁.1, hp₁.2.1, hp₁.2.2.1, hp₁.2.2.2.trans (Nat.le_add_right _ _)⟩

private theorem genBnd_append_noQHM_left {r : ℕ} {p₁ p₂ : RAMProgram r} {q L_min : ℕ}
    (hp₁ : NoQHM p₁)
    (hp₂ : countQuery p₂ ≤ q ∧ countHalt p₂ ≤ countQuery p₂ ∧ countMacro p₂ = 0 ∧
      L_min * countQuery p₂ ≤ p₂.length) :
    countQuery (p₁ ++ p₂) ≤ q ∧
    countHalt (p₁ ++ p₂) ≤ countQuery (p₁ ++ p₂) ∧
    countMacro (p₁ ++ p₂) = 0 ∧
    L_min * countQuery (p₁ ++ p₂) ≤ (p₁ ++ p₂).length := by
  rw [countQuery_append, countHalt_append, countMacro_append, List.length_append,
    hp₁.1, hp₁.2.1, hp₁.2.2, Nat.zero_add, Nat.zero_add, Nat.zero_add]
  exact ⟨hp₂.1, hp₂.2.1, hp₂.2.2.1, hp₂.2.2.2.trans (Nat.le_add_left _ _)⟩

/-- Master `compileComp` site-count + length-ratio theorem for any `ExtNoQHM E`, `SampNoQHM sc`,
and `QueryCodeQHLe L_min qc` (set `L_min = 0` for pure `QueryCodeQH1`). -/
theorem compileComp_counts_asm_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : Nat) {E : ExtCode O} (hE : ExtNoQHM E)
    {sc : SampCode I} (hsc : SampNoQHM sc)
    {qc : QueryCode I} {L_min : ℕ} (hqc : QueryCodeQHLe L_min qc) :
    ∀ {Γ : List (Ty S)} {u : Ty S} (cm : Comp O I Γ u) (offs : Slots) (dst o : Nat),
      let EC : ExtCodeC O I := asmExtCodeC sc qc concreteCompMapCfmCode
      let p := compileComp w E EC cm offs dst o
      countQuery p ≤ compQueries cm ∧
      countHalt p ≤ countQuery p ∧
      countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length := by
  intro Γ u cm
  let EC : ExtCodeC O I := asmExtCodeC sc qc concreteCompMapCfmCode
  change GenCountsBnd (compileComp w E EC cm) (compQueries cm) L_min
  induction cm with
  | ret e => exact genBnd_of_noQHM (compileExpr_noQHM w hE e) L_min
  | bind c k ihc ihk =>
      intro offs dst o
      dsimp only [compileComp, codeLet, compQueries]
      exact genBnd_append_noQHM_right (genBnd_append (ihc _ _ _) (ihk _ _ _)) (noQHM_of_all rfl)
  | ite b c d ihc ihd =>
      intro offs dst o
      dsimp only [compileComp, codeIte, compQueries]
      have hcomm : compQueries c + compQueries d = compQueries d + compQueries c := Nat.add_comm _ _
      rw [hcomm]
      exact genBnd_append
        (genBnd_append_noQHM_right
          (genBnd_append_noQHM_left
            (noQHM_append (noQHM_append (compileExpr_noQHM w hE b _ _ _) (noQHM_of_all rfl))
              (noQHM_of_all rfl))
            (ihd _ _ _))
          (noQHM_of_all rfl))
        (ihc _ _ _)
  | caseOpt e n s ihn ihs =>
      intro offs dst o
      dsimp only [compileComp, codeCaseOpt, compQueries]
      exact genBnd_append_noQHM_right
        (genBnd_append
          (genBnd_append_noQHM_right
            (genBnd_append_noQHM_right
              (genBnd_append_noQHM_left
                (noQHM_append (noQHM_append (compileExpr_noQHM w hE e _ _ _) (noQHM_of_all rfl))
                  (noQHM_of_all rfl))
                (ihn _ _ _))
              (noQHM_of_all rfl))
            (noQHM_of_all rfl))
          (ihs _ _ _))
        (noQHM_of_all rfl)
  | caseSum e l r ihl ihr =>
      intro offs dst o
      dsimp only [compileComp, codeCaseSum, compQueries]
      exact genBnd_append_noQHM_right
        (genBnd_append
          (genBnd_append_noQHM_right
            (genBnd_append_noQHM_right
              (genBnd_append_noQHM_right
                (genBnd_append_noQHM_left
                  (noQHM_append (noQHM_append (noQHM_append (compileExpr_noQHM w hE e _ _ _)
                    (noQHM_of_all rfl)) (noQHM_of_all rfl)) (noQHM_of_all rfl))
                  (ihl _ _ _))
                (noQHM_of_all rfl))
              (noQHM_of_all rfl))
            (noQHM_of_all rfl))
          (ihr _ _ _))
        (noQHM_of_all rfl)
  | sample s e =>
      intro offs dst o
      dsimp only [compileComp, EC, asmExtCodeC, mkExtCodeC, codePrim, compQueries]
      obtain ⟨hq, hh, hm⟩ : NoQHM ((compileExpr w E e offs (dst + 1) o ++
          sc.gS s ((dst + 1) :: offs) (dst + 2) (o + exprLen E e)) ++
          copyFin (dst + 2) dst) :=
        noQHM_append (noQHM_append (compileExpr_noQHM w hE e _ _ _) (hsc s _ _ _))
          (noQHM_of_all rfl)
      exact ⟨by omega, by omega, hm, by rw [hq, Nat.mul_zero]; exact Nat.zero_le _⟩
  | query g e =>
      intro offs dst o
      dsimp only [compileComp, EC, asmExtCodeC, mkExtCodeC, codePrim, compQueries]
      have he := compileExpr_noQHM w hE e offs (dst + 1) o
      have hq := hqc g ((dst + 1) :: offs) (dst + 2) (o + exprLen E e)
      have hc : NoQHM (copyFin (dst + 2) dst) := noQHM_of_all rfl
      have hcl : (copyFin (dst + 2) dst).length = 6 := copyFin_length _ _
      simp only [countQuery_append, countHalt_append, countMacro_append, List.length_append,
        he.1, he.2.1, he.2.2, hc.1, hc.2.1, hc.2.2, hcl, Nat.zero_add, Nat.add_zero]
      exact ⟨by omega, by omega, by omega, by omega⟩
  | iter n e b ih =>
      intro offs dst o
      dsimp only [compileComp, codeIter, compQueries]
      exact genBnd_append_noQHM_right
        (genBnd_append_noQHM_right
          (genBnd_append_noQHM_right
            (genBnd_append_noQHM_left
              (noQHM_append (noQHM_append (compileExpr_noQHM w hE e _ _ _) (noQHM_of_all rfl))
                (noQHM_of_all rfl))
              (ih _ _ _))
            (noQHM_of_all rfl))
          (noQHM_of_all rfl))
        (noQHM_of_all rfl)
  | findM K l p ih =>
      intro offs dst o
      dsimp only [compileComp, EC, asmExtCodeC, codeLoopM, compQueries]
      exact genBnd_append_noQHM_right
        (genBnd_append_noQHM_right
          (genBnd_append_noQHM_left
            (noQHM_append (noQHM_append (compileExpr_noQHM w hE l _ _ _) (noQHM_of_all rfl))
              (noQHM_of_all rfl))
            (ih _ _ _))
          (noQHM_of_all rfl))
        (noQHM_of_all rfl)
  | anyM K l p ih =>
      intro offs dst o
      dsimp only [compileComp, EC, asmExtCodeC, codeLoopM, compQueries]
      exact genBnd_append_noQHM_right
        (genBnd_append_noQHM_right
          (genBnd_append_noQHM_left
            (noQHM_append (noQHM_append (compileExpr_noQHM w hE l _ _ _) (noQHM_of_all rfl))
              (noQHM_of_all rfl))
            (ih _ _ _))
          (noQHM_of_all rfl))
        (noQHM_of_all rfl)
  | mapM K l f ih =>
      intro offs dst o
      dsimp only [compileComp, EC, asmExtCodeC, concreteCompMapCfmCode, codeMapM, compQueries]
      exact genBnd_append_noQHM_right
        (genBnd_append_noQHM_right
          (genBnd_append_noQHM_right
            (genBnd_append_noQHM_left
              (noQHM_append (noQHM_append (noQHM_append (noQHM_append
                (compileExpr_noQHM w hE l _ _ _) (noQHM_of_all rfl)) (noQHM_of_all rfl))
                (noQHM_of_all rfl)) (noQHM_of_all rfl))
              (ih _ _ _))
            (noQHM_of_all rfl))
          (noQHM_of_all rfl))
        (noQHM_of_all rfl)
  | consumeFirstM K l p mk ih =>
      intro offs dst o
      dsimp only [compileComp, EC, asmExtCodeC, concreteCompMapCfmCode, codeConsumeFirstM,
        compQueries]
      exact genBnd_append_noQHM_right
        (genBnd_append_noQHM_right
          (genBnd_append_noQHM_right
            (genBnd_append_noQHM_right
              (genBnd_append_noQHM_right
                (genBnd_append_noQHM_right
                  (genBnd_append_noQHM_right
                    (genBnd_append_noQHM_right
                      (genBnd_append_noQHM_left
                        (noQHM_append (noQHM_append (noQHM_append (noQHM_append
                          (compileExpr_noQHM w hE l _ _ _) (noQHM_of_all rfl)) (noQHM_of_all rfl))
                          (noQHM_of_all rfl)) (noQHM_of_all rfl))
                        (ih _ _ _))
                      (noQHM_of_all rfl))
                    (noQHM_of_all rfl))
                  (noQHM_of_all rfl))
                (noQHM_of_all rfl))
              (noQHM_of_all rfl))
            (noQHM_of_all rfl))
          (compileExpr_noQHM w hE mk _ _ _))
        (noQHM_of_all rfl)
  | foldM K l z f ih =>
      intro offs dst o
      dsimp only [compileComp, EC, asmExtCodeC, codeFoldM, compQueries]
      exact genBnd_append_noQHM_right
        (genBnd_append_noQHM_right
          (genBnd_append_noQHM_right
            (genBnd_append_noQHM_left
              (noQHM_append (noQHM_append (noQHM_append (noQHM_append
                (compileExpr_noQHM w hE l _ _ _) (compileExpr_noQHM w hE z _ _ _))
                (noQHM_of_all rfl)) (noQHM_of_all rfl)) (noQHM_of_all rfl))
              (ih _ _ _))
            (noQHM_of_all rfl))
          (noQHM_of_all rfl))
        (noQHM_of_all rfl)

theorem compilePhase_counts_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : Nat) {E : ExtCode O} (hE : ExtNoQHM E)
    {sc : SampCode I} (hsc : SampNoQHM sc)
    {qc : QueryCode I} {L_min : ℕ} (hqc : QueryCodeQHLe L_min qc)
    {pc : PhaseCode} (hpc : PhaseCodeNoQHM pc)
    {Γ : List (Ty S)} {u : Ty S} (cm : Comp O I Γ u) :
    let EC : ExtCodeC O I := asmExtCodeC sc qc concreteCompMapCfmCode
    let p := compilePhase w E EC pc cm
    countQuery p ≤ compQueries cm ∧
    countHalt p ≤ countQuery p + 1 ∧
    countMacro p = 0 ∧
    L_min * countQuery p ≤ p.length := by
  let EC : ExtCodeC O I := asmExtCodeC sc qc concreteCompMapCfmCode
  have hb := compileComp_counts_asm_gen w hE hsc hqc cm pc.offs pc.dst pc.pre.length
  dsimp only [compilePhase, phaseProg]
  simp only [countQuery_append, countHalt_append, countMacro_append, List.length_append,
    List.length_singleton, hpc.1.1, hpc.1.2.1, hpc.1.2.2, hpc.2.1, hpc.2.2.1, hpc.2.2.2,
    countQuery, countHalt, countMacro, Nat.zero_add, Nat.add_zero]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Length-ratio site bounds for any 1-stage `compileRedB` (zero AST inspection!). -/
theorem compileRedB_sites_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (B w : ℕ) {E : ExtCode O} (hE : ExtNoQHM E)
    {sc : SampCode I} (hsc : SampNoQHM sc)
    {qc : QueryCode I} {L_min : ℕ} (hqc : QueryCodeQHLe L_min qc)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (hI : PhaseCodeNoQHM rc.init) (hS : PhaseCodeNoQHM rc.step) (hF : PhaseCodeNoQHM rc.fin) :
    let EC : ExtCodeC O I := asmExtCodeC sc qc concreteCompMapCfmCode
    let Tr := compileRedB B w E EC R rc
    red1QSites Tr ≤ compQueries R.init + compQueries R.handle + compQueries R.finish ∧
    red1HSites Tr ≤ red1QSites Tr + 3 ∧
    L_min * red1QSites Tr ≤ red1Len Tr := by
  let EC : ExtCodeC O I := asmExtCodeC sc qc concreteCompMapCfmCode
  have cI := compilePhase_counts_gen w hE hsc hqc hI R.init
  have cS := compilePhase_counts_gen w hE hsc hqc hS R.handle
  have cF := compilePhase_counts_gen w hE hsc hqc hF R.finish
  dsimp only
  rw [red1QSites_eq_countQuery, red1HSites_eq_countHalt]
  dsimp only [compileRedB, mkTransducer, red1Len]
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.mul_add, Nat.mul_add]
  omega

/-- Length-ratio site bounds for any 2-stage `compileRed2B` (zero AST inspection!). -/
theorem compileRed2B_sites_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (B w : ℕ) {E : ExtCode O} (hE : ExtNoQHM E)
    {sc : SampCode I} (hsc : SampNoQHM sc)
    {qc : QueryCode I} {L_min : ℕ} (hqc : QueryCodeQHLe L_min qc)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (hI : PhaseCodeNoQHM rc.init) (hP : PhaseCodeNoQHM rc.pre) (hC : PhaseCodeNoQHM rc.cd)
    (hR : PhaseCodeNoQHM rc.res) (hO : PhaseCodeNoQHM rc.post) (hF : PhaseCodeNoQHM rc.fin) :
    let EC : ExtCodeC O I := asmExtCodeC sc qc concreteCompMapCfmCode
    let Tr := compileRed2B B w E EC R rc
    red2QSites Tr ≤
      compQueries R.init + compQueries R.handlePre + compQueries R.resume +
        compQueries R.handlePost + compQueries R.chDone + compQueries R.finish ∧
    red2HSites Tr ≤ red2QSites Tr + 6 ∧
    L_min * red2QSites Tr ≤ red2Len Tr := by
  let EC : ExtCodeC O I := asmExtCodeC sc qc concreteCompMapCfmCode
  have c1 := compilePhase_counts_gen w hE hsc hqc hI R.init
  have c2 := compilePhase_counts_gen w hE hsc hqc hP R.handlePre
  have c3 := compilePhase_counts_gen w hE hsc hqc hR R.resume
  have c4 := compilePhase_counts_gen w hE hsc hqc hO R.handlePost
  have c5 := compilePhase_counts_gen w hE hsc hqc hC R.chDone
  have c6 := compilePhase_counts_gen w hE hsc hqc hF R.finish
  dsimp only
  rw [red2QSites_eq_countQuery, red2HSites_eq_countHalt]
  dsimp only [compileRed2B, mkTwoStage, red2Len]
  refine ⟨by omega, by omega, ?_⟩
  simp only [Nat.mul_add]
  omega

/-- 1-line `Red1RelocCap relocTightPolicy` from `Red1StaticCap` + explicit `(qS, hS)`. -/
theorem red1RelocCap_relocTight_of_static_and_sites {capB capI b l qS hS : ℕ}
    {R : OracleRAMTransducer} (hSt : Red1StaticCap b l R)
    (hq : red1QSites R ≤ qS) (hh : red1HSites R ≤ hS)
    (hbCap : b ≤ capB) (hFit : b + 443 * l + 4929 * qS + 1409 * hS + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI R :=
  red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hq hh hbCap hFit

/-- 1-line `Red2RelocCap relocTightPolicy` from `Red2StaticCap` + explicit `(qS, hS)`. -/
theorem red2RelocCap_relocTight_of_static_and_sites {capB capI b l qS hS : ℕ}
    {R : TwoStageRAMTransducer} (hSt : Red2StaticCap b l R)
    (hq : red2QSites R ≤ qS) (hh : red2HSites R ≤ hS)
    (hbCap : b ≤ capB) (hFit : b + 443 * l + 4929 * qS + 1409 * hS + 245036 ≤ capI) :
    Red2RelocCap relocTightPolicy capB capI R :=
  red2RelocCap_relocTight_of_sites hSt.1 hSt.2 hq hh hbCap hFit

/-- 1-line `Red1RelocCap relocTightPolicy` from `Red1StaticCap` + length-ratio `L_min` (zero AST walk!). -/
theorem red1RelocCap_relocTight_of_static_and_lenRatio {capB capI b l L_min : ℕ}
    {R : OracleRAMTransducer} (hSt : Red1StaticCap b l R)
    (hLpos : 0 < L_min) (hRatio : L_min * red1QSites R ≤ red1Len R)
    (hHalt : red1HSites R ≤ red1QSites R + 3)
    (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * (l / L_min) + 1409 * (l / L_min + 3) + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI R := by
  have hq : red1QSites R ≤ l / L_min := by
    rw [Nat.le_div_iff_mul_le hLpos, Nat.mul_comm]
    exact hRatio.trans hSt.2
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hq (hHalt.trans (by omega)) hbCap hFit

/-- 1-line `Red2RelocCap relocTightPolicy` from `Red2StaticCap` + length-ratio `L_min` (zero AST walk!). -/
theorem red2RelocCap_relocTight_of_static_and_lenRatio {capB capI b l L_min : ℕ}
    {R : TwoStageRAMTransducer} (hSt : Red2StaticCap b l R)
    (hLpos : 0 < L_min) (hRatio : L_min * red2QSites R ≤ red2Len R)
    (hHalt : red2HSites R ≤ red2QSites R + 6)
    (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * (l / L_min) + 1409 * (l / L_min + 6) + 245036 ≤ capI) :
    Red2RelocCap relocTightPolicy capB capI R := by
  have hq : red2QSites R ≤ l / L_min := by
    rw [Nat.le_div_iff_mul_le hLpos, Nat.mul_comm]
    exact hRatio.trans hSt.2
  exact red2RelocCap_relocTight_of_sites hSt.1 hSt.2 hq (hHalt.trans (by omega)) hbCap hFit

end CoreBridges

/-! ## §2. Polymorphic `InlineTblNoQHM` & `ExtNoQHM` for All Session `ExtCode`s -/

section SessionExtNoQHM

private theorem noQHM_storeWords : ∀ (ws : List Nat) (i : Nat), NoQHM (storeWords ws i)
  | [], _ => noQHM_nil
  | _ :: xs, i => noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl))
      (noQHM_storeWords xs (i + 1))

private theorem noQHM_litFin (ws : List Nat) (dst : Nat) : NoQHM (litFin ws dst) := by
  unfold litFin
  exact noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_storeWords ws 0)) (noQHM_of_all rfl)

private theorem noQHM_litOp {S : Sig} {O : Ops S} (w : Nat) (bs : List Bool) (o : O.Op) :
    InlineOpNoQHM (litOp (O := O) w bs o) := fun _ la ha =>
  noQHM_codeUn (la := la) ha (fun _ dst _ => noQHM_litFin _ dst)

private theorem noQHM_blobEqTbl {S : Sig} {O : Ops S} (w : Nat)
    {enc : (b : S.Base) → S.den b → List Bool}
    (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) :
    InlineTblNoQHM (blobEqTbl w spec?) := by
  intro o io h
  unfold blobEqTbl at h
  cases hs : spec? o with
  | none => rw [hs] at h; cases h
  | some sp =>
      rw [hs] at h; cases h
      intro ga la ha
      dsimp only [blobEqOp, codeBlobEq]
      exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_atomicWordTbl (ℓ : Nat) (Pt : Type) (w : Nat) :
    InlineTblNoQHM (atomicWordTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicWordTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals intro ga la ha offs dst o
  all_goals dsimp only [copyOp, headOp, copyCode, headCode]
  all_goals exact noQHM_append (ha _ _ _) (noQHM_of_all rfl)

private theorem noQHM_atomicScalarTbl (ℓ : Nat) (Pt : Type) :
    InlineTblNoQHM (atomicScalarTbl ℓ Pt) := by
  intro o io h
  cases o <;> simp only [atomicScalarTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals intro ga la ha offs dst o
  all_goals dsimp only [wordBlobOp, copyOp, wordBlobCode, copyCode]
  all_goals exact noQHM_append (ha _ _ _) (noQHM_of_all rfl)

private theorem noQHM_atomicL1bTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicL1bTbl ℓ Pt w) :=
  (noQHM_atomicWordTbl ℓ Pt w).orElse ((noQHM_atomicScalarTbl ℓ Pt).orElse (noQHM_blobEqTbl w _))

private theorem noQHM_atomicScalarWordTbl (ℓ : Nat) (Pt : Type) (w : Nat) :
    InlineTblNoQHM (atomicScalarWordTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicScalarWordTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals intro ga la ha
  all_goals dsimp only [swOp]
  all_goals exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_atomicCheckShortCtTbl (ℓ : Nat) (Pt : Type) :
    InlineTblNoQHM (atomicCheckShortCtTbl ℓ Pt) := by
  intro o io h
  cases o <;> simp only [atomicCheckShortCtTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha
  dsimp only [swOp]
  exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_atomicBvXorTbl (ℓ : Nat) (Pt : Type) (w : Nat) :
    InlineTblNoQHM (atomicBvXorTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicBvXorTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha
  dsimp only [swOp]
  exact noQHM_codeUn (la := la) ha (fun _ dst _ => by
    unfold bvXorFin; split_ifs <;> exact noQHM_of_all rfl)

private theorem noQHM_compMFTbl0 (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (compMFTbl0 ℓ Pt w) :=
  ((noQHM_blobEqTbl w _).orElse (noQHM_atomicL1bTbl ℓ Pt w)).orElse
    ((noQHM_atomicScalarWordTbl ℓ Pt w).orElse
      ((noQHM_atomicCheckShortCtTbl ℓ Pt).orElse (noQHM_atomicBvXorTbl ℓ Pt w)))

private theorem noQHM_atomicLitTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w K : Nat) :
    InlineTblNoQHM (atomicLitTbl ℓ Pt w K) := by
  intro o io h
  cases o <;> simp only [atomicLitTbl, reduceCtorEq] at h
  all_goals split at h; cases h; exact noQHM_litOp w _ _; cases h

private theorem noQHM_atomicFixedLitTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicFixedLitTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicFixedLitTbl, reduceCtorEq] at h
  all_goals split at h; cases h; exact noQHM_litOp w _ _; cases h

private theorem noQHM_atomicBv512LitTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicBv512LitTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicBv512LitTbl, reduceCtorEq] at h
  split at h
  · cases h; exact noQHM_litOp w _ _
  · cases h

private theorem noQHM_compLitAllTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (compLitAllTbl ℓ Pt w) :=
  (noQHM_atomicLitTbl ℓ Pt w _).orElse
    ((noQHM_atomicFixedLitTbl ℓ Pt w).orElse (noQHM_atomicBv512LitTbl ℓ Pt w))

private theorem noQHM_atomicFinValTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicFinValTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicFinValTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha
  dsimp only [finValOp, codeFinVal]
  exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_atomicConvTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicConvTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicConvTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals intro ga la ha
  all_goals dsimp only [convOp, codeConv]
  all_goals exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_atomicBeConvTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicBeConvTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicBeConvTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha
  dsimp only [u32BeBytesOp, codeBeConv]
  exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_atomicKeySerTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicKeySerTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicKeySerTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_atomicKeyDeserTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicKeyDeserTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicKeyDeserTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_atomicSplitWhisperTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicSplitWhisperTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicSplitWhisperTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_atomicPlainTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicPlainTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicPlainTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
  · intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
  · intro ga la ha
    exact noQHM_codeUn (la := la) ha (fun _ _ _ => by unfold btpFin; split_ifs <;> exact noQHM_of_all rfl)
  · intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_atomicWrapWhisperTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicWrapWhisperTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicWrapWhisperTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_atomicBytesTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicBytesTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicBytesTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_atomicBytesLtTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicBytesLtTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicBytesLtTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_atomicDeconvTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicDeconvTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicDeconvTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_atomicVarintTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicVarintTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicVarintTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_atomicWordConvExtraTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicWordConvExtraTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicWordConvExtraTbl, reduceCtorEq] at h
  · cases h; intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
  · cases h; intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
  · split at h; cases h; exact noQHM_litOp w _ _; cases h

private theorem noQHM_atomicBytesAppendTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicBytesAppendTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicBytesAppendTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_atomicSpqrAssembleTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicSpqrAssembleTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicSpqrAssembleTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_spqrPreambleFin (w dst oF : Nat) : NoQHM (spqrPreambleFin w dst oF) := by
  unfold spqrPreambleFin spqrParseNonEmpty spqrInnerIte spqrValidTail
  refine noQHM_append (noQHM_append (noQHM_of_all rfl)
    (noQHM_cons rfl (noQHM_append
      (noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl)
        (noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)))))
      (noQHM_cons rfl (noQHM_of_all rfl)))))
    (noQHM_cons rfl (noQHM_append (noQHM_of_all rfl)
      (noQHM_cons rfl (noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl))
        (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl))))))

private theorem noQHM_atomicSpqrPreambleTbl (ℓ : Nat) (Pt : Type) (w : Nat) :
    InlineTblNoQHM (atomicSpqrPreambleTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicSpqrPreambleTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha
  exact noQHM_codeUn (la := la) ha (fun _ dst o => noQHM_spqrPreambleFin w dst o)

private theorem noQHM_wrapPreKeyFin (w C dst o : Nat) : NoQHM (wrapPreKeyFin w C dst o) := by
  unfold wrapPreKeyFin nonEmptyPreKey
  refine noQHM_append (noQHM_of_all rfl) (noQHM_iteCode _ _ ?_ (noQHM_of_all rfl))
  refine noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_append
    (noQHM_append (noQHM_append (noQHM_append (noQHM_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · unfold segEk; exact noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl)
  · unfold segIk; exact noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl)
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · exact noQHM_of_all rfl
  · unfold segKemCt; exact noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl)
  · exact noQHM_of_all rfl

private theorem noQHM_atomicWrapPreKeyTbl (ℓ : Nat) (Pt : Type) (w : Nat) :
    InlineTblNoQHM (atomicWrapPreKeyTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicWrapPreKeyTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha
  exact noQHM_codeUn (la := la) ha (fun _ dst o => noQHM_wrapPreKeyFin w _ dst o)

private theorem noQHM_pkParse (w o : Nat) : NoQHM (pkParse w o) := by
  unfold pkParse pkLoop pkBody pkBodyCore pkInBounds
  refine noQHM_append (noQHM_of_all rfl)
    (noQHM_cons rfl (noQHM_append
      (noQHM_append
        (noQHM_iteCode _ _ (noQHM_of_all rfl)
          (noQHM_append (noQHM_of_all rfl)
            (noQHM_iteCode _ _ (noQHM_of_all rfl) (noQHM_of_all rfl))))
        (noQHM_of_all rfl))
      (noQHM_of_all rfl)))

private theorem noQHM_wireInnerFin (w dst oF : Nat) : NoQHM (wireInnerFin w dst oF) := by
  unfold wireInnerFin
  exact noQHM_append (noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_pkParse w _))
    (noQHM_of_all rfl)) (noQHM_of_all rfl)

private theorem noQHM_atomicWireInnerTbl (ℓ : Nat) (Pt : Type) (w : Nat) :
    InlineTblNoQHM (atomicWireInnerTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicWireInnerTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha
  exact noQHM_codeUn (la := la) ha (fun _ dst o => noQHM_wireInnerFin w dst o)

private theorem noQHM_parsePreKeyFin (w dst oF : Nat) : NoQHM (parsePreKeyFin w dst oF) := by
  unfold parsePreKeyFin parsePreKeyOut parsePreKeySome
  refine noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_pkParse w _))
    (noQHM_append (noQHM_of_all rfl) (noQHM_iteCode _ _ (noQHM_of_all rfl) ?_))
  refine noQHM_append (noQHM_of_all rfl)
    (noQHM_append (noQHM_of_all rfl)
      (noQHM_append (noQHM_of_all rfl)
        (noQHM_append (noQHM_of_all rfl)
          (noQHM_append (noQHM_of_all rfl)
            (noQHM_append (noQHM_of_all rfl)
              (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)))))))

private theorem noQHM_atomicParsePreKeyTbl (ℓ : Nat) (Pt : Type) (w : Nat) :
    InlineTblNoQHM (atomicParsePreKeyTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicParsePreKeyTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha
  exact noQHM_codeUn (la := la) ha (fun _ dst o => noQHM_parsePreKeyFin w dst o)

private theorem noQHM_nil_iff {r : ℕ} : NoQHM ([] : RAMProgram r) ↔ True :=
  ⟨fun _ => trivial, fun _ => noQHM_nil⟩

private theorem noQHM_cons_iff {r : ℕ} {i : RAMInstr r} {p : RAMProgram r} :
    NoQHM (i :: p) ↔ isQHM i = false ∧ NoQHM p := by
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨hi, hp⟩ => noQHM_cons hi hp⟩
  cases i <;> simp_all [isQHM, countQuery, countHalt, countMacro, NoQHM]

private theorem noQHM_append_iff {r : ℕ} {p q : RAMProgram r} :
    NoQHM (p ++ q) ↔ NoQHM p ∧ NoQHM q :=
  ⟨fun ⟨h1, h2, h3⟩ => by
      rw [countQuery_append] at h1
      rw [countHalt_append] at h2
      rw [countMacro_append] at h3
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩,
   fun ⟨hp, hq⟩ => noQHM_append hp hq⟩

private theorem noQHM_iteCode_iff {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o : Nat} :
    NoQHM (iteCode cnd e t o) ↔ NoQHM e ∧ NoQHM t := by
  simp only [iteCode, noQHM_cons_iff, noQHM_append_iff, isQHM, true_and]

private theorem noQHM_whenNeZero_iff {r z : Fin numRegs} {body : List (RAMInstr numRegs)} {o : Nat} :
    NoQHM (whenNeZero r z body o) ↔ NoQHM body := by
  simp only [whenNeZero, noQHM_iteCode_iff, noQHM_nil_iff, and_true]

private theorem noQHM_loopCode_iff {cnd : RAMCond numRegs} {body : List (RAMInstr numRegs)} {o : Nat} :
    NoQHM (loopCode cnd body o) ↔ NoQHM body := by
  simp only [loopCode, noQHM_cons_iff, noQHM_append_iff, noQHM_nil_iff, isQHM, true_and, and_true]

private theorem noQHM_ghostStateJoinFin (w dst oF : Nat) : NoQHM (ghostStateJoinFin w dst oF) := by
  simp only [ghostStateJoinFin, emitScCode, scSomeCode, emitRecvChainsCode, rcLoop, rcBody,
    noQHM_append_iff, noQHM_cons_iff, noQHM_nil_iff, isQHM, true_and, and_true]
  repeat' constructor

private theorem noQHM_ghostStateSplitFin (w dst oF : Nat) : NoQHM (ghostStateSplitFin w dst oF) := by
  simp only [ghostStateSplitFin, readScStageCode, scSomeBuildCode, readRcsStageCode,
    readRcsTake5Code, Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit.rcLoop,
    rcBodyCode, readCkOptCode, readMksCode, mksLoop, mksBodyCode, skipRcTailCode, skipRcLoop,
    skipRcBodyCode, readPqStStageCode, readEpStageCode, readCEpsStageCode, cEpsLoop, cEpsBodyCode,
    noQHM_append_iff, noQHM_cons_iff, noQHM_nil_iff, isQHM, true_and, and_true]
  repeat' constructor

private theorem noQHM_atomicGhostStateFullTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicGhostStateFullTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicGhostStateFullTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · intro ga la ha
    change GenNoQHM (codeUn ga la (fun _ dst oF => ghostStateSplitFin w dst oF))
    exact noQHM_codeUn (la := la) ha (fun _ dst o => noQHM_ghostStateSplitFin w dst o)
  · intro ga la ha
    change GenNoQHM (codeUn ga la (fun _ dst oF => ghostStateJoinFin w dst oF))
    exact noQHM_codeUn (la := la) ha (fun _ dst o => noQHM_ghostStateJoinFin w dst o)

private theorem noQHM_partneredInnerFin (w dst oF : Nat) : NoQHM (partneredInnerFin w dst oF) := by
  unfold partneredInnerFin partSel partPrekey
  refine noQHM_append (noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_pkParse w _)) ?_)
    (noQHM_of_all rfl)
  exact noQHM_append (noQHM_of_all rfl)
    (noQHM_iteCode _ _ (noQHM_of_all rfl)
      (noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl)))

private theorem noQHM_atomicPartneredInnerTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicPartneredInnerTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicPartneredInnerTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha
  exact noQHM_codeUn (la := la) ha (fun _ dst o => noQHM_partneredInnerFin w dst o)

private theorem noQHM_emitOptDir (tag : BitVec 8) (o : Nat) : NoQHM (emitOptDir tag o) := by
  simp only [emitOptDir, emitPrevField, emitPrevBody, emitPrevEntries,
    noQHM_append_iff, noQHM_cons_iff, noQHM_whenNeZero_iff, noQHM_nil_iff,
    isQHM, true_and, and_true]
  repeat' constructor

private theorem noQHM_segVn (o : Nat) : NoQHM (segVn o) := by
  simp only [segVn, vnRawLen, emitOptParams, noQHM_append_iff, noQHM_cons_iff,
    noQHM_whenNeZero_iff, noQHM_nil_iff, isQHM, and_true]
  repeat' constructor

private def NoQHM' {r : ℕ} (p : RAMProgram r) : Prop := NoQHM p

private theorem noQHM'_of_all {r : ℕ} {p : RAMProgram r}
    (h : p.all (fun i => !isQHM i) = true) : NoQHM' p := noQHM_of_all h

private theorem noQHM'_of {r : ℕ} {p : RAMProgram r} (h : NoQHM p) : NoQHM' p := h

private theorem noQHM'_nil_iff {r : ℕ} : NoQHM' ([] : RAMProgram r) ↔ True := noQHM_nil_iff

private theorem noQHM'_cons_iff {r : ℕ} {i : RAMInstr r} {p : RAMProgram r} :
    NoQHM' (i :: p) ↔ isQHM i = false ∧ NoQHM' p := noQHM_cons_iff

private theorem noQHM'_append_iff {r : ℕ} {p q : RAMProgram r} :
    NoQHM' (p ++ q) ↔ NoQHM' p ∧ NoQHM' q := noQHM_append_iff

private theorem noQHM'_iteCode_iff {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o : Nat} :
    NoQHM' (iteCode cnd e t o) ↔ NoQHM' e ∧ NoQHM' t := noQHM_iteCode_iff

private theorem noQHM'_whenNeZero_iff {r z : Fin numRegs} {body : List (RAMInstr numRegs)} {o : Nat} :
    NoQHM' (whenNeZero r z body o) ↔ NoQHM' body := noQHM_whenNeZero_iff

private theorem noQHM'_emitOptDir (tag : BitVec 8) (o : Nat) : NoQHM' (emitOptDir tag o) :=
  noQHM_emitOptDir tag o

private theorem noQHM'_m64Code : NoQHM' m64Code := by apply noQHM'_of_all; rfl
private theorem noQHM'_varLenCode (o : Nat) : NoQHM' (varLenCode o) := by apply noQHM'_of_all; rfl
private theorem noQHM'_sext32Code : NoQHM' sext32Code := by apply noQHM'_of_all; rfl
private theorem noQHM'_loadU64 : NoQHM' loadU64 := by apply noQHM'_of_all; rfl

private theorem noQHM'_addU32Len (o : Nat) : NoQHM' (addU32Len o) := by
  simp only [addU32Len, noQHM'_append_iff, noQHM'_cons_iff, noQHM'_whenNeZero_iff, noQHM'_nil_iff,
    isQHM, eq_self, true_and, and_true]
  repeat' (with_reducible apply And.intro)
  all_goals first | with_reducible exact noQHM'_varLenCode _ | (apply noQHM'_of_all; rfl)

private theorem noQHM'_addI32Len (o : Nat) : NoQHM' (addI32Len o) := by
  simp only [addI32Len, noQHM'_append_iff, noQHM'_cons_iff, noQHM'_whenNeZero_iff, noQHM'_nil_iff,
    isQHM, eq_self, and_true]
  repeat' (with_reducible apply And.intro)
  all_goals first
    | with_reducible exact noQHM'_sext32Code
    | with_reducible exact noQHM'_varLenCode _
    | (apply noQHM'_of_all; rfl)

private theorem noQHM'_addU64Len (o : Nat) : NoQHM' (addU64Len o) := by
  simp only [addU64Len, noQHM'_append_iff, noQHM'_cons_iff, noQHM'_whenNeZero_iff, noQHM'_nil_iff,
    isQHM, eq_self, true_and, and_true]
  repeat' (with_reducible apply And.intro)
  all_goals first
    | with_reducible exact noQHM'_loadU64
    | with_reducible exact noQHM'_varLenCode _

private theorem noQHM'_addBytesLen (o : Nat) : NoQHM' (addBytesLen o) := by
  simp only [addBytesLen, noQHM'_append_iff, noQHM'_cons_iff, noQHM'_whenNeZero_iff, noQHM'_nil_iff,
    isQHM, eq_self, true_and, and_true]
  repeat' (with_reducible apply And.intro)
  all_goals first
    | with_reducible exact noQHM'_m64Code
    | with_reducible exact noQHM'_varLenCode _
    | (apply noQHM'_of_all; rfl)

private theorem noQHM'_addOptParamsLen (o : Nat) : NoQHM' (addOptParamsLen o) := by
  simp only [addOptParamsLen, paramsRawLen, noQHM'_append_iff, noQHM'_cons_iff,
    noQHM'_whenNeZero_iff, noQHM'_nil_iff, isQHM, eq_self, true_and, and_true]
  repeat' (with_reducible apply And.intro)
  all_goals first
    | with_reducible exact noQHM'_addU32Len _
    | with_reducible exact noQHM'_m64Code
    | with_reducible exact noQHM'_varLenCode _
    | (apply noQHM'_of_all; rfl)

private theorem noQHM'_linkRawLen (o : Nat) : NoQHM' (linkRawLen o) := by
  simp only [linkRawLen, addOptDirLen, dirRawLen, addPrevLen,
    noQHM'_append_iff, noQHM'_cons_iff, noQHM'_whenNeZero_iff, noQHM'_nil_iff, isQHM, eq_self,
    true_and, and_true]
  repeat' (with_reducible apply And.intro)
  all_goals first
    | with_reducible exact noQHM'_addU32Len _
    | with_reducible exact noQHM'_addBytesLen _
    | with_reducible exact noQHM'_m64Code
    | with_reducible exact noQHM'_varLenCode _
    | (apply noQHM'_of_all; rfl)

private theorem noQHM'_linksLenLoop (o : Nat) : NoQHM' (linksLenLoop o) := by
  simp only [linksLenLoop, linksLenWhile, linksLenBody, linksLenStepPost, noQHM'_append_iff,
    noQHM'_cons_iff, noQHM'_nil_iff, isQHM, eq_self, true_and, and_true]
  repeat' (with_reducible apply And.intro)
  all_goals first
    | with_reducible exact noQHM'_linkRawLen _
    | with_reducible exact noQHM'_m64Code
    | with_reducible exact noQHM'_varLenCode _
    | (apply noQHM'_of_all; rfl)

private theorem noQHM'_chRawLen (o : Nat) : NoQHM' (chRawLen o) := by
  unfold chRawLen
  have hL : ∀ p q : RAMProgram numRegs, NoQHM' p → NoQHM' q → NoQHM' (p ++ q) := fun _ _ => noQHM_append
  have hW : NoQHM' (Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin.wrScr
      Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin.slotCur
      Computational.Proofs.WordRAM.Compile.Templates.BitCopy.u1) := by apply noQHM'_of_all; rfl
  have hR : NoQHM' (Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin.rdScr
      Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin.slotCur
      Computational.Proofs.WordRAM.Compile.Templates.BitCopy.u1) := by apply noQHM'_of_all; rfl
  have hS0 : NoQHM' Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey.step0 := by
    apply noQHM'_of_all; rfl
  have hS1 : NoQHM' Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey.step1 := by
    apply noQHM'_of_all; rfl
  have hC : NoQHM' [.const Computational.Proofs.WordRAM.Compile.Templates.BitCopy.xF 0] := by
    apply noQHM'_of_all; rfl
  repeat' (first
    | with_reducible apply hL
    | with_reducible exact hW | with_reducible exact hR
    | with_reducible exact hS0 | with_reducible exact hS1 | with_reducible exact hC
    | with_reducible exact noQHM'_addI32Len _
    | with_reducible exact noQHM'_addU64Len _
    | with_reducible exact noQHM'_linksLenLoop _
    | with_reducible exact noQHM'_addBytesLen _
    | with_reducible exact noQHM'_addOptParamsLen _)

private theorem noQHM'_emitLinksLoop (o : Nat) : NoQHM' (emitLinksLoop o) := by
  simp only [emitLinksLoop, emitLinksWhile, emitLinksBody, emitSubHdr, noQHM'_append_iff,
    noQHM'_cons_iff, noQHM'_nil_iff, isQHM, eq_self, true_and, and_true]
  repeat' (with_reducible apply And.intro)
  all_goals first
    | with_reducible exact noQHM'_linkRawLen _
    | with_reducible exact noQHM'_emitOptDir _ _
    | with_reducible exact noQHM'_m64Code
    | (apply noQHM'_of_all; rfl)

private theorem noQHM_segCh (o : Nat) : NoQHM (segCh o) := by
  change NoQHM' (segCh o)
  simp only [segCh, emitSubHdr, emitI32Field, emitU64Field, emitBytesField, emitOptParams,
    paramsRawLen, emitU32Field, noQHM'_append_iff, noQHM'_cons_iff, noQHM'_whenNeZero_iff,
    noQHM'_nil_iff, isQHM, eq_self, true_and, and_true]
  repeat' (with_reducible apply And.intro)
  all_goals first
    | with_reducible exact noQHM'_chRawLen _
    | with_reducible exact noQHM'_emitLinksLoop _
    | with_reducible exact noQHM'_addU32Len _
    | with_reducible exact noQHM'_m64Code
    | with_reducible exact noQHM'_sext32Code
    | with_reducible exact noQHM'_loadU64
    | (apply noQHM'_of_all; rfl)

private theorem noQHM_spqrJoinFin (w dst o : Nat) : NoQHM (spqrJoinFin w dst o) := by
  unfold spqrJoinFin
  exact noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_of_all rfl)
    (noQHM_segVn _)) (noQHM_segCh _)) (noQHM_of_all rfl)) (noQHM_of_all rfl)

private theorem noQHM_atomicSpqrStateJoinTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (atomicSpqrStateJoinTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicSpqrStateJoinTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha
  exact noQHM_codeUn (la := la) ha (fun _ dst o => noQHM_spqrJoinFin w dst o)

private theorem noQHM_smParseBlock (w dst o : Nat) : NoQHM (smParseBlock w dst o) := by
  simp only [smParseBlock, smLoop, smBody, termArm, dispBlock,
    noQHM_append_iff, noQHM_cons_iff, noQHM_iteCode_iff, noQHM_nil_iff, isQHM, true_and, and_true]
  repeat' constructor

private theorem noQHM_smOut (w dst oOut : Nat) : NoQHM (smOut w dst oOut) := by
  simp only [smOut, smOutSome, noQHM_append_iff, noQHM_cons_iff, noQHM_iteCode_iff, noQHM_nil_iff,
    isQHM, true_and, and_true]
  repeat' constructor

theorem noQHM_atomicSignalMsgParseTbl (ℓ : Nat) (Pt : Type) (w : Nat) :
    InlineTblNoQHM (atomicSignalMsgParseTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicSignalMsgParseTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · intro ga la ha
    exact noQHM_codeUn (la := la) ha (fun _ dst o => by
      unfold isValidSignalWireFin
      exact noQHM_append (noQHM_smParseBlock w dst o) (noQHM_of_all rfl))
  · intro ga la ha
    exact noQHM_codeUn (la := la) ha (fun _ dst o => by
      unfold signalMsgParseFin
      exact noQHM_append (noQHM_smParseBlock w dst o) (noQHM_smOut w dst _))

private theorem noQHM_compPreKeyTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (compPreKeyTbl ℓ Pt w) :=
  (noQHM_atomicWireInnerTbl ℓ Pt w).orElse
    ((noQHM_atomicParsePreKeyTbl ℓ Pt w).orElse
      ((noQHM_atomicPartneredInnerTbl ℓ Pt w).orElse
        ((noQHM_atomicSpqrStateJoinTbl ℓ Pt w).orElse (noQHM_atomicSignalMsgParseTbl ℓ Pt w))))

private theorem noQHM_compMFTblX (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (compMFTblX ℓ Pt w) :=
  ((noQHM_atomicFinValTbl ℓ Pt w).orElse
    ((noQHM_atomicConvTbl ℓ Pt w).orElse
      ((noQHM_atomicBeConvTbl ℓ Pt w).orElse
        ((noQHM_atomicKeySerTbl ℓ Pt w).orElse
          ((noQHM_atomicKeyDeserTbl ℓ Pt w).orElse
            ((noQHM_atomicSplitWhisperTbl ℓ Pt w).orElse
              ((noQHM_atomicPlainTbl ℓ Pt w).orElse
                ((noQHM_atomicWrapWhisperTbl ℓ Pt w).orElse
                  ((noQHM_atomicSpqrAssembleTbl ℓ Pt w).orElse
                    ((noQHM_atomicSpqrPreambleTbl ℓ Pt w).orElse
                      ((noQHM_atomicWrapPreKeyTbl ℓ Pt w).orElse
                        ((noQHM_atomicGhostStateFullTbl ℓ Pt w).orElse
                          (noQHM_compPreKeyTbl ℓ Pt w))))))))))))).orElse
    ((noQHM_atomicBytesTbl ℓ Pt w).orElse
      ((noQHM_atomicBytesLtTbl ℓ Pt w).orElse
        ((noQHM_atomicDeconvTbl ℓ Pt w).orElse
          ((noQHM_atomicVarintTbl ℓ Pt w).orElse
            ((noQHM_atomicWordConvExtraTbl ℓ Pt w).orElse (noQHM_atomicBytesAppendTbl ℓ Pt w))))))

/-- Polymorphic `InlineTblNoQHM` for `compMFTbl ℓ Pt w`. -/
theorem noQHM_compMFTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (compMFTbl ℓ Pt w) :=
  ((noQHM_compMFTbl0 ℓ Pt w).orElse (noQHM_compLitAllTbl ℓ Pt w)).orElse (noQHM_compMFTblX ℓ Pt w)

private theorem noQHM_spqrParseBlock (w dst o : Nat) : NoQHM (spqrParseBlock w dst o) := by
  simp only [spqrParseBlock, spqrPrologue, proSetup, proPatchAll, proPatchRest, spqrLoop, spqrBody,
    spqrByteIte, spqrTermArm, termMergeIte, termKeyIte, termValIte, keyDisp, keyDispIte, valDisp,
    valDispIte, valLt400, valLt400Ite, enterRowSub, enterRowSubIte, spqrPostCheck, postTopIte,
    noQHM_append_iff, noQHM_loopCode_iff, noQHM_iteCode_iff, noQHM_nil_iff, true_and, and_true]
  repeat' constructor

private theorem noQHM'_emitV1UcCode (o : Nat) : NoQHM' (emitV1UcCode o) := by
  simp only [emitV1UcCode, emitUc5BytesLoop, emitUc5BytesBody, emitCSliceUncond,
    noQHM'_append_iff, noQHM'_cons_iff, noQHM'_iteCode_iff, noQHM'_nil_iff, isQHM, eq_self,
    true_and, and_true]
  repeat' (with_reducible apply And.intro)
  all_goals (apply noQHM'_of_all; rfl)

private theorem noQHM'_emitCRepSlices (o : Nat) : NoQHM' (emitCRepSlices o) := by
  simp only [emitCRepSlices, emitCRepLoop, emitCRepBody,
    noQHM'_append_iff, noQHM'_cons_iff, noQHM'_nil_iff, isQHM, eq_self,
    true_and, and_true]
  repeat' (with_reducible apply And.intro)
  all_goals (apply noQHM'_of_all; rfl)

private theorem noQHM'_emitV1EncDecCode (o : Nat) : NoQHM' (emitV1EncDecCode o) := by
  simp only [emitV1EncDecCode, emitEncDecPhaseLoop, emitEncDecPhaseBody, emitPhaseScLoop,
    emitPhaseScBody, emitPhaseRepLoop, emitPhaseRepBody, noQHM'_append_iff, noQHM'_cons_iff,
    noQHM'_iteCode_iff, noQHM'_nil_iff, isQHM, eq_self, true_and, and_true]
  repeat' (with_reducible apply And.intro)
  all_goals first
    | with_reducible exact noQHM'_emitCRepSlices _
    | (apply noQHM'_of_all; rfl)

private theorem noQHM_buildOptV1Code (w o : Nat) : NoQHM (buildOptV1Code w o) := by
  change NoQHM' (buildOptV1Code w o)
  simp only [buildOptV1Code, v1NonZeroArm, calcAuthAndUcLenCode, calcEncDecLenCode, calcChkLenCode,
    noQHM'_append_iff, noQHM'_cons_iff, noQHM'_iteCode_iff, noQHM'_nil_iff, isQHM,
    eq_self, true_and, and_true]
  repeat' (with_reducible apply And.intro)
  all_goals first
    | with_reducible exact noQHM'_emitV1UcCode _
    | with_reducible exact noQHM'_emitV1EncDecCode _
    | (apply noQHM'_of_all; rfl)

private theorem noQHM_buildOptVnCode (w o : Nat) : NoQHM (buildOptVnCode w o) := by
  change NoQHM' (buildOptVnCode w o)
  simp only [buildOptVnCode, noQHM'_append_iff, noQHM'_cons_iff, noQHM'_iteCode_iff,
    noQHM'_nil_iff, isQHM, eq_self, and_true]
  repeat' (with_reducible apply And.intro)
  all_goals (apply noQHM'_of_all; rfl)

private theorem noQHM_buildOptChCode (w o : Nat) : NoQHM (buildOptChCode w o) := by
  simp only [buildOptChCode, linksOuterLoop, linksOuterBody, linkSideLoop, linkSideBody,
    buildOptDirCode, prevEntryLoop, prevEntryBody, noQHM_append_iff, noQHM_cons_iff,
    noQHM_iteCode_iff, noQHM_nil_iff, isQHM, true_and, and_true]
  repeat' constructor

private theorem noQHM_spqrOutSome (w dst oS : Nat) : NoQHM (spqrOutSome w dst oS) := by
  unfold spqrOutSome
  exact noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_of_all rfl)
    (noQHM_buildOptV1Code w _)) (noQHM_buildOptVnCode w _)) (noQHM_buildOptChCode w _))
    (noQHM_of_all rfl)

private theorem noQHM_spqrSplitOut (rHpBase : Fin numRegs) (w dst oOut : Nat) :
    NoQHM (spqrSplitOut rHpBase w dst oOut) := by
  unfold spqrSplitOut
  exact noQHM_append (noQHM_of_all rfl)
    (noQHM_iteCode _ _ (noQHM_of_all rfl) (noQHM_spqrOutSome w dst _))

theorem noQHM_atomicSpqrStateSplitTbl (ℓ : Nat) (Pt : Type) (w : Nat) :
    InlineTblNoQHM (atomicSpqrStateSplitTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicSpqrStateSplitTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  intro ga la ha
  exact noQHM_codeUn (la := la) ha (fun _ dst o => by
    unfold spqrStateSplitFin
    exact noQHM_append (noQHM_spqrParseBlock w dst o) (noQHM_spqrSplitOut _ w dst _))

theorem extNoQHM_compEMF (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    ExtNoQHM (compEMF ℓ Pt w) :=
  extNoQHM_inlineE (noQHM_compMFTbl ℓ Pt w)

theorem extNoQHM_fsEMF0 (ℓ : Nat) (Pt : Type) [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : Nat) :
    ExtNoQHM (fsEMF0 ℓ Pt C encT w) :=
  extNoQHM_sumInl _ (extNoQHM_compEMF ℓ Pt w)

theorem extNoQHM_fsEMF (ℓ : Nat) (Pt : Type) [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : Nat) {sigTbl : InlineTbl (atomicPureOps ℓ Pt)}
    (hsig : InlineTblNoQHM sigTbl) :
    ExtNoQHM (fsEMF ℓ Pt C encT w sigTbl) :=
  extNoQHM_sumInl _ (extNoQHM_inlineE ((noQHM_compMFTbl ℓ Pt w).orElse hsig))

theorem extNoQHM_fig8PureExtCode (ℓ : Nat) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) (w : Nat) :
    ExtNoQHM (fig8PureExtCode ℓ Pt C Dh encPt encT lam w) :=
  extNoQHM_sumInl _ (extNoQHM_fsEMF0 ℓ Pt C encT w)

theorem extNoQHM_sessLiftExtCode (ℓ : Nat) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {E₀ : ExtCode (atomicPureOps ℓ Pt)} (h₀ : ExtNoQHM E₀) :
    ExtNoQHM (sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam E₀) :=
  extNoQHM_sumInl _ (extNoQHM_sumInl _ (extNoQHM_sumInl _ (extNoQHM_sumInl _ h₀)))

theorem extNoQHM_sessPureExtCode (ℓ : Nat) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : Nat) :
    ExtNoQHM (Fig8ExtCode.sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) :=
  extNoQHM_sumInl _ (extNoQHM_sumInl _ (extNoQHM_fig8PureExtCode ℓ Pt C Dh encPt encT lam w))

theorem extNoQHM_spkSessPureExtCode (ℓ : Nat) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : Nat) :
    ExtNoQHM (SpkExtCode.sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) :=
  extNoQHM_sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam (extNoQHM_compEMF ℓ Pt w)

theorem extNoQHM_sessSpqrExtCode (ℓ : Nat) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : Nat)
    {extraTbl : InlineTbl (atomicPureOps ℓ Pt)} (hex : InlineTblNoQHM extraTbl) :
    ExtNoQHM (sessSpqrExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w extraTbl) :=
  extNoQHM_sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam
    (extNoQHM_inlineE ((noQHM_compMFTbl ℓ Pt w).orElse hex))

theorem extNoQHM_hop2ExtCode (ℓ : Nat) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : Nat) :
    ExtNoQHM (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) := by
  have h0 := extNoQHM_sessSpqrExtCode ℓ Pt C K Dh encPt encT decT lam w
    (noQHM_atomicSpqrStateSplitTbl ℓ Pt w)
  refine ⟨h0.findB, h0.anyB, h0.mapB, h0.foldrB, fun o ga la ha => ?_⟩
  dsimp only [hop2ExtCode]
  split_ifs
  · dsimp only [codeBlobEq]
    exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
  · exact h0.op o ga la ha

end SessionExtNoQHM

/-! ## §3. `SampNoQHM` & `QueryCodeQHLe` for All Session Samplers and Query Codes -/

section SessionSampAndQueryCodes

private theorem noQHM_wordsBlk : ∀ cs, NoQHM (wordsBlk cs)
  | [] => noQHM_nil
  | _ :: cs => noQHM_append (noQHM_of_all rfl) (noQHM_wordsBlk cs)

private theorem noQHM_randBaseBlk (n : Nat) (caps : List Nat) (dst : Nat) :
    NoQHM (randBaseBlk n caps dst) :=
  noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_wordsBlk caps)) (noQHM_of_all rfl)

theorem sampNoQHM_unifSampCodeR {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Bs : Type} {f : Bs → S.Base} [∀ b : Bs, SampleableType (S.den (f b))]
    {w : Nat} {cost : Bs → Nat}
    (R : UnifBaseRand f w) (hI : I.smp = unifSamplersR cost R) :
    SampNoQHM (unifSampCodeR R hI) := by
  cases I; dsimp only at hI; subst hI
  intro s offs dst o
  cases s with
  | bool => exact noQHM_of_all rfl
  | index k => cases k <;> exact noQHM_of_all rfl
  | base b => exact noQHM_randBaseBlk _ _ _

theorem sampNoQHM_atomicSampCodeR {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (w : Nat) (hw : 0 < w)
    (hI : I.smp = unifSamplersR _ (atomicBaseRand ℓ Pt w hw)) :
    SampNoQHM (atomicSampCodeR w hw hI) :=
  sampNoQHM_unifSampCodeR _ hI

theorem sampNoQHM_preReSampAtomicSampCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type}
    {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (hJ : J.smp = ReductionDsl.atomicBaseSamplers ℓ Pt) (w : Nat) (hw : 0 < w) :
    SampNoQHM (preReSampAtomicSampCode (J := J) hJ w hw) := by
  cases J; dsimp only at hJ; subst hJ
  intro s offs dst o
  cases s with
  | bool => exact noQHM_of_all rfl
  | index k => cases k <;> exact noQHM_of_all rfl
  | base b => exact noQHM_randBaseBlk _ _ _

theorem sampNoQHM_sessBaseSampCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (w : Nat) (hw0 : 0 < w) :
    SampNoQHM (sessBaseSampCode (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) w hw0) :=
  fun s offs dst o =>
    sampNoQHM_atomicSampCodeR
      (I := reSampI (Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (Fig8Compile.sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      w hw0 rfl s offs dst o

theorem sampNoQHM_fsAdvSampCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) {ιW : Type} (W : OracleSpec ιW)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (w : Nat) (hw : 0 < w)
    (hJ : J.smp = unifSamplersR _ (atomicBaseRand ℓ Pt w hw)) :
    SampNoQHM (fsAdvSampCode ℓ Pt C encT W (J := J) w hw hJ) := by
  unfold fsAdvSampCode
  exact sampNoQHM_atomicSampCodeR (I := FsAssembly.fsPadIface ℓ Pt C encT W J) w hw hJ

theorem sampNoQHM_fsCoinSampCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : Nat) (hw : 0 < w) :
    SampNoQHM (fsCoinSampCode ℓ Pt C encT w hw) :=
  sampNoQHM_atomicSampCodeR w hw rfl

private theorem noQHM_navSteps : ∀ (π : List Bool), NoQHM (navSteps π)
  | [] => noQHM_nil
  | b :: bs => by
      simp only [navSteps, List.flatMap_cons]
      refine noQHM_append ?_ (noQHM_navSteps bs)
      cases b <;> exact noQHM_of_all rfl

private theorem noQHM_navCode (π : List Bool) : NoQHM (navCode π) :=
  noQHM_cons rfl (noQHM_navSteps π)

private theorem noQHM_wrConst (lenR : Fin numRegs) (b : Bool) (o : Nat) :
    NoQHM (wrConst lenR b o) := by
  unfold wrConst; cases b <;> exact noQHM_of_all rfl

private theorem noQHM_wrConstSeq (lenR : Fin numRegs) :
    ∀ (bs : List Bool) (o : Nat), NoQHM (wrConstSeq lenR bs o)
  | [], _ => noQHM_nil
  | b :: bs, o => noQHM_append (noQHM_wrConst lenR b o) (noQHM_wrConstSeq lenR bs (o + 12))

theorem noQHM_sLayPtDesCode {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    NoQHM (sLayPtDesCode (ℓ := ℓ) (Pt := Pt) w hw t h o) :=
  noQHM_nwCode _ (noQHM_ndes w (aEnc ℓ Pt) hw _ _) _ _ _ o

private theorem noQHM_sLayPtCap {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat),
      NoQHM ((sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).code o)
  | .unit, _, o => by dsimp only [sLayPtCap, NDesCap.ofNDesI]; exact noQHM_ndes w (aEnc ℓ Pt) hw _ _ o
  | .bool, _, o => by dsimp only [sLayPtCap, NDesCap.ofNDesI]; exact noQHM_ndes w (aEnc ℓ Pt) hw _ _ o
  | .base _, _, o => by dsimp only [sLayPtCap, NDesCap.ofNDesI]; exact noQHM_ndes w (aEnc ℓ Pt) hw _ _ o
  | .nat, _, _ => noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl)
  | .prod t u, h, _ =>
      noQHM_append (noQHM_of_all rfl)
        (noQHM_append (noQHM_sLayPtCap hw t h.1 _)
          (noQHM_append (noQHM_of_all rfl)
            (noQHM_append (noQHM_sLayPtCap hw u h.2 _) (noQHM_of_all rfl))))
  | .opt t, h, _ =>
      noQHM_append (noQHM_of_all rfl)
        (noQHM_iteC _ _
          (fun _ => noQHM_append (noQHM_of_all rfl)
            (noQHM_append (noQHM_sLayPtCap hw t h _) (noQHM_of_all rfl)))
          (fun _ => noQHM_of_all rfl))
  | .sum t u, h, _ =>
      noQHM_append (noQHM_of_all rfl)
        (noQHM_iteC _ _
          (fun _ => noQHM_append (noQHM_of_all rfl)
            (noQHM_append (noQHM_sLayPtCap hw u h.2 _) (noQHM_of_all rfl)))
          (fun _ => noQHM_append (noQHM_of_all rfl)
            (noQHM_append (noQHM_sLayPtCap hw t h.1 _) (noQHM_of_all rfl))))
  | .list t, h, _ =>
      noQHM_append (noQHM_of_all rfl)
        (noQHM_append (noQHM_of_all rfl)
          (noQHM_cons rfl
            (noQHM_append (noQHM_of_all rfl)
              (noQHM_append (noQHM_sLayPtCap hw t h _)
                (noQHM_append (noQHM_of_all rfl)
                  (noQHM_append (noQHM_of_all rfl) (noQHM_cons rfl (noQHM_of_all rfl))))))))
  | .tbl _, h, _ => h.elim

theorem noQHM_sLayPtDesCodeCap {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    NoQHM (sLayPtDesCodeCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h o) :=
  noQHM_append (noQHM_of_all rfl)
    (noQHM_append (noQHM_sLayPtCap hw t h _) (noQHM_of_all rfl))

private theorem noQHM_copyBitsFromBlob (lenR : Fin numRegs) :
    ∀ k o, NoQHM (copyBitsFromBlob lenR k o)
  | 0, _ => noQHM_nil
  | k + 1, _ => noQHM_append (noQHM_of_all rfl)
      (noQHM_append (noQHM_of_all rfl) (noQHM_copyBitsFromBlob lenR k _))

private theorem noQHM_wireByte66Step (lenR : Fin numRegs) (o : Nat) :
    NoQHM (wireByte66Step lenR o) :=
  noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl))
    (noQHM_append
      (noQHM_iteC _ _
        (fun oE => noQHM_wrConstSeq lenR _ oE)
        (fun oT => noQHM_cons rfl (noQHM_copyBitsFromBlob lenR 8 (oT + 1))))
      (noQHM_of_all rfl))

private theorem noQHM_sessFlatSer {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : tyFlat t = true) (π : List Bool),
      NSerNoQHM (Native.SessQuerySer.flatSer (w := w) h13 t ht π)
  | .base b, _, π => noQHM_nserBase h13 b π
  | .unit, _, π => noQHM_nserUnit π
  | .bool, _, π => noQHM_nserBool h13 π
  | .nat, _, π => noQHM_nserNat h13 π
  | .opt t, h, _ => noQHM_nserOpt h13 (noQHM_sessFlatSer h13 t h _)
  | .prod t u, h, _ =>
      noQHM_nserProd h13 (noQHM_sessFlatSer h13 t (Bool.and_eq_true_iff.1 h).1 _)
        (noQHM_sessFlatSer h13 u (Bool.and_eq_true_iff.1 h).2 _)
  | .sum t u, h, _ =>
      noQHM_nserSum h13 (noQHM_sessFlatSer h13 t (Bool.and_eq_true_iff.1 h).1 _)
        (noQHM_sessFlatSer h13 u (Bool.and_eq_true_iff.1 h).2 _)
  | .list _, h, _ => Bool.noConfusion h
  | .tbl _, h, _ => Bool.noConfusion h

theorem noQHM_wireOtccaChalSerCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : Nat) (g₀ : OTCCATag)
    (o : Nat) : NoQHM (wireOtccaChalSerCode ℓ Pt w g₀ o) := by
  unfold wireOtccaChalSerCode wireBytesVec66SerCode
  refine noQHM_append (noQHM_of_all rfl)
    (noQHM_append (noQHM_wrConstSeq _ _ _)
      (noQHM_append
        (noQHM_append (noQHM_navCode _)
          (noQHM_append (noQHM_of_all rfl) (noQHM_loopC _ _ (noQHM_wireByte66Step _))))
        (noQHM_append ?_ (noQHM_of_all rfl))))
  cases g₀
  · exact noQHM_sessFlatSer regQ_ge13 _ rfl _ _
  · exact noQHM_sessFlatSer regQ_ge13 _ rfl _ _

private theorem noQHM_navCodeK (π : List Bool) : NoQHM (navCodeK π) := by
  unfold navCodeK
  refine noQHM_cons rfl ?_
  induction π with
  | nil => exact noQHM_nil
  | cons b tl ih =>
      simp only [List.flatMap_cons]
      refine noQHM_append ?_ ih
      cases b <;> exact noQHM_of_all rfl

private theorem noQHM_wrConstK (w : Nat) (lenR : Fin numRegs) (b : Bool) (o : Nat) :
    NoQHM (wrConstK w lenR b o) := by
  unfold wrConstK; cases b <;> exact noQHM_of_all rfl

private theorem noQHM_wrConstSeqK (w : Nat) (lenR : Fin numRegs) :
    ∀ (pre : List Bool) (o : Nat), NoQHM (wrConstSeqK w lenR pre o)
  | [], _ => noQHM_nil
  | b :: tl, o => noQHM_append (noQHM_wrConstK w lenR b o) (noQHM_wrConstSeqK w lenR tl (o + 20))

private theorem noQHM_kserPrefixed {lvl w : Nat} {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    {A : KSerI lvl w enc lenR t π} (hA : ∀ o, NoQHM (A.code o)) (o : Nat) :
    NoQHM ((kserPrefixed h13 pre A).code o) :=
  noQHM_append (noQHM_wrConstSeqK w lenR pre o) (hA _)

private theorem noQHM_kFlatSer {w : Nat} {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : tyFlat t = true) (π : List Bool) (o : Nat),
      NoQHM ((kFlatSer (w := w) (enc := enc) h13 t ht π).code o)
  | .base _, _, π, _ => noQHM_append (noQHM_navCodeK π) (noQHM_cons rfl (noQHM_of_all rfl))
  | .unit, _, _, _ => noQHM_nil
  | .bool, _, π, _ => noQHM_append (noQHM_navCodeK π) (noQHM_cons rfl (noQHM_of_all rfl))
  | .nat, _, π, _ => noQHM_append (noQHM_navCodeK π) (noQHM_cons rfl (noQHM_of_all rfl))
  | .opt t, h, π, _ =>
      noQHM_append (noQHM_navCodeK π)
        (noQHM_cons rfl
          (noQHM_iteC _ _
            (fun _ => noQHM_append (noQHM_wrConstK w lenR true _) (noQHM_kFlatSer h13 t h _ _))
            (fun _ => noQHM_wrConstK w lenR false _)))
  | .prod t u, h, _, _ =>
      noQHM_append (noQHM_kFlatSer h13 t (Bool.and_eq_true_iff.mp h).1 _ _)
        (noQHM_kFlatSer h13 u (Bool.and_eq_true_iff.mp h).2 _ _)
  | .sum t u, h, π, _ =>
      noQHM_append (noQHM_navCodeK π)
        (noQHM_cons rfl
          (noQHM_append (noQHM_of_all rfl)
            (noQHM_iteC _ _
              (fun _ => noQHM_append (noQHM_wrConstK w lenR true _)
                (noQHM_kFlatSer h13 u (Bool.and_eq_true_iff.mp h).2 _ _))
              (fun _ => noQHM_append (noQHM_wrConstK w lenR false _)
                (noQHM_kFlatSer h13 t (Bool.and_eq_true_iff.mp h).1 _ _)))))
  | .list _, h, _, _ => nomatch h
  | .tbl _, h, _, _ => nomatch h

private theorem noQHM_kserListGen {lvlIn lvlOut w : Nat} {S : Sig}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR sR sRem : Fin numRegs}
    (hlvl : lvlIn ≤ lvlOut) (h13 : 13 ≤ lenR.val)
    (hsR_keep hsRem_keep hs_ne hsR_disj hsRem_disj hOut)
    {t : Ty S} {E : KSerI lvlIn w enc lenR t [false]} (hE : ∀ o, NoQHM (E.code o))
    (π : List Bool) (o : Nat) :
    NoQHM ((kserListGen hlvl sR sRem h13 hsR_keep hsRem_keep hs_ne hsR_disj hsRem_disj hOut E π).code o) := by
  change NoQHM (listCodeK w lenR sR sRem E π o)
  unfold listCodeK listBodyK
  exact noQHM_append (noQHM_navCodeK π)
    (noQHM_append (noQHM_of_all rfl)
      (noQHM_append
        (noQHM_loopC _ _ (fun _ =>
          noQHM_append (noQHM_wrConstK w lenR true _)
            (noQHM_append (hE _) (noQHM_of_all rfl))))
        (noQHM_append (noQHM_wrConstK w lenR false _) (noQHM_of_all rfl))))

theorem noQHM_spqrChainAddEpochDomSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (w : Nat) (pre : List Bool) :
    NSerNoQHM (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre) := by
  intro o
  dsimp only [spqrChainAddEpochDomSer, KSerI.toNSerI, KSerI.liftLvl]
  refine noQHM_append ?_ (noQHM_of_all rfl)
  refine noQHM_kserPrefixed regQ_ge13 _ (fun _ => ?_) o
  dsimp only [kserProd, KSerI.liftLvl]
  refine noQHM_append ?_ (noQHM_kFlatSer regQ_ge13 _ _ _ _)
  dsimp only [spqrChainKSer, spqrEpochLinkKSer, spqrDirKSer, kserProd, kserListOuter, kserListInner,
    KSerI.liftLvl]
  refine noQHM_append (noQHM_kFlatSer regQ_ge13 _ _ _ _)
    (noQHM_append (noQHM_kFlatSer regQ_ge13 _ _ _ _)
      (noQHM_append ?_ (noQHM_kFlatSer regQ_ge13 _ _ _ _)))
  refine noQHM_kserListGen _ _ _ _ _ _ _ _ (fun _ => ?_) _ _
  dsimp only [kserProd, kserOpt, KSerI.liftLvl]
  refine noQHM_append ?_ ?_
  all_goals
    refine noQHM_append (noQHM_navCodeK _) (noQHM_cons rfl (noQHM_iteC _ _ (fun _ => ?_) (fun _ => noQHM_wrConstK _ _ false _)))
    refine noQHM_append (noQHM_wrConstK _ _ true _) ?_
    refine noQHM_append (noQHM_kFlatSer regQ_ge13 _ _ _ _)
      (noQHM_append (noQHM_kFlatSer regQ_ge13 _ _ _ _)
        (noQHM_append ?_ (noQHM_kFlatSer regQ_ge13 _ _ _ _)))
    exact noQHM_kserListGen _ _ _ _ _ _ _ _ (fun _ => noQHM_kFlatSer regQ_ge13 _ _ _ _) _ _

private theorem codeQueryN_counts {serC guardC desC : Nat → List (RAMInstr numRegs)} (lS lG : Nat)
    (hS : ∀ o, NoQHM (serC o))
    (hG : ∀ o, countQuery (guardC o) = 0 ∧ countHalt (guardC o) = 1 ∧ countMacro (guardC o) = 0)
    (hD : ∀ o, NoQHM (desC o))
    (offs : Slots) (dst o : Nat) :
    countQuery (codeQueryN serC guardC desC lS lG offs dst o) = 1 ∧
    countHalt (codeQueryN serC guardC desC lS lG offs dst o) = 1 ∧
    countMacro (codeQueryN serC guardC desC lS lG offs dst o) = 0 ∧
    (codeQueryN serC guardC desC lS lG offs dst o).length =
      (serC (o + 4)).length + (guardC (o + 4 + lS + 1)).length +
        (desC (o + 4 + lS + 1 + lG + 4)).length + 12 := by
  have h1 : NoQHM (qSeg1 (offs.headD 0)) := noQHM_of_all rfl
  have h2 := hS (o + 4)
  have h3 := hG (o + 4 + lS + 1)
  have h4 : NoQHM qSeg3N := noQHM_of_all rfl
  have h5 := hD (o + 4 + lS + 1 + lG + 4)
  have h6 : NoQHM (storeSlot regX regD dst) := noQHM_of_all rfl
  unfold codeQueryN
  simp only [countQuery_append, countHalt_append, countMacro_append, List.length_append,
    List.length_singleton, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2,
    h4.1, h4.2.1, h4.2.2, h5.1, h5.2.1, h5.2.2, h6.1, h6.2.1, h6.2.2,
    countQuery, countHalt, countMacro]
  have hl1 : (qSeg1 (offs.headD 0)).length = 4 := rfl
  have hl4 : qSeg3N.length = 4 := rfl
  have hl6 : (storeSlot regX regD dst).length = 3 := rfl
  exact ⟨trivial, trivial, trivial, by omega⟩

private theorem codeQueryNPost_counts {serC guardC desC : Nat → List (RAMInstr numRegs)}
    {postGen : Gen} (lS lG lD : Nat)
    (hS : ∀ o, NoQHM (serC o))
    (hG : ∀ o, countQuery (guardC o) = 0 ∧ countHalt (guardC o) = 1 ∧ countMacro (guardC o) = 0)
    (hD : ∀ o, NoQHM (desC o))
    (hP : GenNoQHM postGen)
    (offs : Slots) (dst o : Nat) :
    countQuery (codeQueryNPost serC guardC desC postGen lS lG lD offs dst o) = 1 ∧
    countHalt (codeQueryNPost serC guardC desC postGen lS lG lD offs dst o) = 1 ∧
    countMacro (codeQueryNPost serC guardC desC postGen lS lG lD offs dst o) = 0 ∧
    (serC (o + 4)).length + (guardC (o + 4 + lS + 1)).length +
      (desC (o + 4 + lS + 1 + lG + 4)).length + 12 ≤
      (codeQueryNPost serC guardC desC postGen lS lG lD offs dst o).length := by
  have hq := codeQueryN_counts lS lG hS hG hD offs (dst + 1) o
  have hp := hP [dst + 1] (dst + 2) (o + (lS + lG + lD + 12))
  have hc : NoQHM (copyFin (dst + 2) dst) := noQHM_of_all rfl
  unfold codeQueryNPost
  simp only [countQuery_append, countHalt_append, countMacro_append, List.length_append,
    hq.1, hq.2.1, hq.2.2.1, hp.1, hp.2.1, hp.2.2, hc.1, hc.2.1, hc.2.2]
  exact ⟨trivial, trivial, trivial, by omega⟩

private theorem codeQueryN_qhLe {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG L_min : Nat}
    {offs : Slots} {dst o : Nat}
    (hS : ∀ o, NoQHM (serC o))
    (hG : ∀ o, countQuery (guardC o) = 0 ∧ countHalt (guardC o) = 1 ∧ countMacro (guardC o) = 0)
    (hD : ∀ o, NoQHM (desC o))
    (hLen : L_min ≤ (serC (o + 4)).length + (guardC (o + 4 + lS + 1)).length +
      (desC (o + 4 + lS + 1 + lG + 4)).length + 18) :
    let p := codeQueryN serC guardC desC lS lG offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6 := by
  have hc := codeQueryN_counts lS lG hS hG hD offs dst o
  exact ⟨by omega, by omega, hc.2.2.1, by rw [hc.1, Nat.mul_one, hc.2.2.2]; omega⟩

private theorem codeQueryNPost_qhLe {serC guardC desC : Nat → List (RAMInstr numRegs)}
    {postGen : Gen} {lS lG lD L_min : Nat} {offs : Slots} {dst o : Nat}
    (hS : ∀ o, NoQHM (serC o))
    (hG : ∀ o, countQuery (guardC o) = 0 ∧ countHalt (guardC o) = 1 ∧ countMacro (guardC o) = 0)
    (hD : ∀ o, NoQHM (desC o))
    (hP : GenNoQHM postGen)
    (hLen : L_min ≤ (serC (o + 4)).length + (guardC (o + 4 + lS + 1)).length +
      (desC (o + 4 + lS + 1 + lG + 4)).length + 18) :
    let p := codeQueryNPost serC guardC desC postGen lS lG lD offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6 := by
  have hc := codeQueryNPost_counts lS lG lD hS hG hD hP offs dst o
  exact ⟨by omega, by omega, hc.2.2.1, by rw [hc.1, Nat.mul_one]; omega⟩

private theorem pqLenGuardBlk_counts (cap o : Nat) :
    countQuery (pqLenGuardBlk cap o) = 0 ∧
    countHalt (pqLenGuardBlk cap o) = 1 ∧
    countMacro (pqLenGuardBlk cap o) = 0 := ⟨rfl, rfl, rfl⟩

theorem queryCodeQHLe_reSampQC {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {L_min : ℕ} {qc : QueryCode I} (f : SampFn I) (h : QueryCodeQHLe L_min qc) :
    QueryCodeQHLe L_min (reSampQC f qc) := h

theorem queryCodeQHLe_clampQueryCode {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {L_min : ℕ} (U : I.Tag → Bool) {qc : QueryCode I} (h : QueryCodeQHLe L_min qc) :
    QueryCodeQHLe L_min (clampQueryCode U qc) := fun g offs dst o => by
  dsimp only [clampQueryCode]
  split_ifs
  · exact h g offs dst o
  · exact ⟨Nat.zero_le _, le_rfl, rfl, by simp⟩

/-! ### Tag-bit length lower bounds for `QueryCodeQHLe` -/

private theorem encode_nat_len_ge_two (n : ℕ) : 2 ≤ (BitCodec.encode n).length := by
  change 2 ≤ (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length
  rw [List.length_append]
  simp only [List.length_cons, List.length_nil]
  omega

private theorem encode_nat_pos_len_ge_four {n : ℕ} (hn : 0 < n) :
    4 ≤ (BitCodec.encode n).length := by
  cases n with
  | zero => omega
  | succ k =>
      change 4 ≤ (((natToBits (k + 1)).flatMap fun b => [true, b]) ++ [false, false]).length
      rw [natToBits, List.flatMap_cons, List.length_append, List.length_append]
      simp only [List.length_cons, List.length_nil]
      omega

private theorem encode_nat_small_len (k : ℕ) :
    (BitCodec.encode k).length = (((natToBits k).flatMap fun b => [true, b]) ++ [false, false]).length :=
  rfl

private theorem sessOpTagBits_len_ge (o : SessOp) :
    (match o with
      | .sym _ | .grp _ | .ptEnc => 6
      | .spqr _ | .ptDec | .samplePt => 8
      | .curve _ => 10) ≤ (sessOpTagBits o).length := by
  rw [sessOpTagBits_eq]
  rcases o with o | o | o | _ | _ | o | _
  · cases o with
    | hmacSha256Op w =>
        change 6 ≤ (BitCodec.encode (0 : Nat) ++ (BitCodec.encode (0 : Nat) ++ BitCodec.encode (w : Nat))).length
        rw [List.length_append, List.length_append, encode_nat_small_len 0]
        have h0 : (((natToBits 0).flatMap fun b => [true, b]) ++ [false, false]).length = 2 := by
          simp [natToBits]
        have hw := encode_nat_len_ge_two (w : Nat)
        omega
    | sessionKeyPairGen | sessionRootCreateChain | chainStep | deriveMsgKeys
    | aes256CbcEnc | aes256CbcDec | signalMsgEncode | signalMsgVerifyMac
    | aes256EncBlock | aes256DecBlock =>
        change 6 ≤ (BitCodec.encode (0 : Nat) ++ BitCodec.encode (symOpList.idxOf _ + 1)).length
        rw [List.length_append, encode_nat_small_len 0]
        have h0 : (((natToBits 0).flatMap fun b => [true, b]) ++ [false, false]).length = 2 := by
          simp [natToBits]
        rw [h0]
        exact Nat.le_trans (by decide : 6 ≤ 2 + 4)
          (Nat.add_le_add_left (encode_nat_pos_len_ge_four (Nat.succ_pos _)) 2)
  · change 6 ≤ (BitCodec.encode (1 : Nat) ++ BitCodec.encode (grpOpList.idxOf o)).length
    rw [List.length_append, encode_nat_small_len 1]
    have h1 : (((natToBits 1).flatMap fun b => [true, b]) ++ [false, false]).length = 4 := by
      simp [natToBits]
    have h2 := encode_nat_len_ge_two (grpOpList.idxOf o)
    omega
  · change 8 ≤ (BitCodec.encode (2 : Nat) ++ BitCodec.encode (spqrOpList.idxOf o)).length
    rw [List.length_append, encode_nat_small_len 2]
    have h2 : (((natToBits 2).flatMap fun b => [true, b]) ++ [false, false]).length = 6 := by
      simp [natToBits]
    have h3 := encode_nat_len_ge_two (spqrOpList.idxOf o)
    omega
  · change 6 ≤ (BitCodec.encode (3 : Nat)).length
    rw [encode_nat_small_len 3]; simp [natToBits]
  · change 8 ≤ (BitCodec.encode (4 : Nat)).length
    rw [encode_nat_small_len 4]; simp [natToBits]
  · change 10 ≤ (BitCodec.encode (5 : Nat) ++ BitCodec.encode (curveOpList.idxOf o)).length
    rw [List.length_append, encode_nat_small_len 5]
    have h5 : (((natToBits 5).flatMap fun b => [true, b]) ++ [false, false]).length = 8 := by
      simp [natToBits]
    have h6 := encode_nat_len_ge_two (curveOpList.idxOf o)
    omega
  · change 8 ≤ (BitCodec.encode (6 : Nat)).length
    rw [encode_nat_small_len 6]; simp [natToBits]

private theorem sLayPtPlainLen_ge_one {ℓ : ℕ} {Pt : Type} (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) :
    1 ≤ sLayPtPlainLen t := by
  cases t with
  | base b => cases b <;> dsimp only [sLayPtPlainLen, aSortDesLen] <;> omega
  | unit | bool | nat | opt _ | prod _ _ | sum _ _ | list _ =>
      dsimp only [sLayPtPlainLen]; omega
  | tbl _ => exact h.elim

private theorem sLayPtCapLen_ge_one {ℓ : ℕ} {Pt : Type} (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) :
    1 ≤ sLayPtCapLen t := by
  cases t with
  | base b => cases b <;> dsimp only [sLayPtCapLen, aSortDesLen] <;> omega
  | unit | bool | nat | opt _ | prod _ _ | sum _ _ | list _ =>
      dsimp only [sLayPtCapLen]; omega
  | tbl _ => exact h.elim

private theorem noQHM_sessDomSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) (pre : List Bool)
    (o : SessOp) (ho : sessOpFlat o = true) :
    NSerNoQHM (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre o ho) :=
  noQHM_nserPrefixed regQ_ge13 _ (noQHM_sessFlatSer regQ_ge13 _ _ _)

private theorem fsCovPrimCode_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw0 : 0 < w) (n : ℕ) (pre : List Bool)
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true })
    (offs : Slots) (dst pc0 : Nat) :
    let e := fsCovPrimCode ℓ Pt w hw0 n pre o
    let p := e.1 offs dst pc0
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      (176 + 12 * pre.length) * countQuery p ≤ p.length + 6 := by
  rcases o with ⟨p | (⟨⟩ | symOp), ho⟩
  · exact nomatch ho
  · dsimp only [fsCovPrimCode]
    refine codeQueryN_qhLe
      (fun o' => noQHM_nwSerCode (noQHM_sessDomSer (ℓ := ℓ) (Pt := Pt) w pre .ptEnc rfl) regX o')
      (pqLenGuardBlk_counts _)
      (noQHM_sLayPtDesCode (ℓ := ℓ) (Pt := Pt) hw0 _ _) ?_
    have htag := sessOpTagBits_len_ge .ptEnc
    dsimp only at htag
    rw [nwSerCode_length, pqLenGuardBlk_length, sLayPtDesCode_length]
    erw [sessDomSer_len_eq' w pre .ptEnc rfl, sLayPtDesLen_eq hw0]
    rw [List.length_append]
    dsimp only [sessDomTy, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen]
    omega
  · dsimp only [fsCovPrimCode]
    refine codeQueryN_qhLe
      (fun o' => noQHM_nwSerCode (noQHM_sessDomSer (ℓ := ℓ) (Pt := Pt) w pre (.sym symOp) rfl) regX o')
      (pqLenGuardBlk_counts _)
      (noQHM_sLayPtDesCode (ℓ := ℓ) (Pt := Pt) hw0 _ _) ?_
    have htag := sessOpTagBits_len_ge (.sym symOp)
    dsimp only at htag
    rw [nwSerCode_length, pqLenGuardBlk_length, sLayPtDesCode_length]
    erw [sessDomSer_len_eq' w pre (.sym symOp) rfl, sLayPtDesLen_eq hw0]
    rw [List.length_append]
    cases symOp <;>
      (dsimp only [sessDomTy, ReductionDsl.AtomicSymOp.dom, ReductionDsl.AtomicSymOp.cod,
        sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, ReductionDsl.BV256, ReductionDsl.BV128,
        ReductionDsl.B, ReductionDsl.U8, ReductionDsl.U32, ReductionDsl.PK, ReductionDsl.IdKey,
        ReductionDsl.PlainT, ReductionDsl.derivedMsgKeysT, ReductionDsl.signalHdrT]
       omega)

private theorem prefixedFlat_codeQueryN_qhLe {ℓ w cap L_min : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) {pre : List Bool} {t u : Ty (atomicSig ℓ Pt)} (ht : tyFlat t = true) (hu : u.NoTbl)
    {lS : ℕ} (hLen : L_min ≤ (5 + (12 * pre.length + flatSerLen t []) + 5) + 5 +
      (8 + sLayPtPlainLen u + 1) + 18) (offs : Slots) (dst o : Nat) :
    let S0 := prefixedFlatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 pre t ht
    let p := codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
      (sLayPtDesCode (ℓ := ℓ) (Pt := Pt) w hw u hu) lS 5 offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6 := by
  refine codeQueryN_qhLe
    (fun o' => noQHM_nwSerCode
      (noQHM_nserPrefixed regQ_ge13 _ (noQHM_sessFlatSer regQ_ge13 _ _ _)) regX o')
    (pqLenGuardBlk_counts cap) (noQHM_sLayPtDesCode (ℓ := ℓ) (Pt := Pt) hw u hu) ?_
  rw [nwSerCode_length, pqLenGuardBlk_length, sLayPtDesCode_length]
  erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq hw]
  exact hLen

private theorem prefixedFlat_codeQueryNCap_qhLe {ℓ w cap capNat L_min : ℕ} {Pt : Type} [BitCodec Pt]
    [Zero Pt] (hw : 0 < w) {pre : List Bool} {t u : Ty (atomicSig ℓ Pt)} (ht : tyFlat t = true)
    (hu : u.NoTbl) {lS : ℕ}
    (hLen : L_min ≤ (5 + (12 * pre.length + flatSerLen t []) + 5) + 5 +
      (8 + sLayPtCapLen u + 1) + 18) (offs : Slots) (dst o : Nat) :
    let S0 := prefixedFlatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 pre t ht
    let p := codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
      (sLayPtDesCodeCap (ℓ := ℓ) (Pt := Pt) w hw capNat u hu) lS 5 offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6 := by
  refine codeQueryN_qhLe
    (fun o' => noQHM_nwSerCode
      (noQHM_nserPrefixed regQ_ge13 _ (noQHM_sessFlatSer regQ_ge13 _ _ _)) regX o')
    (pqLenGuardBlk_counts cap) (noQHM_sLayPtDesCodeCap (ℓ := ℓ) (Pt := Pt) hw u hu) ?_
  rw [nwSerCode_length, pqLenGuardBlk_length, sLayPtDesCodeCap_length]
  erw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq hw]
  exact hLen

private theorem prefixedFlat_codeQueryNPostCap_qhLe {ℓ w cap capNat L_min : ℕ} {Pt : Type}
    [BitCodec Pt] [Zero Pt] (hw : 0 < w) {pre : List Bool} {t u : Ty (atomicSig ℓ Pt)}
    (ht : tyFlat t = true) (hu : u.NoTbl) {O : Ops (atomicSig ℓ Pt)} {E : ExtCode O}
    (hE : ExtNoQHM E) {Γ : List (Ty (atomicSig ℓ Pt))} {v : Ty (atomicSig ℓ Pt)}
    (postE : Expr O Γ v) {lS lD : ℕ}
    (hLen : L_min ≤ (5 + (12 * pre.length + flatSerLen t []) + 5) + 5 +
      (8 + sLayPtCapLen u + 1) + 18) (offs : Slots) (dst o : Nat) :
    let S0 := prefixedFlatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 pre t ht
    let p := codeQueryNPost (nwSerCode S0 regX) (pqLenGuardBlk cap)
      (sLayPtDesCodeCap (ℓ := ℓ) (Pt := Pt) w hw capNat u hu) (compileExpr w E postE)
      lS 5 lD offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6 := by
  refine codeQueryNPost_qhLe
    (fun o' => noQHM_nwSerCode
      (noQHM_nserPrefixed regQ_ge13 _ (noQHM_sessFlatSer regQ_ge13 _ _ _)) regX o')
    (pqLenGuardBlk_counts cap) (noQHM_sLayPtDesCodeCap (ℓ := ℓ) (Pt := Pt) hw u hu)
    (compileExpr_noQHM w hE postE) ?_
  rw [nwSerCode_length, pqLenGuardBlk_length, sLayPtDesCodeCap_length]
  erw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq hw]
  exact hLen

/-- `fsaeadPubQC` satisfies `QueryCodeQHLe 141`. -/
theorem fsaeadPubQC_qhLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n q : ℕ) :
    QueryCodeQHLe 141 (fsaeadPubQC ℓ Pt C encT w hw n q) := by
  intro g offs dst o
  rcases g with (o₁ | (s | g₀)) | _
  · have h := fsCovPrimCode_qhLe (ℓ := ℓ) (Pt := Pt) hw n [false] o₁ offs dst o
    exact ⟨h.1, h.2.1, h.2.2.1, (Nat.mul_le_mul_right _ (by decide : 141 ≤ 176 + 12 * 1)).trans h.2.2.2⟩
  · exact nomatch s.2
  · cases g₀ <;>
      (dsimp only [fsaeadPubQC, fsaeadPubChalSer]
       exact prefixedFlat_codeQueryNCap_qhLe (ℓ := ℓ) (Pt := Pt) hw _ _ (by
        dsimp only [fsaeadChalPrefix, sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o)
  · dsimp only [fsaeadPubQC]; exact ⟨Nat.zero_le _, le_rfl, rfl, by simp [countQuery]⟩

/-- `slotOtccaQC` satisfies `QueryCodeQHLe 171`. -/
theorem slotOtccaQC_qhLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    QueryCodeQHLe 171 (slotOtccaQC ℓ Pt C encT w hw n) := by
  intro g offs dst o
  rcases g with (o₁ | (s | g₀)) | _
  · have h := fsCovPrimCode_qhLe (ℓ := ℓ) (Pt := Pt) hw n [false] o₁ offs dst o
    exact ⟨h.1, h.2.1, h.2.2.1, (Nat.mul_le_mul_right _ (by decide : 171 ≤ 176 + 12 * 1)).trans h.2.2.2⟩
  · exact nomatch s.2
  · cases g₀ <;>
      (dsimp only [slotOtccaQC, slotOtccaChalSer]
       exact prefixedFlat_codeQueryN_qhLe (ℓ := ℓ) (Pt := Pt) hw _ _ (by
        dsimp only [otccaChalPrefix, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o)
  · dsimp only [slotOtccaQC]; exact ⟨Nat.zero_le _, le_rfl, rfl, by simp [countQuery]⟩

/-- `saltPrfQC` satisfies `QueryCodeQHLe 148`. -/
theorem saltPrfQC_qhLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    QueryCodeQHLe 148 (saltPrfQC ℓ Pt C encT w hw n) := by
  intro g offs dst o
  rcases g with (o₁ | (s | g₀)) | _
  · have h := fsCovPrimCode_qhLe (ℓ := ℓ) (Pt := Pt) hw n [false] o₁ offs dst o
    exact ⟨h.1, h.2.1, h.2.2.1, (Nat.mul_le_mul_right _ (by decide : 148 ≤ 176 + 12 * 1)).trans h.2.2.2⟩
  · exact nomatch s.2
  · cases g₀
    dsimp only [saltPrfQC, saltPrfChalSer]
    exact prefixedFlat_codeQueryN_qhLe (ℓ := ℓ) (Pt := Pt) hw _ _ (by
      dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o
  · dsimp only [saltPrfQC]; exact ⟨Nat.zero_le _, le_rfl, rfl, by simp [countQuery]⟩

/-- `wireOtccaQC` satisfies `QueryCodeQHLe 188`. -/
theorem wireOtccaQC_qhLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    QueryCodeQHLe 188 (wireOtccaQC ℓ Pt C encT w hw n) := by
  intro g offs dst o
  rcases g with (o₁ | (s | g₀)) | _
  · have h := fsCovPrimCode_qhLe (ℓ := ℓ) (Pt := Pt) hw n [false] o₁ offs dst o
    exact ⟨h.1, h.2.1, h.2.2.1, (Nat.mul_le_mul_right _ (by decide : 188 ≤ 176 + 12 * 1)).trans h.2.2.2⟩
  · exact nomatch s.2
  · dsimp only [wireOtccaQC]
    refine codeQueryN_qhLe
      (noQHM_wireOtccaChalSerCode ℓ Pt w g₀)
      (pqLenGuardBlk_counts _)
      (noQHM_sLayPtDesCode (ℓ := ℓ) (Pt := Pt) hw _ _) ?_
    cases g₀ <;>
      (rw [wireOtccaChalSerCode_length, pqLenGuardBlk_length, sLayPtDesCode_length]
       dsimp only [wireOtccaChalSerLen]
       omega)
  · dsimp only [wireOtccaQC]; exact ⟨Nat.zero_le _, le_rfl, rfl, by simp [countQuery]⟩

/-- `fsCoinQC` satisfies `QueryCodeQHLe 176`. -/
theorem fsCoinQC_qhLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    QueryCodeQHLe 176 (fsCoinQC ℓ Pt C encT w hw n) := by
  intro g offs dst o
  rcases g with (o₁ | (s | g₀)) | _
  · exact fsCovPrimCode_qhLe (ℓ := ℓ) (Pt := Pt) hw n [] o₁ offs dst o
  · exact nomatch s.2
  · exact nomatch g₀
  · dsimp only [fsCoinQC]; exact ⟨Nat.zero_le _, le_rfl, rfl, by simp [countQuery]⟩

/-- `spkPureRestQueryCode` satisfies `QueryCodeQHLe 116` (and `QueryCodeQH1`). -/
theorem spkPureRestQueryCode_qhLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (cap : ℕ) :
    QueryCodeQHLe 116 (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 cap) := by
  intro g offs dst o
  rcases g with ((_ | _ | ⟨⟩) | _)
  · dsimp only [spkPureRestQueryCode]; exact ⟨Nat.zero_le _, le_rfl, rfl, by simp [countQuery]⟩
  · dsimp only [spkPureRestQueryCode]; exact ⟨Nat.zero_le _, le_rfl, rfl, by simp [countQuery]⟩
  · dsimp only [spkPureRestQueryCode, extractPtPrfChalSer]
    exact prefixedFlat_codeQueryN_qhLe (ℓ := ℓ) (Pt := Pt) hw0 _ _ (by
      dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, List.length]; omega)
      offs dst o
  · dsimp only [spkPureRestQueryCode]; exact ⟨Nat.zero_le _, le_rfl, rfl, by simp [countQuery]⟩

private theorem mkCapTagEntry_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ιT : Type} {T : OracleSpec ιT} [BitCodec T.Domain]
    {J : Iface (atomicSig ℓ Pt) (unifSpec + T)} {B : WireBij T J} (hw0 : 0 < w)
    {g : J.Tag} {cap : ℕ} {S0 : NSerI w (aEnc ℓ Pt) regQ (J.dom g) []}
    (hS0 : NSerNoQHM S0) {hcod : (J.cod g).NoTbl} {L_min : ℕ}
    (hLen : L_min ≤ (5 + S0.len + 5) + 5 + (8 + sLayPtPlainLen (J.cod g) + 1) + 12 + 6)
    (offs : Slots) (dst o : Nat) :
    let e := mkCapTagEntry B w hw0 cap S0 hcod
    let p := e.1 offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6 := by
  dsimp only [mkCapTagEntry]
  refine codeQueryN_qhLe (fun o' => noQHM_nwSerCode hS0 regX o')
    (pqLenGuardBlk_counts cap) (noQHM_sLayPtDesCode (ℓ := ℓ) (Pt := Pt) hw0 _ hcod) ?_
  rw [nwSerCode_length, pqLenGuardBlk_length, sLayPtDesCode_length, sLayPtDesLen_eq hw0]
  omega

private theorem sessOp_mkCap_len_ge {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (pre : List Bool) (o : SessOp) (ho : sessOpFlat o = true)
    (t : Ty (atomicSig ℓ Pt)) :
    114 + 12 * pre.length ≤
      (5 + (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre o ho).len + 5) + 5 +
        (8 + sLayPtPlainLen t + 1) + 12 + 6 := by
  rw [sessDomSer_len_eq' w pre o ho, List.length_append]
  have htag := sessOpTagBits_len_ge o
  rcases o with _ | _ | _ | _ | _ | _ | _ <;> dsimp only at htag <;> omega

/-- `sessCoinBaseQueryCodeTight` satisfies `QueryCodeQHLe 114`. -/
theorem sessCoinBaseQueryCodeTight_qhLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryCodeQHLe 114 (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) := by
  intro g offs dst o
  rcases g with ⟨((((p | (⟨⟩ | oSym)) | oGrp) | (⟨⟩ | oCur)) | oSpqr), h⟩ |
    (⟨_ | _ | (_ | _ | _ | _), h⟩ | g₀)
  · exact nomatch h
  · dsimp only [sessCoinBaseQueryCodeTight]
    exact mkCapTagEntry_qhLe hw0 (noQHM_sessDomSer w [] .ptEnc rfl) (sessOp_mkCap_len_ge [] .ptEnc rfl _) offs dst o
  · dsimp only [sessCoinBaseQueryCodeTight]
    exact mkCapTagEntry_qhLe hw0 (noQHM_sessDomSer w [] (.sym oSym) rfl) (sessOp_mkCap_len_ge [] (.sym oSym) rfl _) offs dst o
  · dsimp only [sessCoinBaseQueryCodeTight]
    exact mkCapTagEntry_qhLe hw0 (noQHM_sessDomSer w [] (.grp oGrp) rfl) (sessOp_mkCap_len_ge [] (.grp oGrp) rfl _) offs dst o
  · dsimp only [sessCoinBaseQueryCodeTight]
    exact mkCapTagEntry_qhLe hw0 (noQHM_sessDomSer w [] .ptDec rfl) (sessOp_mkCap_len_ge [] .ptDec rfl _) offs dst o
  · cases oCur with
    | decEncCheck =>
        dsimp only [sessCoinBaseQueryCodeTight]
        exact mkCapTagEntry_qhLe hw0 (noQHM_sessDomSer w [] (.curve .decEncCheck) rfl)
          (sessOp_mkCap_len_ge [] (.curve .decEncCheck) rfl _) offs dst o
    | checkRatchetKeyOnCurve =>
        dsimp only [sessCoinBaseQueryCodeTight]
        exact mkCapTagEntry_qhLe hw0 (noQHM_sessDomSer w [] (.curve .checkRatchetKeyOnCurve) rfl)
          (sessOp_mkCap_len_ge [] (.curve .checkRatchetKeyOnCurve) rfl _) offs dst o
  · dsimp only [sessCoinBaseQueryCodeTight]
    split_ifs with ho
    · exact mkCapTagEntry_qhLe hw0 (noQHM_sessDomSer w [] (.spqr oSpqr) ho) (sessOp_mkCap_len_ge [] (.spqr oSpqr) ho _) offs dst o
    · cases oSpqr <;> try exact absurd rfl ho
      refine mkCapTagEntry_qhLe hw0 (noQHM_spqrChainAddEpochDomSer w []) ?_ offs dst o
      rw [spqrChainAddEpochDomSer_len_eq]; omega
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · dsimp only [sessCoinBaseQueryCodeTight]
    exact mkCapTagEntry_qhLe hw0 (noQHM_sessDomSer w [] .samplePt rfl) (sessOp_mkCap_len_ge [] .samplePt rfl _) offs dst o
  · exact nomatch g₀

/-- `sessBasePtPrfQueryCodeTight` satisfies `QueryCodeQHLe 116`. -/
theorem sessBasePtPrfQueryCodeTight_qhLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryCodeQHLe 116 (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) := by
  intro g offs dst o
  have h116 : 116 ≤ 114 + 12 * ([false] : List Bool).length := by decide
  rcases g with ⟨((((p | (⟨⟩ | oSym)) | oGrp) | (⟨⟩ | oCur)) | oSpqr), h⟩ |
    (⟨_ | _ | (_ | _ | _ | _), h⟩ | ⟨⟩)
  · exact nomatch h
  · dsimp only [sessBasePtPrfQueryCodeTight]
    exact mkCapTagEntry_qhLe hw0 (noQHM_sessDomSer w [false] .ptEnc rfl) (h116.trans (sessOp_mkCap_len_ge [false] .ptEnc rfl _)) offs dst o
  · dsimp only [sessBasePtPrfQueryCodeTight]
    exact mkCapTagEntry_qhLe hw0 (noQHM_sessDomSer w [false] (.sym oSym) rfl) (h116.trans (sessOp_mkCap_len_ge [false] (.sym oSym) rfl _)) offs dst o
  · dsimp only [sessBasePtPrfQueryCodeTight]
    exact mkCapTagEntry_qhLe hw0 (noQHM_sessDomSer w [false] (.grp oGrp) rfl) (h116.trans (sessOp_mkCap_len_ge [false] (.grp oGrp) rfl _)) offs dst o
  · dsimp only [sessBasePtPrfQueryCodeTight]
    exact mkCapTagEntry_qhLe hw0 (noQHM_sessDomSer w [false] .ptDec rfl) (h116.trans (sessOp_mkCap_len_ge [false] .ptDec rfl _)) offs dst o
  · cases oCur with
    | decEncCheck =>
        dsimp only [sessBasePtPrfQueryCodeTight]
        exact mkCapTagEntry_qhLe hw0 (noQHM_sessDomSer w [false] (.curve .decEncCheck) rfl)
          (h116.trans (sessOp_mkCap_len_ge [false] (.curve .decEncCheck) rfl _)) offs dst o
    | checkRatchetKeyOnCurve =>
        dsimp only [sessBasePtPrfQueryCodeTight]
        exact mkCapTagEntry_qhLe hw0 (noQHM_sessDomSer w [false] (.curve .checkRatchetKeyOnCurve) rfl)
          (h116.trans (sessOp_mkCap_len_ge [false] (.curve .checkRatchetKeyOnCurve) rfl _)) offs dst o
  · dsimp only [sessBasePtPrfQueryCodeTight]
    split_ifs with ho
    · exact mkCapTagEntry_qhLe hw0 (noQHM_sessDomSer w [false] (.spqr oSpqr) ho) (h116.trans (sessOp_mkCap_len_ge [false] (.spqr oSpqr) ho _)) offs dst o
    · cases oSpqr <;> try exact absurd rfl ho
      refine mkCapTagEntry_qhLe hw0 (noQHM_spqrChainAddEpochDomSer w [false]) ?_ offs dst o
      rw [spqrChainAddEpochDomSer_len_eq]; omega
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · dsimp only [sessBasePtPrfQueryCodeTight]
    exact mkCapTagEntry_qhLe hw0 (noQHM_sessDomSer w [false] .samplePt rfl) (h116.trans (sessOp_mkCap_len_ge [false] .samplePt rfl _)) offs dst o
  · dsimp only [sessBasePtPrfQueryCodeTight]
    refine mkCapTagEntry_qhLe hw0
      (noQHM_nserPrefixed regQ_ge13 _ (noQHM_sessFlatSer regQ_ge13 _ _ _)) ?_ offs dst o
    dsimp only [extractPtPrfChalSer]
    erw [prefixedFlatSer_len_eq]
    dsimp only [LiftCompileSessPt.sessPtIface, LiftCompileSessPt.sessBaseIface, withOpQ,
      extractPtPrfBaseIface, Sum.elim, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen,
      navStepsLen, List.length]
    omega

private theorem mkSessPrimTagCode_qhLe {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hI : WireBij W I} (hw0 : 0 < w)
    {g : (Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag}
    {S0 : NSerI w (aEnc ℓ Pt) regQ
      ((Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) []}
    (hS0 : NSerNoQHM S0)
    {hcod : ((Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).NoTbl}
    {L_min : ℕ}
    (hLen : L_min ≤ (5 + S0.len + 5) + 5 +
      (8 + sLayPtPlainLen ((Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) + 1) + 12 + 6)
    (offs : Slots) (dst o : Nat) :
    let e := mkSessPrimTagCode hI w hw0 cap S0 hcod
    let p := e.1 offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6 := by
  dsimp only [mkSessPrimTagCode]
  refine codeQueryN_qhLe (fun o' => noQHM_nwSerCode hS0 regX o')
    (pqLenGuardBlk_counts cap) (noQHM_sLayPtDesCode (ℓ := ℓ) (Pt := Pt) hw0 _ hcod) ?_
  rw [nwSerCode_length, pqLenGuardBlk_length, sLayPtDesCode_length, sLayPtDesLen_eq hw0]
  exact hLen

private theorem mkSessPrimTagCodePt_qhLe {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hI : WireBij W I} (hw0 : 0 < w)
    {g : (Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag}
    {S0 : NSerI w (aEnc ℓ Pt) regQ
      ((Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) []}
    (hS0 : NSerNoQHM S0)
    {hcod : ((Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).NoTbl}
    {L_min : ℕ}
    (hLen : L_min ≤ (5 + S0.len + 5) + 5 +
      (8 + sLayPtPlainLen ((Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) + 1) + 12 + 6)
    (offs : Slots) (dst o : Nat) :
    let e := mkSessPrimTagCodePt hI w hw0 cap S0 hcod
    let p := e.1 offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6 := by
  dsimp only [mkSessPrimTagCodePt]
  refine codeQueryN_qhLe (fun o' => noQHM_nwSerCode hS0 regX o')
    (pqLenGuardBlk_counts cap) (noQHM_sLayPtDesCode (ℓ := ℓ) (Pt := Pt) hw0 _ hcod) ?_
  rw [nwSerCode_length, pqLenGuardBlk_length, sLayPtDesCode_length, sLayPtDesLen_eq hw0]
  exact hLen

theorem mkSessQueryCodeOfChal_qhLe {ℓ w capPrim L_min : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (hL : L_min ≤ 126) {chalQC : QueryCode I} (hChal : QueryCodeQHLe L_min chalQC) :
    QueryCodeQHLe L_min (mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI w hw0 capPrim chalQC) := by
  intro g offs dst o
  rcases g with ⟨((((p | (⟨⟩ | oSym)) | oGrp) | (⟨⟩ | oCur)) | oSpqr), h⟩ |
    (⟨_ | _ | (_ | _ | _ | _), h⟩ | g₀)
  · exact nomatch h
  · dsimp only [mkSessQueryCodeOfChal]
    exact mkSessPrimTagCode_qhLe hw0 (noQHM_sessDomSer w [false] .ptEnc rfl) (hL.trans (sessOp_mkCap_len_ge [false] .ptEnc rfl _)) offs dst o
  · dsimp only [mkSessQueryCodeOfChal]
    exact mkSessPrimTagCode_qhLe hw0 (noQHM_sessDomSer w [false] (.sym oSym) rfl) (hL.trans (sessOp_mkCap_len_ge [false] (.sym oSym) rfl _)) offs dst o
  · dsimp only [mkSessQueryCodeOfChal]
    exact mkSessPrimTagCode_qhLe hw0 (noQHM_sessDomSer w [false] (.grp oGrp) rfl) (hL.trans (sessOp_mkCap_len_ge [false] (.grp oGrp) rfl _)) offs dst o
  · dsimp only [mkSessQueryCodeOfChal]
    exact mkSessPrimTagCode_qhLe hw0 (noQHM_sessDomSer w [false] .ptDec rfl) (hL.trans (sessOp_mkCap_len_ge [false] .ptDec rfl _)) offs dst o
  · cases oCur with
    | decEncCheck =>
        dsimp only [mkSessQueryCodeOfChal]
        exact mkSessPrimTagCode_qhLe hw0 (noQHM_sessDomSer w [false] (.curve .decEncCheck) rfl)
          (hL.trans (sessOp_mkCap_len_ge [false] (.curve .decEncCheck) rfl _)) offs dst o
    | checkRatchetKeyOnCurve =>
        dsimp only [mkSessQueryCodeOfChal]
        exact mkSessPrimTagCode_qhLe hw0 (noQHM_sessDomSer w [false] (.curve .checkRatchetKeyOnCurve) rfl)
          (hL.trans (sessOp_mkCap_len_ge [false] (.curve .checkRatchetKeyOnCurve) rfl _)) offs dst o
  · dsimp only [mkSessQueryCodeOfChal]
    split_ifs with ho
    · exact mkSessPrimTagCode_qhLe hw0 (noQHM_sessDomSer w [false] (.spqr oSpqr) ho) (hL.trans (sessOp_mkCap_len_ge [false] (.spqr oSpqr) ho _)) offs dst o
    · exact ⟨Nat.zero_le _, le_rfl, rfl, by simp [countQuery]⟩
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · dsimp only [mkSessQueryCodeOfChal]
    exact mkSessPrimTagCode_qhLe hw0 (noQHM_sessDomSer w [false] .samplePt rfl) (hL.trans (sessOp_mkCap_len_ge [false] .samplePt rfl _)) offs dst o
  · exact hChal g₀ offs dst o

theorem mkSessQueryCodeAll_qhLe {ℓ w capPrim L_min : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (hL : L_min ≤ 126) {chalQC : QueryCode I} (hChal : QueryCodeQHLe L_min chalQC) :
    QueryCodeQHLe L_min (mkSessQueryCodeAll (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI w hw0 capPrim chalQC) := by
  intro g offs dst o
  rcases g with ⟨((((p | (⟨⟩ | oSym)) | oGrp) | (⟨⟩ | oCur)) | oSpqr), h⟩ |
    (⟨_ | _ | (_ | _ | _ | _), h⟩ | g₀)
  · exact nomatch h
  · dsimp only [mkSessQueryCodeAll]
    exact mkSessPrimTagCodePt_qhLe hw0 (noQHM_sessDomSer w [false] .ptEnc rfl) (hL.trans (sessOp_mkCap_len_ge [false] .ptEnc rfl _)) offs dst o
  · dsimp only [mkSessQueryCodeAll]
    exact mkSessPrimTagCodePt_qhLe hw0 (noQHM_sessDomSer w [false] (.sym oSym) rfl) (hL.trans (sessOp_mkCap_len_ge [false] (.sym oSym) rfl _)) offs dst o
  · dsimp only [mkSessQueryCodeAll]
    exact mkSessPrimTagCodePt_qhLe hw0 (noQHM_sessDomSer w [false] (.grp oGrp) rfl) (hL.trans (sessOp_mkCap_len_ge [false] (.grp oGrp) rfl _)) offs dst o
  · dsimp only [mkSessQueryCodeAll]
    exact mkSessPrimTagCodePt_qhLe hw0 (noQHM_sessDomSer w [false] .ptDec rfl) (hL.trans (sessOp_mkCap_len_ge [false] .ptDec rfl _)) offs dst o
  · cases oCur with
    | decEncCheck =>
        dsimp only [mkSessQueryCodeAll]
        exact mkSessPrimTagCodePt_qhLe hw0 (noQHM_sessDomSer w [false] (.curve .decEncCheck) rfl)
          (hL.trans (sessOp_mkCap_len_ge [false] (.curve .decEncCheck) rfl _)) offs dst o
    | checkRatchetKeyOnCurve =>
        dsimp only [mkSessQueryCodeAll]
        exact mkSessPrimTagCodePt_qhLe hw0 (noQHM_sessDomSer w [false] (.curve .checkRatchetKeyOnCurve) rfl)
          (hL.trans (sessOp_mkCap_len_ge [false] (.curve .checkRatchetKeyOnCurve) rfl _)) offs dst o
  · dsimp only [mkSessQueryCodeAll]
    split_ifs with ho
    · exact mkSessPrimTagCodePt_qhLe hw0 (noQHM_sessDomSer w [false] (.spqr oSpqr) ho) (hL.trans (sessOp_mkCap_len_ge [false] (.spqr oSpqr) ho _)) offs dst o
    · cases oSpqr <;> try exact absurd rfl ho
      refine mkSessPrimTagCodePt_qhLe hw0 (noQHM_spqrChainAddEpochDomSer w [false]) ?_ offs dst o
      rw [spqrChainAddEpochDomSer_len_eq]; omega
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · dsimp only [mkSessQueryCodeAll]
    exact mkSessPrimTagCodePt_qhLe hw0 (noQHM_sessDomSer w [false] .samplePt rfl) (hL.trans (sessOp_mkCap_len_ge [false] .samplePt rfl _)) offs dst o
  · exact hChal g₀ offs dst o

theorem mkSessQueryCodeOfChal_cap_qhLe {ℓ w capPrim L_min : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (hL : L_min ≤ 126) {chalQC : QueryCode I} (hChal : QueryCodeQHLe L_min chalQC) :
    QueryCodeQHLe L_min (mkSessQueryCodeOfChal_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI w hw0 capPrim chalQC) := by
  intro g offs dst o
  dsimp only [mkSessQueryCodeOfChal_cap]
  exact mkSessQueryCodeOfChal_qhLe hI hw0 hL hChal g offs dst o

theorem mkSessQueryCodeAll_cap_qhLe {ℓ w capPrim L_min : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (hL : L_min ≤ 126) {chalQC : QueryCode I} (hChal : QueryCodeQHLe L_min chalQC) :
    QueryCodeQHLe L_min (mkSessQueryCodeAll_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI w hw0 capPrim chalQC) := by
  intro g offs dst o
  dsimp only [mkSessQueryCodeAll_cap]
  exact mkSessQueryCodeAll_qhLe hI hw0 hL hChal g offs dst o

theorem mkSessQueryCodeOfChal_opCap_qhLe {ℓ w L_min : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (hL : L_min ≤ 126) {chalQC : QueryCode I}
    (hChal : QueryCodeQHLe L_min chalQC) :
    QueryCodeQHLe L_min (mkSessQueryCodeOfChal_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI w hw0 capOp chalQC) := by
  intro g offs dst o
  dsimp only [mkSessQueryCodeOfChal_opCap]
  exact mkSessQueryCodeOfChal_cap_qhLe hI hw0 hL hChal g offs dst o

theorem mkSessQueryCodeAll_opCap_qhLe {ℓ w L_min : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (hL : L_min ≤ 126) {chalQC : QueryCode I}
    (hChal : QueryCodeQHLe L_min chalQC) :
    QueryCodeQHLe L_min (mkSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI w hw0 capOp chalQC) := by
  intro g offs dst o
  dsimp only [mkSessQueryCodeAll_opCap]
  exact mkSessQueryCodeAll_cap_qhLe hI hw0 hL hChal g offs dst o

theorem f8ChalQC_at_qhLe (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (capTag : ReductionDsl.SMTag → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat) := by
  intro g₀ offs dst o
  cases g₀ with
  | cr =>
      dsimp only [f8ChalQC_at, fig8SmChalSer]
      exact prefixedFlat_codeQueryNPostCap_qhLe (ℓ := ℓ) (Pt := Pt) hw0 _ _
        (extNoQHM_loopBase _) _ (by
          dsimp only [fig8SmChalPrefix, sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
            HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o
  | tr | ch | dl | ij =>
      dsimp only [f8ChalQC_at, fig8SmChalSer]
      exact prefixedFlat_codeQueryNCap_qhLe (ℓ := ℓ) (Pt := Pt) hw0 _ _ (by
        dsimp only [fig8SmChalPrefix, sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o

theorem dfChalQC_at_qhLe (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (capTag : ReductionDsl.SMTagDF → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (dfChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat) := by
  intro g₀ offs dst o
  cases g₀ with
  | cr =>
      dsimp only [dfChalQC_at, fig8SmDFChalSer]
      exact prefixedFlat_codeQueryNPostCap_qhLe (ℓ := ℓ) (Pt := Pt) hw0 _ _
        (extNoQHM_loopBase _) _ (by
          dsimp only [fig8SmDFChalPrefix, sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
            HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o
  | tr | ch | dl | ij | df =>
      dsimp only [dfChalQC_at, fig8SmDFChalSer]
      exact prefixedFlat_codeQueryNCap_qhLe (ℓ := ℓ) (Pt := Pt) hw0 _ _ (by
        dsimp only [fig8SmDFChalPrefix, sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o

theorem f8ChalQC_tight35_qhLe (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (capTag : ReductionDsl.SMTag → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat) := by
  intro g₀ offs dst o
  dsimp only [f8ChalQC_tight35, f8ChalQC_tight]
  cases g₀ with
  | cr =>
      dsimp only [Fig8ChallCodecs.f8ChalQC_at, fig8SmChalSer]
      exact prefixedFlat_codeQueryNPostCap_qhLe (ℓ := ℓ) (Pt := Pt) hw0 _ _
        (extNoQHM_loopBase _) _ (by
          dsimp only [fig8SmChalPrefix, sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
            HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o
  | tr | ch | dl | ij =>
      dsimp only [Fig8ChallCodecs.f8ChalQC_at, fig8SmChalSer]
      exact prefixedFlat_codeQueryNCap_qhLe (ℓ := ℓ) (Pt := Pt) hw0 _ _ (by
        dsimp only [fig8SmChalPrefix, sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o

theorem dfChalQC_tight_qhLe (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (capTag : ReductionDsl.SMTagDF → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat) := by
  intro g₀ offs dst o
  dsimp only [dfChalQC_tight]
  exact dfChalQC_at_qhLe ℓ w Pt hw0 capTag capNat g₀ offs dst o

theorem fsChalQC_tight_qhLe (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (capTag : ReductionDsl.FSAEADTag → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (fsChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat) := by
  intro g₀ offs dst o
  dsimp only [fsChalQC_tight, Fig8ChallCodecs.fsChalQC_at,
    Fig8ChallCodecs.mkNativeChalQueryCodeCap_at]
  cases g₀ <;>
    (dsimp only [fsaeadHeaderChalSer]
     exact prefixedFlat_codeQueryNCap_qhLe (ℓ := ℓ) (Pt := Pt) hw0 _ _ (by
      dsimp only [fsaeadChalPrefix, sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o)

theorem ckaSessQueryCode_opCap_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capChal : ℕ) :
    QueryCodeQHLe 110 (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capChal) := by
  refine mkSessQueryCodeOfChal_opCap_qhLe _ hw0 capOp (by decide) fun g₀ offs dst o => ?_
  dsimp only [mkNativeChalQueryCode]
  cases g₀ <;>
    (dsimp only [ckaChalSer]
     exact prefixedFlat_codeQueryN_qhLe (ℓ := ℓ) (Pt := Pt) hw0 _ _ (by
      dsimp only [ckaChalPrefix, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o)

theorem prngSessQueryCode_opCap_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capChal : ℕ) :
    QueryCodeQHLe 110 (prngSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capChal) := by
  refine mkSessQueryCodeOfChal_opCap_qhLe _ hw0 capOp (by decide) fun g₀ offs dst o => ?_
  dsimp only [mkNativeChalQueryCode]
  cases g₀ <;>
    (dsimp only [prngChalSer]
     exact prefixedFlat_codeQueryN_qhLe (ℓ := ℓ) (Pt := Pt) hw0 _ _ (by
      dsimp only [prngChalPrefix, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o)

theorem fsSessQueryCode_opCap_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : ReductionDsl.FSAEADTag → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat) :=
  mkSessQueryCodeOfChal_opCap_qhLe _ hw0 capOp (by decide)
    (fsChalQC_tight_qhLe ℓ w Pt hw0 capTag capNat)

theorem f8SessQueryCode_opCap_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : ReductionDsl.SMTag → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (f8SessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat) :=
  mkSessQueryCodeOfChal_opCap_qhLe _ hw0 capOp (by decide)
    (f8ChalQC_tight35_qhLe ℓ w Pt hw0 capTag capNat)

theorem dfSessQueryCode_opCap_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : ReductionDsl.SMTagDF → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat) :=
  mkSessQueryCodeOfChal_opCap_qhLe _ hw0 capOp (by decide)
    (dfChalQC_tight_qhLe ℓ w Pt hw0 capTag capNat)

theorem f8SessQueryCodeAll_opCap_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : ReductionDsl.SMTag → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat) :=
  mkSessQueryCodeAll_opCap_qhLe _ hw0 capOp (by decide)
    (f8ChalQC_tight35_qhLe ℓ w Pt hw0 capTag capNat)

theorem dfSessQueryCodeAll_opCap_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : ReductionDsl.SMTagDF → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (dfSessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat) :=
  mkSessQueryCodeAll_opCap_qhLe _ hw0 capOp (by decide)
    (dfChalQC_tight_qhLe ℓ w Pt hw0 capTag capNat)

end SessionSampAndQueryCodes

/-! ## §4. `CodecCodeNoQHM` & `PhaseCodeNoQHM` for All Session Phase Codecs -/

section SessionPhaseCodecsNoQHM

/-- Both `des` and `ser` blocks of a `CodecCode` are `NoQHM` for every type and offset. -/
@[expose] def CodecCodeNoQHM {S : Sig} (cc : CodecCode S) : Prop :=
  (∀ t o, NoQHM (cc.des t o)) ∧ (∀ t o, NoQHM (cc.ser t o))

theorem noQHM_initPCN {S : Sig} {cc : CodecCode S} (hcc : CodecCodeNoQHM cc)
    (FB HB dst room xMax lB : Nat) (Xt At : Ty S) :
    PhaseCodeNoQHM (initPCN cc FB HB dst room xMax lB Xt At) :=
  ⟨noQHM_append (noQHM_of_all rfl) (noQHM_append (hcc.1 Xt 1) (noQHM_of_all rfl)),
   noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (hcc.2 At _))⟩

theorem noQHM_handlePCN {S : Sig} {cc : CodecCode S} (hcc : CodecCodeNoQHM cc)
    (FB dst room xMax lB : Nat) (Qt Rt : Ty S) :
    PhaseCodeNoQHM (handlePCN cc FB dst room xMax lB Qt Rt) :=
  ⟨noQHM_append (hcc.1 Qt 0) (noQHM_of_all rfl),
   noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (hcc.2 Rt _))⟩

theorem noQHM_finishPCN {S : Sig} {cc : CodecCode S} (hcc : CodecCodeNoQHM cc)
    (FB dst room xMax lB : Nat) (Bt Ot : Ty S) :
    PhaseCodeNoQHM (finishPCN cc FB dst room xMax lB Bt Ot) :=
  ⟨noQHM_append (hcc.1 Bt 0) (noQHM_of_all rfl),
   noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (hcc.2 Ot _))⟩

theorem noQHM_prePCN {S : Sig} {cc : CodecCode S} (hcc : CodecCodeNoQHM cc)
    (FB dst room xMax lB : Nat) (Qt Rt Ct : Ty S) :
    PhaseCodeNoQHM (prePCN cc FB dst room xMax lB Qt Rt Ct) :=
  ⟨noQHM_append (hcc.1 Qt 0) (noQHM_of_all rfl),
   noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (hcc.2 (.sum Rt Ct) _))⟩

theorem noQHM_cdPCN {S : Sig} {cc : CodecCode S} (hcc : CodecCodeNoQHM cc)
    (FB dst room xMax lB : Nat) (Bt Ot : Ty S) :
    PhaseCodeNoQHM (cdPCN cc FB dst room xMax lB Bt Ot) :=
  ⟨noQHM_append (hcc.1 Bt 0) (noQHM_of_all rfl),
   noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (hcc.2 Ot _))⟩

theorem noQHM_resPCN {S : Sig} {cc : CodecCode S} (hcc : CodecCodeNoQHM cc)
    (FB dst room xMax lB : Nat) (Yt Rt : Ty S) :
    PhaseCodeNoQHM (resPCN cc FB dst room xMax lB Yt Rt) :=
  ⟨noQHM_append (hcc.1 Yt 0) (noQHM_of_all rfl),
   noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (hcc.2 Rt _))⟩

theorem noQHM_fin2PCN {S : Sig} {cc : CodecCode S} (hcc : CodecCodeNoQHM cc)
    (FB dst room xMax lB : Nat) (Bt Yt Ot : Ty S) :
    PhaseCodeNoQHM (fin2PCN cc FB dst room xMax lB Bt Yt Ot) :=
  ⟨noQHM_append (hcc.1 (.prod Bt Yt) 0) (noQHM_of_all rfl),
   noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (hcc.2 Ot _))⟩

theorem noQHM_sLayPtPhaseDesCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    NoQHM (sLayPtPhaseDesCode ℓ Pt w hw t h o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (noQHM_sLayPtDesCode hw t h _))

theorem codecCodeNoQHM_flatPtCodecCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw0 : 0 < w) (tD tS : ℕ) :
    CodecCodeNoQHM (flatPtCodecCode ℓ Pt w hw0 tD tS) := by
  refine ⟨fun t o => ?_, fun t o => ?_⟩
  · dsimp only [flatPtCodecCode]
    split_ifs with h
    · exact noQHM_sLayPtPhaseDesCode ℓ Pt w hw0 t _ o
    · exact noQHM_nil
  · dsimp only [flatPtCodecCode]
    split_ifs with h
    · exact noQHM_nwSerCode (noQHM_sessFlatSer _ t h []) regX o
    · exact noQHM_nil

private theorem noQHM_serSumStepCode {serA serB : Nat → List (RAMInstr numRegs)}
    (hA : ∀ o, NoQHM (serA o)) (hB : ∀ o, NoQHM (serB o)) (o : Nat) :
    NoQHM (serSumStepCode serA serB o) := by
  unfold serSumStepCode
  exact noQHM_append (noQHM_of_all rfl)
    (noQHM_iteC _ _ (fun _ => noQHM_append (noQHM_of_all rfl) (hB _)) (fun _ => hA _))

theorem codecCodeNoQHM_sessGameCodecCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (FB w : ℕ) (hw0 : 0 < w) (tD tS : ℕ) :
    CodecCodeNoQHM (sessGameCodecCode ℓ Pt FB w hw0 tD tS) := by
  have hFlat := codecCodeNoQHM_flatPtCodecCode ℓ Pt w hw0 tD tS
  refine ⟨fun t o => ?_, fun t o => ?_⟩
  · cases t with
    | sum _ _ =>
        dsimp only [sessGameCodecCode, smQDesCode]
        exact noQHM_append (noQHM_of_all rfl)
          (noQHM_append (noQHM_of_all rfl)
            (noQHM_append (noQHM_sLayPtDesCode hw0 _ _ _) (noQHM_of_all rfl)))
    | _ => dsimp only [sessGameCodecCode]; exact hFlat.1 _ o
  · cases t with
    | prod _ _ =>
        dsimp only [sessGameCodecCode, smRSerCode, smRBodyCode]
        have h0 : ∀ o', NoQHM (smRArm0Code ℓ Pt w o') := fun o' =>
          noQHM_append (noQHM_of_all rfl) (noQHM_nwSerCode (noQHM_sessFlatSer _ _ rfl []) regX _)
        have h1 : ∀ o', NoQHM (smRArm1Code ℓ Pt w o') := fun o' =>
          noQHM_append (noQHM_of_all rfl) (noQHM_nwSerCode (noQHM_sessFlatSer _ _ rfl []) regX _)
        have h2 : ∀ o', NoQHM (smRArm2Code ℓ Pt w o') := fun o' =>
          noQHM_append (noQHM_of_all rfl) (noQHM_nwSerCode (noQHM_sessFlatSer _ _ rfl []) regX _)
        exact noQHM_append (noQHM_of_all rfl)
          (noQHM_serSumStepCode h0
            (noQHM_serSumStepCode h0 (noQHM_serSumStepCode h1 (noQHM_serSumStepCode h1 h2))) _)
    | _ => dsimp only [sessGameCodecCode]; exact hFlat.2 _ o

private theorem noQHM_rdLeftTag : ∀ (d o : ℕ), NoQHM (rdLeftTag d o)
  | 0, _ => noQHM_of_all rfl
  | d + 1, _ => noQHM_append (noQHM_of_all rfl)
      (noQHM_iteC _ _ (fun _ => noQHM_of_all rfl) (fun _ => noQHM_rdLeftTag d _))

private theorem noQHM_heapSumIdx : ∀ (K o : ℕ), NoQHM (heapSumIdx K o)
  | 0, _ => noQHM_of_all rfl
  | K + 1, _ => noQHM_cons rfl
      (noQHM_iteC _ _
        (fun _ => noQHM_append (noQHM_of_all rfl)
          (noQHM_append (noQHM_heapSumIdx K _) (noQHM_of_all rfl)))
        (fun _ => noQHM_of_all rfl))

theorem codecCodeNoQHM_sessPhaseCodecCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw0 : 0 < w) (FB tD tS : ℕ) :
    CodecCodeNoQHM (sessPhaseCodecCode ℓ Pt w hw0 FB tD tS) := by
  refine ⟨fun t o => ?_, fun t o => ?_⟩
  · cases t with
    | unit =>
        dsimp only [sessPhaseCodecCode, unitPhaseDesCode]
        exact noQHM_append (noQHM_of_all rfl)
          (noQHM_append (noQHM_of_all rfl) (noQHM_sLayPtDesCode hw0 .unit trivial _))
    | bool =>
        dsimp only [sessPhaseCodecCode, boolPhaseDesCode]
        exact noQHM_append (noQHM_of_all rfl)
          (noQHM_append (noQHM_of_all rfl) (noQHM_sLayPtDesCode hw0 .bool trivial _))
    | sum _ _ =>
        dsimp only [sessPhaseCodecCode, smQTPhaseDesCode, leftTagPhaseDesCode, ndesLeftTagCode]
        exact noQHM_append (noQHM_of_all rfl)
          (noQHM_append (noQHM_of_all rfl)
            (noQHM_append (noQHM_of_all rfl)
              (noQHM_append (noQHM_append (noQHM_rdLeftTag _ _) (noQHM_ntag w (aEnc ℓ Pt) hw0 _ _ _))
                (noQHM_of_all rfl))))
    | _ => exact noQHM_nil
  · cases t with
    | unit => exact noQHM_nwSerCode (noQHM_sessFlatSer _ .unit rfl []) regX o
    | bool => exact noQHM_nwSerCode (noQHM_sessFlatSer _ .bool rfl []) regX o
    | prod _ _ =>
        dsimp only [sessPhaseCodecCode, smRTSerCode]
        refine noQHM_append
          (noQHM_append (noQHM_of_all rfl)
            (noQHM_append (noQHM_heapSumIdx 4 _) (noQHM_of_all rfl)))
          (noQHM_iteC _ _
            (fun _ => noQHM_iteC _ _
              (fun _ => noQHM_append (noQHM_of_all rfl) (noQHM_nwSerCode (noQHM_sessFlatSer _ _ rfl []) regX _))
              (fun _ => noQHM_append (noQHM_of_all rfl) (noQHM_nwSerCode (noQHM_sessFlatSer _ _ rfl []) regX _)))
            (fun _ => noQHM_append (noQHM_of_all rfl) (noQHM_nwSerCode (noQHM_sessFlatSer _ _ rfl []) regX _)))
    | _ => exact noQHM_nil

theorem noQHM_f8PhaseDesCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    NoQHM (Fig8PhaseCodecs.phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw t h o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (noQHM_sLayPtDesCode hw t h _))

theorem codecCodeNoQHM_dynSessPhaseCodecCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (FB tD tS : Nat) :
    CodecCodeNoQHM (dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw FB tD tS) := by
  have hBase := codecCodeNoQHM_sessPhaseCodecCode ℓ Pt w hw FB tD tS
  refine ⟨fun t o => ?_, hBase.2⟩
  dsimp only [dynSessPhaseCodecCode]
  split_ifs
  · exact noQHM_f8PhaseDesCode w hw _ _ o
  · exact hBase.1 t o

private theorem noQHM_tserNoQHM_ofNSerI {S : Sig} {w : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} {t : Ty S} {π : List Bool}
    {S0 : NSerI w enc lenR t π} (hS : NSerNoQHM S0) (o : Nat) :
    NoQHM ((ofNSerI S0).code o) := hS o

private theorem noQHM_tserPrefixed {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    {A : TSerI w enc lenR t π} (hA : ∀ o, NoQHM (A.code o)) (o : Nat) :
    NoQHM ((tserPrefixed h13 pre A).code o) :=
  noQHM_append (noQHM_wrConstSeq lenR pre o) (hA _)

private theorem noQHM_tserProd {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [false])} {B : TSerI w enc lenR u (π ++ [true])}
    (hA : NSerNoQHM A) (hB : ∀ o, NoQHM (B.code o)) (o : Nat) :
    NoQHM ((tserProd h13 A B).code o) :=
  noQHM_append (hA o) (hB _)

private theorem noQHM_tserOpt {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : TSerI w enc lenR t (π ++ [false])} (hA : ∀ o, NoQHM (A.code o)) (o : Nat) :
    NoQHM ((tserOpt h13 A).code o) :=
  noQHM_append (noQHM_navCode π)
    (noQHM_iteC _ _ (fun _ => noQHM_append (noQHM_wrConst lenR true _) (hA _))
      (fun _ => noQHM_wrConst lenR false _))

private theorem noQHM_tserUntaggedSum {S : Sig} {w : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} {t u : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val)
    {A : TSerI w enc lenR t (π ++ [true])} {B : TSerI w enc lenR u (π ++ [true])}
    (hA : ∀ o, NoQHM (A.code o)) (hB : ∀ o, NoQHM (B.code o)) (o : Nat) :
    NoQHM ((tserUntaggedSum h13 A B).code o) :=
  noQHM_append (noQHM_navCode π) (noQHM_cons rfl (noQHM_iteC _ _ hB hA))

private theorem noQHM_tserList {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {A : NSerI w enc regQ t [false]} (hA : NSerNoQHM A)
    (hA_rI : ∀ o, (A.code o).all (noWriteReg rI) = true) (π : List Bool) (o : Nat) :
    NoQHM ((tserList A hA_rI π).code o) := by
  dsimp only [tserList, tserListStep]
  exact noQHM_append (noQHM_navCode π)
    (noQHM_append (noQHM_of_all rfl)
      (noQHM_append
        (noQHM_loopC _ _ (fun _ =>
          noQHM_append (noQHM_wrConst regQ true _) (noQHM_append (hA _) (noQHM_of_all rfl))))
        (noQHM_wrConst regQ false _)))

theorem noQHM_nwTSerCode {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {S0 : TSerI w enc lenR t []}
    (hS : ∀ o, NoQHM (S0.code o)) (src : Fin numRegs) (o : Nat) :
    NoQHM (nwTSerCode S0 src o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_append (hS _) (noQHM_of_all rfl))

private theorem noQHM_flatNSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool) :
    NSerNoQHM (flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π) :=
  noQHM_sessFlatSer regQ_ge13 t ht π

private theorem noQHM_fsRecvStTSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) (π : List Bool)
    (o : Nat) : NoQHM ((fsRecvStTSer (ℓ := ℓ) (Pt := Pt) w π).code o) := by
  dsimp only [fsRecvStTSer]
  exact noQHM_tserProd regQ_ge13 (noQHM_flatNSer w _ _ _)
    (noQHM_tserProd regQ_ge13 (noQHM_flatNSer w _ _ _)
      (noQHM_tserList (noQHM_flatNSer w _ _ _) _ _)) o

private theorem noQHM_fsCrOptTSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) (π : List Bool)
    (o : Nat) : NoQHM ((fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w π).code o) := by
  dsimp only [fsCrOptTSer]
  exact noQHM_tserOpt regQ_ge13
    (noQHM_tserProd regQ_ge13 (noQHM_flatNSer w _ _ _) (noQHM_fsRecvStTSer w _)) o

private theorem noQHM_fsPubRTSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) (π : List Bool)
    (o : Nat) : NoQHM ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w π).code o) := by
  dsimp only [fsPubRTSer]
  exact noQHM_tserUntaggedSum regQ_ge13
    (noQHM_tserNoQHM_ofNSerI (noQHM_flatNSer w _ _ _))
    (noQHM_tserUntaggedSum regQ_ge13
      (noQHM_tserNoQHM_ofNSerI (noQHM_flatNSer w _ _ _))
      (noQHM_tserUntaggedSum regQ_ge13
        (noQHM_fsCrOptTSer w _)
        (noQHM_tserNoQHM_ofNSerI (noQHM_flatNSer w _ _ _)))) o

private theorem noQHM_fsRatchetRTSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) (π : List Bool)
    (o : Nat) : NoQHM ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).code o) := by
  dsimp only [fsRatchetRTSer]
  exact noQHM_tserUntaggedSum regQ_ge13
    (noQHM_tserNoQHM_ofNSerI (noQHM_flatNSer w _ _ _))
    (noQHM_tserUntaggedSum regQ_ge13
      (noQHM_tserNoQHM_ofNSerI (noQHM_flatNSer w _ _ _))
      (noQHM_tserUntaggedSum regQ_ge13
        (noQHM_fsCrOptTSer w _)
        (noQHM_tserNoQHM_ofNSerI (noQHM_flatNSer w _ _ _)))) o

private theorem noQHM_slotRTSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) (o : Nat) :
    NoQHM ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).code o) := by
  dsimp only [slotRTSer]
  exact noQHM_tserUntaggedSum regQ_ge13
    (noQHM_tserNoQHM_ofNSerI (noQHM_flatNSer w _ _ _))
    (noQHM_tserNoQHM_ofNSerI (noQHM_flatNSer w _ _ _)) o

private theorem noQHM_fsPhaseDesCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    NoQHM (FsPhaseCodec.phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw t h o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (noQHM_sLayPtDesCode hw t h _))

private theorem noQHM_fsPhaseDesAssoc6Code {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (Q0 Q1 Q2 Q3 Q4 Q5 : Ty (atomicSig ℓ Pt))
    (h : (FsPhaseCodec.sumL6 Q0 Q1 Q2 Q3 Q4 Q5).NoTbl) (o : Nat) :
    NoQHM (FsPhaseCodec.phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw Q0 Q1 Q2 Q3 Q4 Q5 h o) := by
  dsimp only [FsPhaseCodec.phaseDesAssoc6Code]
  exact noQHM_append (noQHM_of_all rfl)
    (noQHM_append (noQHM_of_all rfl)
      (noQHM_append (noQHM_sLayPtDesCode hw _ h _) (noQHM_of_all rfl)))

theorem codecCodeNoQHM_dynOneStageGameCodecCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w)
    {qDes : Nat → List (RAMInstr numRegs)} {qDesLen : Nat}
    (hqD : ∀ o, (qDes o).length = qDesLen) (hNoQ : ∀ o, NoQHM (qDes o))
    (rSer : TSerI w (aEnc ℓ Pt) regQ (ReductionDsl.slotOtccaCodec ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) regQ (ReductionDsl.fsaeadPubCodec ℓ Pt).R [])
    (hrSer : match rSer with | .inl S => ∀ o, NoQHM (S.code o) | .inr S => ∀ o, NoQHM (S.code o))
    (tD tS : Nat) :
    CodecCodeNoQHM (dynOneStageGameCodecCode (ℓ := ℓ) (Pt := Pt) w hw qDes qDesLen hqD rSer tD tS) := by
  refine ⟨fun t o => ?_, fun t o => ?_⟩
  · dsimp only [dynOneStageGameCodecCode]
    split
    · exact noQHM_fsPhaseDesCode w hw .unit trivial o
    · exact noQHM_fsPhaseDesCode w hw .bool trivial o
    · exact noQHM_fsPhaseDesCode w hw _ _ o
    · exact hNoQ o
  · dsimp only [dynOneStageGameCodecCode]
    split
    · exact noQHM_nwTSerCode (noQHM_tserNoQHM_ofNSerI (noQHM_flatNSer w _ _ _)) regX o
    · exact noQHM_nwTSerCode (noQHM_tserNoQHM_ofNSerI (noQHM_flatNSer w _ _ _)) regX o
    · rcases rSer with S | S
      · exact noQHM_nwTSerCode hrSer regX o
      · exact noQHM_nwTSerCode hrSer regX o

theorem codecCodeNoQHM_dynFsPubCC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw : 0 < w)
    (n q : ℕ) :
    CodecCodeNoQHM (dynFsPubCC ℓ Pt w hw n q) :=
  codecCodeNoQHM_dynOneStageGameCodecCode w hw
    (phaseDesAssoc6Code_length w hw _ _ _ _ _ _ _)
    (noQHM_fsPhaseDesAssoc6Code w hw _ _ _ _ _ _ _)
    (.inr (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w [])) (noQHM_fsPubRTSer w []) _ _

theorem codecCodeNoQHM_dynFsSlotCC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw : 0 < w)
    (n q : ℕ) :
    CodecCodeNoQHM (dynFsSlotCC ℓ Pt w hw n q) :=
  codecCodeNoQHM_dynOneStageGameCodecCode w hw
    (phaseDesCode_length w hw _ _)
    (noQHM_fsPhaseDesCode w hw _ _)
    (.inl (slotRTSer (ℓ := ℓ) (Pt := Pt) w)) (noQHM_slotRTSer w) _ _

theorem codecCodeNoQHM_singlePhaseCodecCode {S : Sig}
    {desC serC : Nat → List (RAMInstr numRegs)} {desL serL : Nat}
    (hD : ∀ o, (desC o).length = desL) (hS : ∀ o, (serC o).length = serL)
    (hD0 : ∀ o, NoQHM (desC o)) (hS0 : ∀ o, NoQHM (serC o)) (tD tS : Nat) :
    CodecCodeNoQHM (singlePhaseCodecCode (S := S) desC desL hD serC serL hS tD tS) :=
  ⟨fun _ o => hD0 o, fun _ o => hS0 o⟩

theorem noQHM_fsRatchet2StageRC {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl) (w : ℕ) (hw : 0 < w) (n q : ℕ)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (ReductionDsl.fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) :
    let rc := fsRatchet2StageRC rIn hrIn w hw n q E EC R
    PhaseCodeNoQHM rc.init ∧ PhaseCodeNoQHM rc.pre ∧ PhaseCodeNoQHM rc.cd ∧
      PhaseCodeNoQHM rc.res ∧ PhaseCodeNoQHM rc.post ∧ PhaseCodeNoQHM rc.fin := by
  have hUnit : ∀ o, NoQHM ((ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])).code o) :=
    noQHM_tserNoQHM_ofNSerI (noQHM_sessFlatSer regQ_ge13 .unit rfl [])
  have hBool : ∀ o, NoQHM ((ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl [])).code o) :=
    noQHM_tserNoQHM_ofNSerI (noQHM_sessFlatSer regQ_ge13 .bool rfl [])
  have hPre : ∀ o, NoQHM ((fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).code o) :=
    noQHM_tserUntaggedSum regQ_ge13
      (noQHM_tserPrefixed regQ_ge13 _ (noQHM_fsRatchetRTSer w _))
      (noQHM_tserPrefixed regQ_ge13 _ (noQHM_tserNoQHM_ofNSerI (noQHM_sessFlatSer regQ_ge13 _ _ _)))
  have hR : ∀ o, NoQHM ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).code o) :=
    noQHM_fsRatchetRTSer w []
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact noQHM_initPCN (codecCodeNoQHM_singlePhaseCodecCode _ _ (noQHM_fsPhaseDesCode w hw rIn hrIn)
      (noQHM_nwTSerCode hUnit regX) _ _) _ _ _ _ _ _ _ _
  · exact noQHM_prePCN (codecCodeNoQHM_singlePhaseCodecCode _ _
      (noQHM_fsPhaseDesAssoc6Code w hw _ _ _ _ _ _ _) (noQHM_nwTSerCode hPre regX) _ _) _ _ _ _ _ _ _ _
  · exact noQHM_cdPCN (codecCodeNoQHM_singlePhaseCodecCode _ _ (noQHM_fsPhaseDesCode w hw .bool trivial)
      (noQHM_nwTSerCode hUnit regX) _ _) _ _ _ _ _ _ _
  · exact noQHM_resPCN (codecCodeNoQHM_singlePhaseCodecCode _ _ (noQHM_fsPhaseDesCode w hw .unit trivial)
      (noQHM_nwTSerCode hR regX) _ _) _ _ _ _ _ _ _
  · exact noQHM_handlePCN (codecCodeNoQHM_singlePhaseCodecCode _ _
      (noQHM_fsPhaseDesAssoc6Code w hw _ _ _ _ _ _ _) (noQHM_nwTSerCode hR regX) _ _) _ _ _ _ _ _ _
  · exact noQHM_fin2PCN (codecCodeNoQHM_singlePhaseCodecCode _ _
      (noQHM_fsPhaseDesCode w hw (.prod .bool .unit) ⟨trivial, trivial⟩)
      (noQHM_nwTSerCode hBool regX) _ _) _ _ _ _ _ _ _ _

private theorem noQHM_nwTSer4Code {S : Sig} {w : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {S0 : TSer4 w enc regQ t []} (hS : ∀ o, NoQHM (S0.code o)) (src : Fin numRegs) (o : Nat) :
    NoQHM (nwTSer4Code S0 src o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (hS _))

private theorem noQHM_fig8SmRSerCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w o : Nat) :
    NoQHM (fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w o) := by
  unfold fig8SmRSerCode
  refine noQHM_nwTSer4Code (fun o' => ?_) regX o
  unfold fig8SmRTSer
  refine noQHM_append (noQHM_navCode _) (noQHM_cons rfl (noQHM_iteC _ _ (fun _ => ?_) (fun _ => ?_)))
  · refine noQHM_append (noQHM_navCode _) (noQHM_cons rfl (noQHM_iteC _ _ (fun _ => ?_) (fun _ => ?_)))
    · refine noQHM_append (noQHM_navCode _)
        (noQHM_iteC _ _ (fun _ => noQHM_append (noQHM_wrConst _ true _) ?_)
          (fun _ => noQHM_wrConst _ false _))
      unfold fig8StSer fig8StTailSer tser4Prod tser4TblPrefixRest
      refine noQHM_append (noQHM_sessFlatSer regQ_ge13 _ _ _ _)
        (noQHM_append (noQHM_sessFlatSer regQ_ge13 _ _ _ _)
          (noQHM_append (noQHM_sessFlatSer regQ_ge13 _ _ _ _) ?_))
      refine noQHM_append (noQHM_navCode _)
        (noQHM_append (noQHM_of_all rfl)
          (noQHM_append
            (noQHM_loopC _ _ (fun _ =>
              noQHM_append (noQHM_wrConst regQ true _)
                (noQHM_append (noQHM_of_all rfl)
                  (noQHM_append (noQHM_of_all rfl)
                    (noQHM_append (noQHM_tserOpt regQ_ge13 (noQHM_fsRecvStTSer w _) _)
                      (noQHM_of_all rfl))))))
            (noQHM_append (noQHM_wrConst regQ false _)
              (noQHM_append (noQHM_of_all rfl) (noQHM_sessFlatSer regQ_ge13 _ _ _ _)))))
    · dsimp only [Fig8PhaseCodecs.ofTSerI, Fig8PhaseCodecs.ofNSerI, Fig8PhaseCodecs.flatNSer]
      exact noQHM_sessFlatSer regQ_ge13 _ _ _ _
  · dsimp only [Fig8PhaseCodecs.ofTSerI, Fig8PhaseCodecs.ofNSerI, Fig8PhaseCodecs.flatNSer]
    exact noQHM_sessFlatSer regQ_ge13 _ _ _ _

private theorem noQHM_fig8SmSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    (t : Ty (atomicSig ℓ Pt)) (o : Nat) :
    NoQHM (fig8SmSer (ℓ := ℓ) (Pt := Pt) w t o) := by
  cases t with
  | unit => exact noQHM_nwSerCode (noQHM_sessFlatSer _ .unit rfl []) regX o
  | bool => exact noQHM_nwSerCode (noQHM_sessFlatSer _ .bool rfl []) regX o
  | _ => exact noQHM_fig8SmRSerCode w o

theorem codecCodeNoQHM_dynFig8SmCodecCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (tD tS : Nat) :
    CodecCodeNoQHM (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS) := by
  refine ⟨fun t o => ?_, noQHM_fig8SmSer w⟩
  dsimp only [dynFig8SmCodecCode]
  split
  · exact noQHM_f8PhaseDesCode w hw .unit trivial o
  · exact noQHM_f8PhaseDesCode w hw .bool trivial o
  · exact noQHM_f8PhaseDesCode w hw _ _ o
  · dsimp only [fig8SmQDesCode, Fig8PhaseCodecs.phaseDesAssoc5Code]
    exact noQHM_append (noQHM_of_all rfl)
      (noQHM_append (noQHM_of_all rfl)
        (noQHM_append (noQHM_sLayPtDesCode hw _ _ _) (noQHM_of_all rfl)))

theorem codecCodeNoQHM_dynFig8SmDFCodecCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (tD tS : Nat) :
    CodecCodeNoQHM (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS) := by
  refine ⟨fun t o => ?_, noQHM_fig8SmSer w⟩
  dsimp only [dynFig8SmDFCodecCode]
  split
  · exact noQHM_f8PhaseDesCode w hw .unit trivial o
  · exact noQHM_f8PhaseDesCode w hw .bool trivial o
  · exact noQHM_f8PhaseDesCode w hw _ _ o
  · dsimp only [fig8SmDFQDesCode, Fig8PhaseCodecs.phaseDesAssoc6Code]
    exact noQHM_append (noQHM_of_all rfl)
      (noQHM_append (noQHM_of_all rfl)
        (noQHM_append (noQHM_sLayPtDesCode hw _ _ _) (noQHM_of_all rfl)))

end SessionPhaseCodecsNoQHM

/-! ## §5. Exact `compQueries` Transfer Lemmas Across All Session DSL Passes -/

section CompQueriesTransfers

/-- `1` on tabled ops (`(tbl o).isSome = true`), `0` on pure/untabled ops. -/
@[expose] def opQInd {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (o : O.Op) : ℕ :=
  if (tbl o).isSome then 1 else 0

/-- `1` on tabled samplers (`(stbl s).isSome = true`), `0` on untabled samplers. -/
@[expose] def sampQInd {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} (stbl : SampQTbl I T') (s : I.smp.Samp) : ℕ :=
  if (stbl s).isSome then 1 else 0

theorem compQueries_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (r : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t),
      compQueries (c.renameM r) = compQueries c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, r, .bind c k | _, _, _, r, .ite _ c k | _, _, _, r, .caseOpt _ c k
  | _, _, _, r, .caseSum _ c k => by
      dsimp only [Comp.renameM, compQueries]
      rw [compQueries_renameM _ c, compQueries_renameM _ k]
  | _, _, _, r, .iter _ _ b | _, _, _, r, .findM _ _ b | _, _, _, r, .anyM _ _ b
  | _, _, _, r, .mapM _ _ b | _, _, _, r, .consumeFirstM _ _ b _ | _, _, _, r, .foldM _ _ _ b =>
      compQueries_renameM _ b

theorem compQueries_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compQueries (reSampC f c) = compQueries c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [reSampC, compQueries]
      rw [compQueries_reSampC f c, compQueries_reSampC f k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQueries_reSampC f b

theorem compQueries_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Rt : RestQ S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compQueries (Comp.inlR (I' := I) (Rt := Rt) c) = compQueries c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [Comp.inlR, compQueries]
      rw [compQueries_inlR c, compQueries_inlR k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQueries_inlR b

theorem compQueries_dropSamplePtC_f8 {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (Fig8Compile.withAtomicSmp J) Γ t)
      (h : Fig8Compile.noSamp Fig8Compile.isSamplePt c = true),
      compQueries (Fig8Compile.dropSamplePtC c h) = compQueries c
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample s _, h => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h
  | _, _, .caseSum _ c k, h => by
      dsimp only [Fig8Compile.dropSamplePtC, compQueries]
      rw [compQueries_dropSamplePtC_f8 c (Bool.and_eq_true_iff.mp h).1,
        compQueries_dropSamplePtC_f8 k (Bool.and_eq_true_iff.mp h).2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      compQueries_dropSamplePtC_f8 b h

theorem compQueries_dropSamplePtC_pt {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (LiftCompileSessPt.withAtomicSmp J) Γ t)
      (h : LiftCompileSessPt.noSamp LiftCompileSessPt.isSamplePt c = true),
      compQueries (LiftCompileSessPt.dropSamplePtC c h) = compQueries c
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample s _, h => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h
  | _, _, .caseSum _ c k, h => by
      dsimp only [LiftCompileSessPt.dropSamplePtC, compQueries]
      rw [compQueries_dropSamplePtC_pt c (Bool.and_eq_true_iff.mp h).1,
        compQueries_dropSamplePtC_pt k (Bool.and_eq_true_iff.mp h).2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      compQueries_dropSamplePtC_pt b h

private theorem compQueries_mkPtEqRet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : SpkHop2PtEqKit.PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    compQueries (SpkHop2PtEqKit.mkPtEqRet (J := J) hp e) = 0 := by
  rcases hp with ⟨rfl, rfl⟩; rfl

theorem compQueries_unqueryPtEqC_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : I.Tag) → Option (SpkHop2PtEqKit.PtEqTagWit (I.dom g) (I.cod g))) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t),
      compQueries (unqueryPtEqC ptEqTag? c) ≤ compQueries c
  | _, _, .ret _ | _, _, .sample _ _ => le_rfl
  | _, _, .query g e => by
      dsimp only [unqueryPtEqC]
      cases ptEqTag? g with
      | none => exact le_rfl
      | some wit =>
          rw [compQueries_mkPtEqRet wit e]
          exact Nat.zero_le 1
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [unqueryPtEqC, compQueries]
      exact Nat.add_le_add (compQueries_unqueryPtEqC_le ptEqTag? c)
        (compQueries_unqueryPtEqC_le ptEqTag? k)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      compQueries_unqueryPtEqC_le ptEqTag? b

private theorem exprOpW_opQInd_eq_zero_of_qFree {S : Sig} {O : Ops S} {ι' : Type}
    {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      qFree tbl e = true → exprOpW (opQInd tbl) e = 0
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op o a, h => by
      simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at h
      dsimp only [exprOpW, opQInd]
      rw [h.1, exprOpW_opQInd_eq_zero_of_qFree tbl a h.2]
      rfl
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h => exprOpW_opQInd_eq_zero_of_qFree tbl a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [qFree, Bool.and_eq_true] at h
      dsimp only [exprOpW]
      rw [exprOpW_opQInd_eq_zero_of_qFree tbl a h.1, exprOpW_opQInd_eq_zero_of_qFree tbl b h.2]
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      simp only [qFree, Bool.and_eq_true] at h
      dsimp only [exprOpW]
      rw [exprOpW_opQInd_eq_zero_of_qFree tbl a h.1.1,
        exprOpW_opQInd_eq_zero_of_qFree tbl b h.1.2,
        exprOpW_opQInd_eq_zero_of_qFree tbl c h.2]

private theorem compQueries_guardQ {S : Sig} {O : Ops S} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'} {I' : Iface S T₀} (tbl : OpQTbl O T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O I' Γ t) :
    compQueries (guardQ tbl e c) = if qFree tbl e = true then 0 else compQueries c := by
  dsimp only [guardQ]; split_ifs <;> rfl

/-- Exact query-site count of `liftE`: equals `exprOpW (opQInd tbl) e` on the nose! -/
theorem compQueries_liftE_eq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      compQueries (liftE I E tbl stbl e) = exprOpW (opQInd tbl) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      dsimp only [liftE, exprOpW, opQInd]
      split_ifs with hto
      · dsimp only [compQueries]
        rw [compQueries_liftE_eq I E tbl stbl a]; omega
      · rw [compQueries_guardQ]
        split_ifs with hq
        · simp only [qFree, Bool.and_eq_true] at hq
          rw [exprOpW_opQInd_eq_zero_of_qFree tbl a hq.2]
        · dsimp only [compQueries]
          rw [compQueries_liftE_eq I E tbl stbl a]; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      dsimp only [liftE, exprOpW]; rw [compQueries_guardQ]
      split_ifs with hq
      · exact (exprOpW_opQInd_eq_zero_of_qFree tbl _ hq).symm
      · dsimp only [compQueries]; rw [compQueries_liftE_eq I E tbl stbl a, Nat.add_zero]
  | _, _, .letE a b => by
      dsimp only [liftE, exprOpW]; rw [compQueries_guardQ]
      split_ifs with hq
      · exact (exprOpW_opQInd_eq_zero_of_qFree tbl _ hq).symm
      · dsimp only [compQueries]
        rw [compQueries_liftE_eq I E tbl stbl a, compQueries_liftE_eq I E tbl stbl b]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b => by
      dsimp only [liftE, exprOpW]; rw [compQueries_guardQ]
      split_ifs with hq
      · exact (exprOpW_opQInd_eq_zero_of_qFree tbl _ hq).symm
      · dsimp only [compQueries, Comp.wk1]
        rw [compQueries_renameM, compQueries_liftE_eq I E tbl stbl a,
          compQueries_liftE_eq I E tbl stbl b]; omega
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [liftE, exprOpW]; rw [compQueries_guardQ]
      split_ifs with hq
      · exact (exprOpW_opQInd_eq_zero_of_qFree tbl _ hq).symm
      · dsimp only [compQueries, Comp.wk1]
        rw [compQueries_renameM, compQueries_liftE_eq I E tbl stbl a,
          compQueries_liftE_eq I E tbl stbl b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [liftE, exprOpW]; rw [compQueries_guardQ]
      split_ifs with hq
      · exact (exprOpW_opQInd_eq_zero_of_qFree tbl _ hq).symm
      · dsimp only [compQueries, Comp.wk1, Comp.wk2]
        rw [compQueries_renameM, compQueries_renameM, compQueries_liftE_eq I E tbl stbl a,
          compQueries_liftE_eq I E tbl stbl b, compQueries_liftE_eq I E tbl stbl c]; omega

/-- Exact query-site count of `liftC`: equals `compOpW (opQInd tbl) c + compSQWeight (sampQInd stbl) (fun _ => 1) c`! -/
theorem compQueries_liftC_eq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compQueries (liftC I E tbl stbl c) =
        compOpW (opQInd tbl) c + compSQWeight (sampQInd stbl) (fun _ => 1) c
  | _, _, .ret e => by
      dsimp only [liftC, compOpW, compSQWeight]
      rw [compQueries_liftE_eq, Nat.add_zero]
  | _, _, .bind c k => by
      dsimp only [liftC, compQueries, compOpW, compSQWeight]
      rw [compQueries_liftC_eq I E tbl stbl c, compQueries_liftC_eq I E tbl stbl k]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftC, compOpW, compSQWeight]
      split_ifs with hq
      · dsimp only [compQueries]
        rw [exprOpW_opQInd_eq_zero_of_qFree tbl b hq,
          compQueries_liftC_eq I E tbl stbl c, compQueries_liftC_eq I E tbl stbl d]; omega
      · dsimp only [compQueries, Comp.wk1]
        rw [compQueries_liftE_eq, compQueries_renameM, compQueries_renameM,
          compQueries_liftC_eq I E tbl stbl c, compQueries_liftC_eq I E tbl stbl d]; omega
  | _, _, .sample s e => by
      dsimp only [liftC, compOpW, compSQWeight, sampQInd]
      by_cases hst : (stbl s).isSome = true <;> by_cases hq : qFree tbl e = true
      · simp only [eq_true hst, eq_true hq, ↓reduceDIte, ↓reduceIte,
          exprOpW_opQInd_eq_zero_of_qFree tbl e hq]
        rfl
      · simp only [eq_true hst, eq_false hq, ↓reduceDIte, ↓reduceIte]
        change compQueries (liftE I E tbl stbl e) + 1 = exprOpW (opQInd tbl) e + 1
        rw [compQueries_liftE_eq]
      · simp only [eq_false hst, eq_true hq, ↓reduceDIte, ↓reduceIte,
          exprOpW_opQInd_eq_zero_of_qFree tbl e hq]
        rfl
      · simp only [eq_false hst, eq_false hq, ↓reduceDIte, ↓reduceIte]
        change compQueries (liftE I E tbl stbl e) + 0 = exprOpW (opQInd tbl) e + 0
        rw [compQueries_liftE_eq]
  | _, _, .query g e => by
      dsimp only [liftC, compOpW, compSQWeight]
      by_cases hq : qFree tbl e = true
      · simp only [eq_true hq, ↓reduceIte, exprOpW_opQInd_eq_zero_of_qFree tbl e hq]
        rfl
      · simp only [eq_false hq, ↓reduceIte]
        change compQueries (liftE I E tbl stbl e) + 1 = exprOpW (opQInd tbl) e + 1
        rw [compQueries_liftE_eq]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftC, compOpW, compSQWeight]
      split_ifs with hq
      · dsimp only [compQueries]
        rw [exprOpW_opQInd_eq_zero_of_qFree tbl e hq, compQueries_liftC_eq I E tbl stbl b]; omega
      · dsimp only [compQueries]
        rw [compQueries_liftE_eq, compQueries_renameM, compQueries_liftC_eq I E tbl stbl b]; omega
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftC, compOpW, compSQWeight]
      split_ifs with hq
      · simp only [Bool.and_eq_true] at hq
        dsimp only [compQueries]
        rw [exprOpW_opQInd_eq_zero_of_qFree tbl l hq.1, exprOpW_opQInd_eq_zero_of_qFree tbl mk hq.2,
          compQueries_liftC_eq I E tbl stbl p]; omega
      · dsimp only [compQueries]
        rw [compQueries_liftE_eq, compQueries_renameM, compQueries_renameM,
          compQueries_liftE_eq, compQueries_liftC_eq I E tbl stbl p]; omega
  | _, _, .foldM _ l z f => by
      dsimp only [liftC, compOpW, compSQWeight]
      split_ifs with hq
      · simp only [Bool.and_eq_true] at hq
        dsimp only [compQueries]
        rw [exprOpW_opQInd_eq_zero_of_qFree tbl l hq.1, exprOpW_opQInd_eq_zero_of_qFree tbl z hq.2,
          compQueries_liftC_eq I E tbl stbl f]; omega
      · dsimp only [compQueries, Comp.wk1]
        rw [compQueries_liftE_eq, compQueries_renameM, compQueries_renameM,
          compQueries_liftE_eq, compQueries_liftC_eq I E tbl stbl f]; omega

theorem compOpW_compilePureComp_eq {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opW₂ : O₂.Op → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compOpW opW₂ (compilePureComp M c) =
        compOpW (fun o => exprOpW opW₂ (M.opMacro o)) c +
          compSQWeight (fun s => compOpW opW₂ (M.sampMacro s))
            (fun g => compOpW opW₂ (M.queryMacro g)) c := by
  intro Γ t c
  induction c with
  | ret e =>
      dsimp only [compilePureComp, compOpW, compSQWeight]
      rw [TightAdviceCore.exprOpW_compilePureExpr, Nat.add_zero]
  | bind c k ihc ihk =>
      dsimp only [compilePureComp, compOpW, compSQWeight]; rw [ihc, ihk]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      dsimp only [compilePureComp, compOpW, compSQWeight]
      rw [TightAdviceCore.exprOpW_compilePureExpr, ihc, ihd]; omega
  | sample s e =>
      dsimp only [compilePureComp, compWkTop1, compOpW, compSQWeight]
      rw [TightAdviceCore.exprOpW_compilePureExpr, TightAdviceCore.compOpW_renameM]
  | query g e =>
      dsimp only [compilePureComp, compWkTop1, compOpW, compSQWeight]
      rw [TightAdviceCore.exprOpW_compilePureExpr, TightAdviceCore.compOpW_renameM]
  | iter _ e b ih | findM _ e b ih | anyM _ e b ih | mapM _ e b ih =>
      dsimp only [compilePureComp, compOpW, compSQWeight]
      rw [TightAdviceCore.exprOpW_compilePureExpr, ih]; omega
  | consumeFirstM _ l p mk ih =>
      dsimp only [compilePureComp, compOpW, compSQWeight]
      rw [TightAdviceCore.exprOpW_compilePureExpr, TightAdviceCore.exprOpW_compilePureExpr, ih]; omega
  | foldM _ l z f ih =>
      dsimp only [compilePureComp, compOpW, compSQWeight]
      rw [TightAdviceCore.exprOpW_compilePureExpr, TightAdviceCore.exprOpW_compilePureExpr, ih]; omega

theorem compSQWeight_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (r : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compSQWeight sW qW (c.renameM r) = compSQWeight sW qW c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, _, .bind c k | _, _, _, _, .ite _ c k | _, _, _, _, .caseOpt _ c k
  | _, _, _, _, .caseSum _ c k => by
      dsimp only [Comp.renameM, compSQWeight]
      rw [compSQWeight_renameM sW qW _ c, compSQWeight_renameM sW qW _ k]
  | _, _, _, _, .iter _ _ b | _, _, _, _, .findM _ _ b | _, _, _, _, .anyM _ _ b
  | _, _, _, _, .mapM _ _ b | _, _, _, _, .consumeFirstM _ _ b _ | _, _, _, _, .foldM _ _ _ b =>
      compSQWeight_renameM sW qW _ b

theorem compSQWeight_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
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

theorem compSQWeight_add {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sW₁ sW₂ : I.smp.Samp → ℕ) (qW₁ qW₂ : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compSQWeight sW₁ qW₁ c + compSQWeight sW₂ qW₂ c =
        compSQWeight (fun s => sW₁ s + sW₂ s) (fun g => qW₁ g + qW₂ g) c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [compSQWeight]
      rw [← compSQWeight_add sW₁ sW₂ qW₁ qW₂ c, ← compSQWeight_add sW₁ sW₂ qW₁ qW₂ k]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compSQWeight_add sW₁ sW₂ qW₁ qW₂ b

theorem compSQWeight_compilePureComp_eq {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (sW₂ : I₂.smp.Samp → ℕ) (qW₂ : I₂.Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compSQWeight sW₂ qW₂ (compilePureComp M c) =
        compSQWeight (fun s => compSQWeight sW₂ qW₂ (M.sampMacro s))
          (fun g => compSQWeight sW₂ qW₂ (M.queryMacro g)) c := by
  intro Γ t c
  induction c with
  | ret _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [compilePureComp, compSQWeight]; rw [ih1, ih2]
  | sample s e =>
      dsimp only [compilePureComp, compWkTop1, compSQWeight]; rw [compSQWeight_renameM]; omega
  | query g e =>
      dsimp only [compilePureComp, compWkTop1, compSQWeight]; rw [compSQWeight_renameM]; omega
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

theorem compOpW_compilePureAuxComp_eq {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opW₂ : O₂.Op → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compOpW opW₂ (compilePureAuxComp M c) =
        compOpW (fun o => exprOpW opW₂ (M.opMacro o)) c +
          compSQWeight (fun s => compOpW opW₂ (M.sampMacro s))
            (fun g => compOpW opW₂ (M.queryMacro g)) c := by
  intro Γ t c
  induction c with
  | ret e =>
      dsimp only [compilePureAuxComp, compOpW, compSQWeight]
      rw [TightAdviceCore.exprOpW_compilePureAuxExpr, Nat.add_zero]
  | bind c k ihc ihk =>
      dsimp only [compilePureAuxComp, compOpW, compSQWeight]; rw [ihc, ihk]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      dsimp only [compilePureAuxComp, compOpW, compSQWeight]
      rw [TightAdviceCore.exprOpW_compilePureAuxExpr, ihc, ihd]; omega
  | sample s e =>
      dsimp only [compilePureAuxComp, callMacroAux, compOpW, compSQWeight]
      rw [TightAdviceCore.exprOpW_compilePureAuxExpr, TightAdviceCore.compOpW_renameM]
  | query g e =>
      dsimp only [compilePureAuxComp, callMacroAux, compOpW, compSQWeight]
      rw [TightAdviceCore.exprOpW_compilePureAuxExpr, TightAdviceCore.compOpW_renameM]
  | iter _ e b ih | findM _ e b ih | anyM _ e b ih | mapM _ e b ih =>
      dsimp only [compilePureAuxComp, compOpW, compSQWeight]
      rw [TightAdviceCore.exprOpW_compilePureAuxExpr, ih]; omega
  | consumeFirstM _ l p mk ih =>
      dsimp only [compilePureAuxComp, compOpW, compSQWeight]
      rw [TightAdviceCore.exprOpW_compilePureAuxExpr, TightAdviceCore.exprOpW_compilePureAuxExpr, ih]
      omega
  | foldM _ l z f ih =>
      dsimp only [compilePureAuxComp, compOpW, compSQWeight]
      rw [TightAdviceCore.exprOpW_compilePureAuxExpr, TightAdviceCore.exprOpW_compilePureAuxExpr, ih]
      omega

theorem compSQWeight_compilePureAuxComp_eq {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (sW₂ : I₂.smp.Samp → ℕ) (qW₂ : I₂.Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compSQWeight sW₂ qW₂ (compilePureAuxComp M c) =
        compSQWeight (fun s => compSQWeight sW₂ qW₂ (M.sampMacro s))
          (fun g => compSQWeight sW₂ qW₂ (M.queryMacro g)) c := by
  intro Γ t c
  induction c with
  | ret _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [compilePureAuxComp, compSQWeight]; rw [ih1, ih2]
  | sample s e =>
      dsimp only [compilePureAuxComp, callMacroAux, compSQWeight]; rw [compSQWeight_renameM]; omega
  | query g e =>
      dsimp only [compilePureAuxComp, callMacroAux, compSQWeight]; rw [compSQWeight_renameM]; omega
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

theorem compQueries_inlOpsC_f8 {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      compQueries (Fig8Compile.inlOpsC (O₂ := O₂) c) = compQueries c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [Fig8Compile.inlOpsC, compQueries]
      rw [compQueries_inlOpsC_f8 c, compQueries_inlOpsC_f8 k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQueries_inlOpsC_f8 b

theorem compQueries_inlOpsC_pt {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      compQueries (LiftCompileSessPt.inlOpsC (O₂ := O₂) c) = compQueries c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [LiftCompileSessPt.inlOpsC, compQueries]
      rw [compQueries_inlOpsC_pt c, compQueries_inlOpsC_pt k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQueries_inlOpsC_pt b

theorem compSQWeight_inlOpsC_f8 {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      compSQWeight sW qW (Fig8Compile.inlOpsC (O₂ := O₂) c) = compSQWeight sW qW c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [Fig8Compile.inlOpsC, compSQWeight]
      rw [compSQWeight_inlOpsC_f8 sW qW c, compSQWeight_inlOpsC_f8 sW qW k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compSQWeight_inlOpsC_f8 sW qW b

theorem compSQWeight_inlOpsC_pt {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      compSQWeight sW qW (LiftCompileSessPt.inlOpsC (O₂ := O₂) c) = compSQWeight sW qW c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [LiftCompileSessPt.inlOpsC, compSQWeight]
      rw [compSQWeight_inlOpsC_pt sW qW c, compSQWeight_inlOpsC_pt sW qW k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compSQWeight_inlOpsC_pt sW qW b

theorem compSQWeight_elimDynComp_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (DynIdBase.dynExtOps O) I Γ t),
      compSQWeight sW qW (elimDynComp L c) = compSQWeight sW qW c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [elimDynComp, compSQWeight]
      rw [compSQWeight_elimDynComp_eq L sW qW c, compSQWeight_elimDynComp_eq L sW qW k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      compSQWeight_elimDynComp_eq L sW qW b

theorem compOpW_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) (opW : O.Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compOpW opW (reSampC f c) = compOpW opW c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [reSampC, compOpW]
      rw [compOpW_reSampC_eq f opW c, compOpW_reSampC_eq f opW k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [reSampC, compOpW]
      rw [compOpW_reSampC_eq f opW b]

theorem compSQWeight_zero_one_eq_compQueries {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compSQWeight (fun _ => 0) (fun _ => 1) c = compQueries c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [compSQWeight, compQueries]
      rw [compSQWeight_zero_one_eq_compQueries c, compSQWeight_zero_one_eq_compQueries k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      compSQWeight_zero_one_eq_compQueries b

theorem exprOpW_elimDynExpr_zero {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (opW : O.Op → ℕ)
    (hSer : ∀ {Δ} (e : Expr O Δ _), exprOpW opW (L.mkPure .idKeySerialize e) = exprOpW opW e)
    (hCat : ∀ {Δ} (e : Expr O Δ _), exprOpW opW (L.mkPure (.bytesCat 33 33) e) = exprOpW opW e) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (DynIdBase.dynExtOps O) Γ t),
      exprOpW opW (elimDynExpr L e) =
        exprOpW (fun o : (DynIdBase.dynExtOps O).Op => match o with | Sum.inl o => opW o | Sum.inr _ => 0) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprOpW_elimDynExpr_zero L opW hSer hCat a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b => by
      dsimp only [elimDynExpr, exprOpW]
      rw [exprOpW_elimDynExpr_zero L opW hSer hCat a, exprOpW_elimDynExpr_zero L opW hSer hCat b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [elimDynExpr, exprOpW]
      rw [exprOpW_elimDynExpr_zero L opW hSer hCat a, exprOpW_elimDynExpr_zero L opW hSer hCat b,
        exprOpW_elimDynExpr_zero L opW hSer hCat c]
  | _, _, .op (Sum.inl o) a => by
      dsimp only [elimDynExpr, exprOpW]
      rw [exprOpW_elimDynExpr_zero L opW hSer hCat a]
  | _, _, .op (Sum.inr (.idKey isB)) a => by
      dsimp only [elimDynExpr, exprOpW]
      rw [exprOpW_elimDynExpr_zero L opW hSer hCat a]
      cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, exprOpW, Nat.add_zero, Nat.zero_add]
  | _, _, .op (Sum.inr (.lIds66 odd)) a => by
      dsimp only [elimDynExpr, exprOpW]
      rw [exprOpW_elimDynExpr_zero L opW hSer hCat a]
      erw [hCat]
      dsimp only [exprOpW]
      erw [hSer, hSer]
      cases odd <;> simp only [↓reduceIte, Bool.false_eq_true, exprOpW, Nat.add_zero, Nat.zero_add]

theorem compOpW_elimDynComp_zero {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (opW : O.Op → ℕ)
    (hSer : ∀ {Δ} (e : Expr O Δ _), exprOpW opW (L.mkPure .idKeySerialize e) = exprOpW opW e)
    (hCat : ∀ {Δ} (e : Expr O Δ _), exprOpW opW (L.mkPure (.bytesCat 33 33) e) = exprOpW opW e) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (DynIdBase.dynExtOps O) I Γ t),
      compOpW opW (elimDynComp L c) =
        compOpW (fun o : (DynIdBase.dynExtOps O).Op => match o with | Sum.inl o => opW o | Sum.inr _ => 0) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e =>
      exprOpW_elimDynExpr_zero L opW hSer hCat e
  | _, _, .bind c k => by
      dsimp only [elimDynComp, compOpW]
      rw [compOpW_elimDynComp_zero L opW hSer hCat c, compOpW_elimDynComp_zero L opW hSer hCat k]
  | _, _, .ite e c k | _, _, .caseOpt e c k | _, _, .caseSum e c k => by
      dsimp only [elimDynComp, compOpW]
      rw [exprOpW_elimDynExpr_zero L opW hSer hCat e,
        compOpW_elimDynComp_zero L opW hSer hCat c, compOpW_elimDynComp_zero L opW hSer hCat k]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [elimDynComp, compOpW]
      rw [exprOpW_elimDynExpr_zero L opW hSer hCat e, compOpW_elimDynComp_zero L opW hSer hCat b]
  | _, _, .consumeFirstM _ l b mk | _, _, .foldM _ l mk b => by
      dsimp only [elimDynComp, compOpW]
      rw [exprOpW_elimDynExpr_zero L opW hSer hCat l, exprOpW_elimDynExpr_zero L opW hSer hCat mk,
        compOpW_elimDynComp_zero L opW hSer hCat b]

theorem exprOpW_zero {S : Sig} {O : Ops S} {opW : O.Op → ℕ} (h : ∀ o, opW o = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprOpW opW e = 0 := by
  intro _ _ e; induction e <;> simp only [exprOpW, *, Nat.add_zero]

theorem compOpW_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {opW : O.Op → ℕ} (h : ∀ o, opW o = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compOpW opW c = 0 := by
  intro _ _ c; induction c <;> simp only [compOpW, exprOpW_zero h, *, Nat.add_zero]

theorem exprOpW_liftStaticE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (opW : (DynIdBase.dynExtOps O).Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      exprOpW opW (liftStaticE e) = exprOpW (fun o => opW (.inl o)) e := by
  intro _ _ e; induction e <;> simp only [liftStaticE, exprOpW, *]

theorem compOpW_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (opW : (DynIdBase.dynExtOps O).Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      compOpW opW (liftStaticC c) = compOpW (fun o => opW (.inl o)) c := by
  intro _ _ c; induction c <;> simp only [liftStaticC, compOpW, exprOpW_liftStaticE, *]

theorem compSQWeight_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      compSQWeight sW qW (liftStaticC c) = compSQWeight sW qW c := by
  intro _ _ c; induction c <;> simp only [liftStaticC, compSQWeight, *]

theorem compSQWeight_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compSQWeight (I := reSampI I f) sW qW (reSampC f c) = compSQWeight sW qW c := by
  intro _ _ c; induction c <;> simp only [reSampC, compSQWeight, *]

end CompQueriesTransfers

end Computational.Proofs.WordRAM.Session.TightAdviceSitesCore
