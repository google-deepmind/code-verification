/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg  -- proof-setup: allow-public-import PlainExt, PlainGen, QueryCountsOK appear in exported theorems
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import compileFsMulti{,DF}AtomicExt / routerQueryMacroExt appear in exported theorems
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import compileDynFig8Red / compileDynOuterDFRed appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fig8QC / ckaQC / prngQC / fsQC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import *_opCap QueryCodes appear in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Core  -- proof-setup: allow-public-import qfCompLen appears in exported dominance theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros  -- proof-setup: allow-public-import ckaCW / ckaOpL / ckaOpW / ckaSampL / sm* appear in exported dominance theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy  -- proof-setup: allow-public-import red1QSites / red1HSites appear in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros  -- proof-setup: allow-public-import MultiFsSrcBounds / routerQLenCap appear in exported dominance theorems
import Computational.Proofs.E2E.SessionAuthBridge
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWire
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LenGuard
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesList
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceMacro
import Computational.Proofs.WordRAM.Session.TightAdviceQC
import Computational.Proofs.WordRAM.Session.TightAdviceWeight

/-!
# Self-Contained Site-Counting Core for `Fig8` and `OuterDF` Reductions (`TightAdviceSitesFig8Core`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Provides the shared, self-contained `(advQuerySitesAux 0 p).length` and `(advHaltSitesAux 0 p).length`
upper-bound machinery for all `10` `Fig8` and all `7` `OuterDF` dynamic reductions compiled by
`compileDynFig8Red` and `compileDynOuterDFRed`:
1. **§1 Site-count equivalence:** `(advQuerySitesAux pc p).length = progQueryCount p` and
   `(advHaltSitesAux pc p).length = progHaltCount p`.
2. **§2 Pure-op `ExtCode` plainness:** extracts `PlainExt (compEMF ℓ Pt w)` from
   `CompPlainProg.plainExt_compFullEMFInst` and lifts across `ExtCode.sumInl` to `sessPureExtCode`.
3. **§3 Native phase codecs & `nativeRC`:** proves `PlainProg` for `dynFig8SmCodecCode`,
   `dynFig8SmDFCodecCode`, `initPCN`, `handlePCN`, and `finishPCN`.
4. **§4 Session `QueryCountsOK`:** proves `QueryCountsOK (reSampQC f qc) (fun _ => 1) (fun _ => 1)
   (fun _ => 0)` uniformly for `mkSessQueryCodeOfChal_opCap` across all 8 `Fig8`/`OuterDF`
   query codes (`fig8QC`, `ckaQC`, `prngQC`, `fsQC`, `dfSessQueryCode_opCap`,
   `ckaSessQueryCode_opCap`, `prngSessQueryCode_opCap`, `fsSessQueryCode_opCap`).
5. **§5 Master site-count bridge:** `compileDynFig8Red_sites_le` and `compileDynOuterDFRed_sites_le`
   bound `red1QSites R ≤ Q` and `red1HSites R ≤ Q + 3` directly from the AST query count
   `fig8RedQCount R₀ ≤ Q`.
6. **§6 AST query-count algebra, macro counts, and dominance lemmas:** transfers `compQCount`
   across `compilePureAuxComp`, `compilePureComp`, `dynFig8SingleRed`, `elimDynRed`, and
   `substQueryComp`; evaluates exact query counts for `smOpMacro`, `ckaOpMacro`, and
   `routerQueryMacroExt`; and proves universal dominance by `qfCompLen`, `ckaCW`, and
   `MultiFsSrcBounds`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (CKAOp CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.SM (SMOp SMSamp)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMCond RAMInstr RAMProgram RAMWordWindow)
open ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec Iface Ops SMTag SMTagDF Sig Ty
  UniformSamplerTag Var atomicFig8Ops atomicFsOps atomicPureOps atomicSessionOps atomicSig
  ckaTargetIface fig8SmCodec fig8SmCodecDF fig8SmIface fig8SmIfaceDF fsaeadHeaderIface
  prngTargetIface)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr aeadEncExpr appAux chainGenExpr
  ckaInitAExpr ckaInitBExpr ckaRecvExpr ckaSendExpr defaultEExpr eqEExpr eqMExpr eqPtExpr
  fsInitRecvExpr fsInitSendExpr fsRecvExpr fsSendExpr idKeyLitExpr lamIExpr lctEqBody lPubOfExpr
  opGrp opPtEncPk opPure opSym optBytesEqExpr optPtEqExpr pkLitExpr prngInitExpr prngUpExpr
  smBlankExpr smEqCtExpr unitsPowExpr)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compilePureComp
  compilePureExpr)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux guardRed)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed WireBij guardQ liftC liftE
  liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle callAdaptR
  callPureMacroAux compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaDFToFig8Adapters ckaToFig8Adapters
  fig8AdaptQ fig8AdaptQDF fig8AdaptR fig8AdaptRDF fig8SplitIn smDFToFig8Adapters smToFig8Adapters)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (ckaOpMacro ckaPureAuxBundle
  ckaSampMacro compileCkaAtomic compileCkaDFAtomic compileFsAtomic compileFsDFAtomic
  compilePrngAtomic compilePrngDFAtomic compileSmAtomic compileSmDFAtomic fig8CkaOpsShallow
  fig8SmOpsShallow fsPureAuxBundle fsSampMacro prngPureAuxBundle prngSampMacro smDFPureAuxBundle
  smDFSampMacro smOpMacro smPureAuxBundle smSampMacro)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (callBinaryComp exprWk1
  fsMultiPureAuxBundle fsMultiSampMacro initRouterStExpr liftEnv1 liftEnv2 liftEnvFold liftEnvFst
  liftEnvMk3 liftEnvPred2 realCrStep slotCrStep substExpr substNoQueryComp substQueryComp
  substQueryRed)
open Computational.Proofs.SessionCostedHalt (dummyFig8SmDFRed dummyFig8SmRed)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compMFTbl)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen compileExpr)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.InlineOps (withInlineE)
open Computational.Proofs.WordRAM.Compile.Interface (regHp)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardBlk)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode navSteps)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Compile.Phase (finLoadCode pairLoadCode regC regT regX serPreCode
  stStoreCode)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.Prims (storeSlot)
open Computational.Proofs.WordRAM.Compile.QueryG (qSeg1 regD regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (codeQueryN qSeg3N)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg (PlainExt PlainGen QueryCountsOK
  compilePhase_counts_le plainExt_compFullEMFInst plainExt_loopBase plainGen_atomicSampCodeR
  plainGen_compileExpr)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PlainProg isHaltInstr
  isMacroInstr isPlainInstr isQueryInstr plainProg_append plainProg_cons plainProg_counts_zero
  plainProg_nil progHaltCount progHaltCount_append progMacroCount progMacroCount_append
  progQueryCount progQueryCount_append)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds (compQW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compBaseMFTbl compFullEMF
  compFullTbl)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.Code (cpFrame loopC rdBase)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesComb (ndesOpt ndesOptCode ndesProd ndesSum ndesSumCode)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwCode)
open Computational.Proofs.WordRAM.Native.DesI (NDesI ndesBase)
open Computational.Proofs.WordRAM.Native.DesList (ndesList ndesListCode)
open Computational.Proofs.WordRAM.Native.DesTag (ndesTag ndesTagCode ntagCons ntagConsCode)
open Computational.Proofs.WordRAM.Native.Layout (Frame Lay TagLay)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nserBase nserBool nserNat nserOpt nserPrefixed
  nserProd nserSum nserUnit nwSerCode wrConstSeq)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPtDesCode)
open Computational.Proofs.WordRAM.Native.SessQuerySer (ckaChalSer curveOpDomSer fig8SmChalSer
  fig8SmDFChalSer flatSer fsaeadHeaderChalSer grpOpDomSer prefixedFlatSer prngChalSer ptDecDomSer
  ptEncDomSer samplePtDomSer sessDomSer spqrFlatOpDomSer symOpDomSer)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift dynExtOps elimDynComp elimDynExpr
  elimDynRed liftStaticC liftStaticE pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8SingleRed dynPureAuxBind
  dynPureAuxInit mkInitOnlyDynRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (aeadKDecExprExt aeadKEncExprExt
  aeadRDecExprExt aeadREncExprExt ckaDFToFig8AdaptersExt ckaToFig8AdaptersExt
  compileFsMultiAtomicExt compileFsMultiDFAtomicExt compilePureAuxRedLift
  dummyFsStage2AtomicProgExt fig8SplitInExt hybOpMacroExt initRealSessCompExt initSlotSessCompExt
  liftBaseSampExt liftFsCoinCompExt liftFsExprExt liftFsSlotCompExt liftNoQuerySlotCompExt
  liftSlotHybStepExt liftStaticRed multiMacroBundleExt prgZeroMacroBundleExt realChStepExt
  realCsStepExt realDlStepExt realIjStepExt realTrStepExt routerQueryMacroExt runLazyPubSessExt
  slotChStepExt slotCsStepExt slotDlStepExt slotIjStepExt slotOtccaImplExt slotSwMacroBundleExt
  slotTrStepExt swOpMacroExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynFig8Red compileDynOuterDFRed
  dynFig8SmCodecCode dynFig8SmDFCodecCode mkDynFig8RedParams mkDynOuterDFRedParams)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (codeQueryNPost f8ChalQC_at fsChalQC_at
  ndesListCap ndesNatCap ndesOptCap ndesProdCap ndesSumCap sLayPtCap sLayPtDesCodeCap)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileFig8Adv compileRedB_reSampR
  compileSessAdv dropSamplePtC fig8ToSessOps inlOpsC inlOpsE isSamplePt liftSessBaseRed ptStbl
  reSampEC sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8PureExtCode mkNativeChalQueryCode
  mkSessPrimTagCode mkSessQueryCodeOfChal mkSessRedParams reSampEC_sessBaseExtCodeC_eq reSampQC
  sessBaseExtCodeC sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (assoc5Code assoc6Code assocSumCode
  fig8SmDFQDesCode fig8SmQDesCode fig8SmRSerCode fig8SmRTSer fig8SmSer fig8StSer fig8StTailSer
  nwTSer4Code optRecvSer phaseDesAssoc5Code phaseDesAssoc6Code phaseDesCode tser4Opt tser4Prod
  tser4TblPrefixRest tser4UntaggedSum)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8QC fsQC prngQC)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (f8ChalQC_tight fsChalQC_tight
  mkSessQueryCodeOfChal_cap)
open Computational.Proofs.WordRAM.Session.FsExtCode (ExtCode.sumInl fsEMF0)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalQC_at)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (nativeRC_reSampR)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaSessQueryCode_opCap dfChalQC_tight
  dfSessQueryCode_opCap f8ChalQC_tight35 f8SessQueryCode_opCap fsSessQueryCode_opCap
  mkSessQueryCodeOfChal_opCap prngSessQueryCode_opCap)
open Computational.Proofs.WordRAM.Session.SpkExtCode (finishPCN handlePCN initPCN nativeRC)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (tightExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Core (exprQFree qfCompLen qfExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros (ckaCW ckaOpL ckaOpW ckaQOp
  ckaSampL ckaTOpL smDFQueryL smMOpL smQOp smQueryL smSampL smTOpL)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (compQWeight macroCompLen macroExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy (red1HSites red1QSites)
open Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros (MultiFsSrcBounds routerQLenCap)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (cWeight eWeight)

namespace Computational.Proofs.WordRAM.Session.TightAdviceSitesFig8Core

/-! ## §1. Equivalence of `advQuerySitesAux` / `advHaltSitesAux` and `progQueryCount` / `progHaltCount` -/

section SiteCountBridge

theorem advQuerySitesAux_length_eq_progQueryCount {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r), (advQuerySitesAux pc p).length = progQueryCount p
  | _, [] => rfl
  | pc, i :: tl => by
      have ih := advQuerySitesAux_length_eq_progQueryCount (pc + 1) tl
      cases i <;>
        simp only [advQuerySitesAux, progQueryCount, isQueryInstr, List.countP_cons,
          List.length_cons, ih, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

theorem advHaltSitesAux_length_eq_progHaltCount {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r), (advHaltSitesAux pc p).length = progHaltCount p
  | _, [] => rfl
  | pc, i :: tl => by
      have ih := advHaltSitesAux_length_eq_progHaltCount (pc + 1) tl
      cases i <;>
        simp only [advHaltSitesAux, progHaltCount, isHaltInstr, List.countP_cons,
          List.length_cons, ih, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

end SiteCountBridge

/-! ## §2. `PlainExt` for `compEMF` and `sessPureExtCode` -/

section PureExtPlain

theorem plainExt_compEMF (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hWin : RAMWordWindow w) :
    PlainExt (compEMF ℓ Pt w) := by
  have hFull := plainExt_compFullEMFInst ℓ Pt w hWin
  have hBase := plainExt_loopBase (atomicPureOps ℓ Pt)
  refine ⟨hBase.findB, hBase.anyB, hBase.mapB, hBase.foldrB, ?_⟩
  intro o ga la hga
  dsimp only [compEMF, Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE, withInlineE]
  cases h : compMFTbl ℓ Pt w o with
  | none => exact hBase.op o ga la hga
  | some io =>
      have hOp := hFull.op o ga la hga
      dsimp only [compFullEMFInst, compFullEMF,
        Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE, compFullTbl,
        compBaseMFTbl, withInlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse] at hOp
      rw [h] at hOp
      exact hOp

theorem plainExt_sumInl {S : Sig} {O₁ O₂ : Ops S} {E₁ : ExtCode O₁} (hE₁ : PlainExt E₁) :
    PlainExt (ExtCode.sumInl O₂ E₁) where
  findB := hE₁.findB
  anyB := hE₁.anyB
  mapB := hE₁.mapB
  foldrB := hE₁.foldrB
  op
    | .inl o, ga, la, hga => hE₁.op o ga la hga
    | .inr _, _, _, _ => fun _ _ _ => plainProg_nil

theorem plainExt_sessPureExtCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hWin : RAMWordWindow w) :
    PlainExt (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) :=
  plainExt_sumInl (plainExt_sumInl (plainExt_sumInl (plainExt_sumInl
    (plainExt_compEMF ℓ Pt w hWin))))

end PureExtPlain

/-! ## §3. `PlainProg` for Native `NDesI`, `NDesCap`, `NSerI`, `TSer4`, Phase Codecs, & `nativeRC` -/

section NativePlainProg

private abbrev nRegs := Computational.Proofs.WordRAM.Compile.Interface.numRegs

private theorem plainProg_app {r : ℕ} {p q : RAMProgram r} (hp : PlainProg p) (hq : PlainProg q) :
    PlainProg (p ++ q) := plainProg_append.mpr ⟨hp, hq⟩

private theorem plainProg_cons' {r : ℕ} {i : RAMInstr r} {p : RAMProgram r}
    (hi : isPlainInstr i = true) (hp : PlainProg p) : PlainProg (i :: p) :=
  plainProg_cons.mpr ⟨hi, hp⟩

private theorem plainProg_flatMap {r : ℕ} {α : Type} (l : List α) (f : α → RAMProgram r)
    (hf : ∀ x ∈ l, PlainProg (f x)) : PlainProg (l.flatMap f) := by
  simp only [PlainProg, List.all_flatMap, List.all_eq_true] at hf ⊢
  exact hf

private theorem plainProg_iteC {cnd : RAMCond nRegs} {o : ℕ}
    {el th : ℕ → List (RAMInstr nRegs)}
    (hel : ∀ o', PlainProg (el o')) (hth : ∀ o', PlainProg (th o')) :
    PlainProg (iteC cnd o el th) := by
  unfold iteC
  exact plainProg_cons' rfl (plainProg_app (hel _) (plainProg_cons' rfl (hth _)))

private theorem plainProg_loopC {cnd : RAMCond nRegs} {o : ℕ}
    {body : ℕ → List (RAMInstr nRegs)} (hb : ∀ o', PlainProg (body o')) :
    PlainProg (loopC cnd o body) := by
  unfold loopC
  exact plainProg_cons' rfl (plainProg_app (hb _) rfl)

private theorem plainProg_cpFrame (fr : Frame) (o : ℕ) : PlainProg (cpFrame fr o) := by
  induction fr generalizing o with
  | fixed _ => rfl
  | listFixed _ => rfl
  | seq _ _ ihf ihg =>
      unfold cpFrame
      exact plainProg_app (ihf o) (ihg _)

private theorem plainProg_navCode (π : List Bool) : PlainProg (navCode π) := by
  unfold navCode navSteps
  refine plainProg_cons' rfl (plainProg_flatMap π _ fun b _ => ?_)
  cases b <;> rfl

private theorem plainProg_wrConstSeq (lenR : Fin nRegs) (bs : List Bool) (o : ℕ) :
    PlainProg (wrConstSeq lenR bs o) := by
  induction bs generalizing o with
  | nil => rfl
  | cons b _ ih =>
      unfold wrConstSeq
      exact plainProg_app (by cases b <;> rfl) (ih _)

mutual
private theorem plainProg_ndes {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) : ∀ {t : Ty S} (L : Lay t) (hL : LayW w L) (o : ℕ),
    PlainProg ((ndes w enc hw L hL).code o)
  | _, .unit, _, _ => rfl
  | _, .bool, _, _ => rfl
  | _, .nat, _, _ => rfl
  | _, .natFix _, _, _ => rfl
  | _, .base _ fr, _, _ => by
      dsimp only [ndes, ndesBase, rdBase]
      exact plainProg_app (plainProg_cons' rfl (plainProg_app (plainProg_cpFrame fr _) rfl)) rfl
  | _, .opt L, hL, _ => by
      dsimp only [ndes, ndesOpt, ndesOptCode]
      exact plainProg_app rfl (plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hL _) rfl))
        (fun _ => rfl))
  | _, .sum L M, hLM, _ => by
      dsimp only [ndes, ndesSum, ndesSumCode]
      exact plainProg_app rfl (plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw M hLM.2 _) rfl))
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hLM.1 _) rfl)))
  | _, .prod L M, hLM, _ => by
      dsimp only [ndes, ndesProd]
      exact plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hLM.1 _)
        (plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw M hLM.2 _) rfl)))
  | _, .list L, hL, _ => by
      dsimp only [ndes, ndesList, ndesListCode]
      exact plainProg_app rfl (plainProg_app rfl (plainProg_cons' rfl
        (plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hL _)
          (plainProg_app rfl (plainProg_app rfl (plainProg_cons' rfl rfl)))))))
  | _, .tag T, hT, _ => by
      dsimp only [ndes, ndesTag, ndesTagCode]
      exact plainProg_app rfl (plainProg_app rfl (plainProg_ntag w enc hw T hT.2 _))

private theorem plainProg_ntag {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) : ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T) (o : ℕ),
    PlainProg ((ntag w enc hw T hT).code o)
  | _, .one L, hL, o => plainProg_ndes w enc hw L hL o
  | _, .cons L T, hLT, _ => by
      dsimp only [ntag, ntagCons, ntagConsCode]
      exact plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_ntag w enc hw T hLT.2 _) rfl))
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hLT.1 _) rfl))
end

private theorem plainProg_sLayPtDesCode {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : ℕ) :
    PlainProg (sLayPtDesCode w hw t h o) := by
  dsimp only [sLayPtDesCode, nwCode]
  exact plainProg_app rfl (plainProg_app (plainProg_ndes w _ hw _ _ _) rfl)

private theorem plainProg_sLayPtCap {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) : ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : ℕ),
    PlainProg ((sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).code o)
  | .unit, _, _ => rfl
  | .bool, _, _ => rfl
  | .base b, h, o => by
      dsimp only [sLayPtCap, Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.NDesCap.ofNDesI]
      exact plainProg_ndes w _ hw _ _ o
  | .nat, _, _ => by
      dsimp only [sLayPtCap, ndesNatCap]
      exact plainProg_app (plainProg_app rfl rfl) rfl
  | .prod t u, h, _ => by
      dsimp only [sLayPtCap, ndesProdCap]
      exact plainProg_app rfl (plainProg_app (plainProg_sLayPtCap hw t h.1 _)
        (plainProg_app rfl (plainProg_app (plainProg_sLayPtCap hw u h.2 _) rfl)))
  | .opt t, h, _ => by
      dsimp only [sLayPtCap, ndesOptCap]
      exact plainProg_app rfl (plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_sLayPtCap hw t h _) rfl))
        (fun _ => rfl))
  | .sum t u, h, _ => by
      dsimp only [sLayPtCap, ndesSumCap]
      exact plainProg_app rfl (plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_sLayPtCap hw u h.2 _) rfl))
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_sLayPtCap hw t h.1 _) rfl)))
  | .list t, h, _ => by
      dsimp only [sLayPtCap, ndesListCap]
      exact plainProg_app rfl (plainProg_app rfl (plainProg_cons' rfl
        (plainProg_app rfl (plainProg_app (plainProg_sLayPtCap hw t h _)
          (plainProg_app rfl (plainProg_app rfl (plainProg_cons' rfl rfl)))))))
  | .tbl _, h, _ => h.elim

private theorem plainProg_sLayPtDesCodeCap {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : ℕ) :
    PlainProg (sLayPtDesCodeCap w hw capNat t h o) := by
  dsimp only [sLayPtDesCodeCap]
  exact plainProg_app rfl (plainProg_app (plainProg_sLayPtCap hw t h _) rfl)

private theorem plainProg_sessFlatSer {S : Sig} [ReductionDsl.SigCodec S] {w : ℕ}
    {lenR : Fin nRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : Computational.Proofs.WordRAM.Native.SessQuerySer.tyFlat t = true)
      (π : List Bool) (o : ℕ),
      PlainProg ((flatSer (w := w) h13 t ht π).code o)
  | .base _, _, π, _ => plainProg_app (plainProg_navCode π) (plainProg_cons' rfl rfl)
  | .unit, _, _, _ => rfl
  | .bool, _, π, _ => plainProg_app (plainProg_navCode π) (plainProg_cons' rfl rfl)
  | .nat, _, π, _ => plainProg_app (plainProg_navCode π) (plainProg_cons' rfl rfl)
  | .opt t, ht, π, _ =>
      plainProg_app (plainProg_navCode π) (plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_sessFlatSer h13 t ht (π ++ [false]) _))
        (fun _ => rfl))
  | .prod t u, ht, π, o =>
      plainProg_app (plainProg_sessFlatSer h13 t (Bool.and_eq_true_iff.1 ht).1 (π ++ [false]) o)
        (plainProg_sessFlatSer h13 u (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _)
  | .sum t u, ht, π, _ =>
      plainProg_app (plainProg_navCode π) (plainProg_cons' rfl (plainProg_iteC
        (fun _ => plainProg_app rfl
          (plainProg_sessFlatSer h13 u (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _))
        (fun _ => plainProg_app rfl
          (plainProg_sessFlatSer h13 t (Bool.and_eq_true_iff.1 ht).1 (π ++ [true]) _))))
  | .list _, ht, _, _ => Bool.noConfusion ht
  | .tbl _, ht, _, _ => Bool.noConfusion ht

private theorem plainProg_prefixedFlatSer {S : Sig} [ReductionDsl.SigCodec S] {w : ℕ}
    {lenR : Fin nRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S)
    (ht : Computational.Proofs.WordRAM.Native.SessQuerySer.tyFlat t = true) (o : ℕ) :
    PlainProg ((prefixedFlatSer (w := w) h13 pre t ht).code o) :=
  plainProg_app (plainProg_wrConstSeq lenR pre o) (plainProg_sessFlatSer h13 t ht [] _)

private theorem plainProg_nwSerCode {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin nRegs} {t : Ty S}
    (S0 : NSerI w enc lenR t []) (src : Fin nRegs) (o : ℕ)
    (hS : ∀ o', PlainProg (S0.code o')) :
    PlainProg (nwSerCode S0 src o) := by
  dsimp only [nwSerCode]
  exact plainProg_app rfl (plainProg_app (hS _) rfl)

private theorem plainProg_phaseDesCode {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : ℕ) :
    PlainProg (phaseDesCode w hw t h o) := by
  dsimp only [phaseDesCode]
  exact plainProg_app rfl (plainProg_cons' rfl (plainProg_sLayPtDesCode hw t h _))

private theorem plainProg_assocSumCode (o : ℕ) : PlainProg (assocSumCode o) := by
  dsimp only [assocSumCode,
    Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.assocSumInrArm,
    Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.assocSumInlArm,
    Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.assocSumInlInrArm]
  exact plainProg_app rfl (plainProg_iteC (fun _ => rfl)
    (fun _ => plainProg_app rfl (plainProg_iteC (fun _ => rfl) (fun _ => rfl))))

private theorem plainProg_fig8SmQDesCode {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (o : ℕ) : PlainProg (fig8SmQDesCode (ℓ := ℓ) (Pt := Pt) w hw o) := by
  dsimp only [fig8SmQDesCode, phaseDesAssoc5Code, assoc5Code]
  exact plainProg_app rfl (plainProg_app rfl
    (plainProg_app (plainProg_sLayPtDesCode hw _ _ _)
      (plainProg_app (plainProg_assocSumCode _)
        (plainProg_app (plainProg_assocSumCode _) (plainProg_assocSumCode _)))))

private theorem plainProg_fig8SmDFQDesCode {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (o : ℕ) : PlainProg (fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w hw o) := by
  dsimp only [fig8SmDFQDesCode, phaseDesAssoc6Code, assoc6Code]
  exact plainProg_app rfl (plainProg_app rfl
    (plainProg_app (plainProg_sLayPtDesCode hw _ _ _)
      (plainProg_app (plainProg_assocSumCode _)
        (plainProg_app (plainProg_assocSumCode _)
          (plainProg_app (plainProg_assocSumCode _) (plainProg_assocSumCode _))))))

private theorem plainProg_optRecvSer {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (o : ℕ) :
    PlainProg ((optRecvSer (ℓ := ℓ) (Pt := Pt) w).code o) := by
  dsimp only [optRecvSer, Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.tserOpt,
    Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fsRecvStTSer,
    Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.tserProd,
    Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.tserList,
    Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.flatNSer]
  refine plainProg_app (plainProg_navCode _) (plainProg_iteC (fun _ => ?_) (fun _ => rfl))
  refine plainProg_app rfl (plainProg_app (plainProg_sessFlatSer _ _ _ _ _)
    (plainProg_app (plainProg_sessFlatSer _ _ _ _ _) ?_))
  refine plainProg_app (plainProg_navCode _) (plainProg_app rfl (plainProg_app
    (plainProg_loopC fun _ => ?_) rfl))
  dsimp only [Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.tserListStep]
  exact plainProg_app rfl (plainProg_app (plainProg_sessFlatSer _ _ _ _ _) rfl)

private theorem plainProg_tser4TblPrefixRest {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {u tA tB : Ty S}
    (Sopt : Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.TSerI w enc regQ u [])
    (Srest : NSerI w enc regQ (.prod tA (.prod tB .nat)) []) (π : List Bool) (o : ℕ)
    (hOpt : ∀ o', PlainProg (Sopt.code o')) (hRest : ∀ o', PlainProg (Srest.code o')) :
    PlainProg ((tser4TblPrefixRest Sopt Srest π).code o) := by
  dsimp only [tser4TblPrefixRest]
  refine plainProg_app (plainProg_navCode _) (plainProg_app rfl (plainProg_app
    (plainProg_loopC fun _ => ?_) (plainProg_app rfl (plainProg_cons' rfl (hRest _)))))
  dsimp only [Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.tblPrefixStep]
  exact plainProg_app rfl (plainProg_app rfl (plainProg_app rfl (plainProg_app (hOpt _) rfl)))

private theorem plainProg_tser4Prod {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin nRegs} {t u : Ty S} {π : List Bool}
    {h13 : 13 ≤ lenR.val} {A : NSerI w enc lenR t (π ++ [false])}
    {B : Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.TSer4 w enc lenR u (π ++ [true])}
    (hA : ∀ o, PlainProg (A.code o)) (hB : ∀ o, PlainProg (B.code o)) (o : ℕ) :
    PlainProg ((tser4Prod h13 A B).code o) :=
  plainProg_app (hA o) (hB _)

private theorem plainProg_tser4Opt {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin nRegs} {t : Ty S} {π : List Bool}
    {h13 : 13 ≤ lenR.val}
    {A : Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.TSer4 w enc lenR t (π ++ [false])}
    (hA : ∀ o, PlainProg (A.code o)) (o : ℕ) :
    PlainProg ((tser4Opt h13 A).code o) :=
  plainProg_app (plainProg_navCode _) (plainProg_iteC (fun _ => plainProg_app rfl (hA _))
    (fun _ => rfl))

private theorem plainProg_tser4UntaggedSum {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin nRegs} {t u : Ty S} {π : List Bool}
    {h13 : 13 ≤ lenR.val}
    {A : Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.TSer4 w enc lenR t (π ++ [true])}
    {B : Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.TSer4 w enc lenR u (π ++ [true])}
    (hA : ∀ o, PlainProg (A.code o)) (hB : ∀ o, PlainProg (B.code o)) (o : ℕ) :
    PlainProg ((tser4UntaggedSum h13 A B).code o) :=
  plainProg_app (plainProg_navCode _) (plainProg_cons' rfl (plainProg_iteC hB hA))

private theorem plainProg_flatNSer {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (t : Ty (atomicSig ℓ Pt)) (h : Computational.Proofs.WordRAM.Native.SessQuerySer.tyFlat t = true)
    (π : List Bool) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.flatNSer
      (ℓ := ℓ) (Pt := Pt) w t h π).code o) :=
  plainProg_sessFlatSer _ _ _ _ _

private theorem plainProg_ofTSerI_ofNSerI_flat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (t : Ty (atomicSig ℓ Pt)) (h : Computational.Proofs.WordRAM.Native.SessQuerySer.tyFlat t = true)
    (π : List Bool) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.ofTSerI
      (Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.ofNSerI
        (Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.flatNSer
          (ℓ := ℓ) (Pt := Pt) w t h π))).code o) :=
  plainProg_sessFlatSer _ _ _ _ _

private theorem plainProg_fig8SmRSerCode {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (o : ℕ) :
    PlainProg (fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w o) := by
  dsimp only [fig8SmRSerCode, nwTSer4Code]
  refine plainProg_app rfl (plainProg_app rfl ?_)
  dsimp only [fig8SmRTSer, fig8StSer, fig8StTailSer]
  refine plainProg_tser4UntaggedSum
    (plainProg_ofTSerI_ofNSerI_flat _ rfl _)
    (plainProg_tser4UntaggedSum
      (plainProg_ofTSerI_ofNSerI_flat _ rfl _)
      (plainProg_tser4Opt (plainProg_tser4Prod
        (plainProg_flatNSer _ rfl _)
        (plainProg_tser4Prod
          (plainProg_flatNSer _ rfl _)
          (plainProg_tser4Prod
            (plainProg_flatNSer _ rfl _)
            (fun o' => plainProg_tser4TblPrefixRest
              (optRecvSer (ℓ := ℓ) (Pt := Pt) w)
              (Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.flatNSer
                (ℓ := ℓ) (Pt := Pt) w
                (Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8StRestT ℓ Pt)
                rfl []) _ o'
              (plainProg_optRecvSer (ℓ := ℓ) (Pt := Pt) (w := w))
              (plainProg_flatNSer _ rfl _))))))) _

private theorem plainProg_fig8SmSer {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (t : Ty (atomicSig ℓ Pt)) (o : ℕ) :
    PlainProg (fig8SmSer (ℓ := ℓ) (Pt := Pt) w t o) := by
  cases t with
  | unit => exact plainProg_nwSerCode _ regX o (plainProg_sessFlatSer _ .unit rfl [])
  | bool => exact plainProg_nwSerCode _ regX o (plainProg_sessFlatSer _ .bool rfl [])
  | nat | base _ | prod _ _ | sum _ _ | opt _ | list _ | tbl _ =>
      exact plainProg_fig8SmRSerCode o

private theorem plainProg_dynFig8SmCodecCode_des {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (tD tS : ℕ) (t : Ty (atomicSig ℓ Pt)) (o : ℕ) :
    PlainProg ((dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).des t o) := by
  dsimp only [dynFig8SmCodecCode]
  split
  · exact plainProg_phaseDesCode hw .unit trivial o
  · exact plainProg_phaseDesCode hw .bool trivial o
  · exact plainProg_phaseDesCode hw _ _ o
  · exact plainProg_fig8SmQDesCode hw o

private theorem plainProg_dynFig8SmDFCodecCode_des {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (tD tS : ℕ) (t : Ty (atomicSig ℓ Pt)) (o : ℕ) :
    PlainProg ((dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).des t o) := by
  dsimp only [dynFig8SmDFCodecCode]
  split
  · exact plainProg_phaseDesCode hw .unit trivial o
  · exact plainProg_phaseDesCode hw .bool trivial o
  · exact plainProg_phaseDesCode hw _ _ o
  · exact plainProg_fig8SmDFQDesCode hw o

private theorem plainProg_initPCN {S : Sig} (cc : CodecCode S) (FB HB dst room xMax lB : ℕ)
    (Xt At : Ty S) (hD : ∀ o, PlainProg (cc.des Xt o)) (hS : ∀ o, PlainProg (cc.ser At o)) :
    PlainProg (initPCN cc FB HB dst room xMax lB Xt At).pre ∧
    PlainProg (initPCN cc FB HB dst room xMax lB Xt At).suf := by
  dsimp only [initPCN]
  exact ⟨plainProg_app rfl (plainProg_app (hD _) rfl),
    plainProg_app rfl (plainProg_app rfl (hS _))⟩

private theorem plainProg_handlePCN {S : Sig} (cc : CodecCode S) (FB dst room xMax lB : ℕ)
    (Qt Rt : Ty S) (hD : ∀ o, PlainProg (cc.des Qt o)) (hS : ∀ o, PlainProg (cc.ser Rt o)) :
    PlainProg (handlePCN cc FB dst room xMax lB Qt Rt).pre ∧
    PlainProg (handlePCN cc FB dst room xMax lB Qt Rt).suf := by
  dsimp only [handlePCN]
  exact ⟨plainProg_app (hD _) rfl, plainProg_app rfl (plainProg_app rfl (hS _))⟩

private theorem plainProg_finishPCN {S : Sig} (cc : CodecCode S) (FB dst room xMax lB : ℕ)
    (Bt Ot : Ty S) (hD : ∀ o, PlainProg (cc.des Bt o)) (hS : ∀ o, PlainProg (cc.ser Ot o)) :
    PlainProg (finishPCN cc FB dst room xMax lB Bt Ot).pre ∧
    PlainProg (finishPCN cc FB dst room xMax lB Bt Ot).suf := by
  dsimp only [finishPCN]
  exact ⟨plainProg_app (hD _) rfl, plainProg_app rfl (plainProg_app rfl (hS _))⟩

end NativePlainProg

/-! ## §4. `QueryCountsOK (fun _ => 1) (fun _ => 1) (fun _ => 0)` for All Session Query Codes -/

section SessionQueryCounts

private theorem counts_pqLenGuardBlk (B o : ℕ) :
    progQueryCount (pqLenGuardBlk B o) = 0 ∧
    progHaltCount (pqLenGuardBlk B o) = 1 ∧
    progMacroCount (pqLenGuardBlk B o) = 0 := by
  dsimp only [pqLenGuardBlk, lenGuardBlk]
  exact ⟨rfl, rfl, rfl⟩

private theorem counts_codeQueryN_pqGuard {serC desC : ℕ → List (RAMInstr nRegs)} {B lS : ℕ}
    (hS : ∀ o, PlainProg (serC o)) (hD : ∀ o, PlainProg (desC o)) (offs : List ℕ) (dst o : ℕ) :
    progQueryCount (codeQueryN serC (pqLenGuardBlk B) desC lS 5 offs dst o) ≤ 1 ∧
    progHaltCount (codeQueryN serC (pqLenGuardBlk B) desC lS 5 offs dst o) ≤ 1 ∧
    progMacroCount (codeQueryN serC (pqLenGuardBlk B) desC lS 5 offs dst o) ≤ 0 := by
  obtain ⟨s1, s2, s3⟩ := plainProg_counts_zero (hS (o + 4))
  obtain ⟨g1, g2, g3⟩ := counts_pqLenGuardBlk B (o + 4 + lS + 1)
  obtain ⟨d1, d2, d3⟩ := plainProg_counts_zero (hD (o + 4 + lS + 1 + 5 + 4))
  obtain ⟨q1_1, q1_2, q1_3⟩ := plainProg_counts_zero (p := qSeg1 (offs.headD 0)) rfl
  obtain ⟨q3_1, q3_2, q3_3⟩ := plainProg_counts_zero (p := qSeg3N) rfl
  obtain ⟨st1, st2, st3⟩ := plainProg_counts_zero (p := storeSlot regX regD dst) rfl
  have hqq : progQueryCount [RAMInstr.query (r := nRegs) regHp regQ regC regT] = 1 := rfl
  have hqh : progHaltCount [RAMInstr.query (r := nRegs) regHp regQ regC regT] = 0 := rfl
  have hqm : progMacroCount [RAMInstr.query (r := nRegs) regHp regQ regC regT] = 0 := rfl
  simp only [codeQueryN, progQueryCount_append, progHaltCount_append, progMacroCount_append]
  omega

private theorem counts_codeQueryNPost_pqGuard {serC desC : ℕ → List (RAMInstr nRegs)}
    {postGen : Gen} {B lS lD : ℕ}
    (hS : ∀ o, PlainProg (serC o)) (hD : ∀ o, PlainProg (desC o)) (hP : PlainGen postGen)
    (offs : List ℕ) (dst o : ℕ) :
    progQueryCount (codeQueryNPost serC (pqLenGuardBlk B) desC postGen lS 5 lD offs dst o) ≤ 1 ∧
    progHaltCount (codeQueryNPost serC (pqLenGuardBlk B) desC postGen lS 5 lD offs dst o) ≤ 1 ∧
    progMacroCount (codeQueryNPost serC (pqLenGuardBlk B) desC postGen lS 5 lD offs dst o) ≤ 0 := by
  obtain ⟨c1, c2, c3⟩ := counts_codeQueryN_pqGuard (B := B) (lS := lS) hS hD offs (dst + 1) o
  obtain ⟨p1, p2, p3⟩ := plainProg_counts_zero (hP [dst + 1] (dst + 2) (o + (lS + 5 + lD + 12)))
  obtain ⟨f1, f2, f3⟩ := plainProg_counts_zero (p := copyFin (dst + 2) dst) rfl
  simp only [codeQueryNPost, progQueryCount_append, progHaltCount_append, progMacroCount_append]
  omega

private theorem counts_mkSessPrimTagCode {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    {g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag}
    (S0 : NSerI w (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt) regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hcod : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).NoTbl)
    (hS0 : ∀ o, PlainProg (S0.code o)) (offs : List ℕ) (dst o : ℕ) :
    progQueryCount ((mkSessPrimTagCode hI w hw0 cap S0 hcod).1 offs dst o) ≤ 1 ∧
    progHaltCount ((mkSessPrimTagCode hI w hw0 cap S0 hcod).1 offs dst o) ≤ 1 ∧
    progMacroCount ((mkSessPrimTagCode hI w hw0 cap S0 hcod).1 offs dst o) ≤ 0 :=
  counts_codeQueryN_pqGuard (fun o' => plainProg_nwSerCode S0 regX o' hS0)
    (plainProg_sLayPtDesCode hw0 _ hcod) offs dst o

private theorem queryCountsOK_mkSessQueryCodeOfChal {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (chalQC : QueryCode I) (hChal : QueryCountsOK chalQC (fun _ => 1) (fun _ => 1) (fun _ => 0)) :
    QueryCountsOK (mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hI w hw0 cap chalQC)
      (fun _ => 1) (fun _ => 1) (fun _ => 0) := by
  have hAll : ∀ g offs dst o,
      progQueryCount ((mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hI w hw0 cap chalQC).gQ g offs dst o) ≤ 1 ∧
      progHaltCount ((mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hI w hw0 cap chalQC).gQ g offs dst o) ≤ 1 ∧
      progMacroCount ((mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hI w hw0 cap chalQC).gQ g offs dst o) ≤ 0 := by
    intro g offs dst o
    rcases g with ⟨op, hop⟩ | ⟨s, hs⟩ | g₀
    · rcases op with (((p | (⟨⟩ | o')) | o') | (⟨⟩ | o')) | o'
      · exact nomatch hop
      · dsimp only [mkSessQueryCodeOfChal]
        exact counts_mkSessPrimTagCode hI hw0 _ _
          (plainProg_prefixedFlatSer _ _ _ _) offs dst o
      · dsimp only [mkSessQueryCodeOfChal]
        exact counts_mkSessPrimTagCode hI hw0 _ _
          (plainProg_prefixedFlatSer _ _ _ _) offs dst o
      · dsimp only [mkSessQueryCodeOfChal]
        exact counts_mkSessPrimTagCode hI hw0 _ _
          (plainProg_prefixedFlatSer _ _ _ _) offs dst o
      · dsimp only [mkSessQueryCodeOfChal]
        exact counts_mkSessPrimTagCode hI hw0 _ _
          (plainProg_prefixedFlatSer _ _ _ _) offs dst o
      · cases o' <;> (
          dsimp only [mkSessQueryCodeOfChal]
          exact counts_mkSessPrimTagCode hI hw0 _ _
            (plainProg_prefixedFlatSer _ _ _ _) offs dst o)
      · dsimp only [mkSessQueryCodeOfChal]
        split_ifs
        · exact counts_mkSessPrimTagCode hI hw0 _ _
            (plainProg_prefixedFlatSer _ _ _ _) offs dst o
        · exact ⟨Nat.zero_le 1, Nat.zero_le 1, le_rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · dsimp only [mkSessQueryCodeOfChal]
        exact counts_mkSessPrimTagCode hI hw0 _ _
          (plainProg_prefixedFlatSer _ _ _ _) offs dst o
    · exact ⟨hChal.q_le g₀ offs dst o, hChal.h_le g₀ offs dst o, hChal.m_le g₀ offs dst o⟩
  exact ⟨fun g offs dst o => (hAll g offs dst o).1,
    fun g offs dst o => (hAll g offs dst o).2.1,
    fun g offs dst o => (hAll g offs dst o).2.2⟩

theorem queryCountsOK_reSampQC {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) (qc : QueryCode I) (qQ qH qM : I.Tag → ℕ)
    (h : QueryCountsOK qc qQ qH qM) :
    QueryCountsOK (reSampQC f qc) qQ qH qM :=
  ⟨h.q_le, h.h_le, h.m_le⟩

theorem queryCountsOK_mkSessQueryCodeOfChal_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (chalQC : QueryCode I)
    (hChal : QueryCountsOK chalQC (fun _ => 1) (fun _ => 1) (fun _ => 0)) :
    QueryCountsOK (mkSessQueryCodeOfChal_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hI w hw0 capOp chalQC)
      (fun _ => 1) (fun _ => 1) (fun _ => 0) :=
  ⟨fun g offs dst o => by
      dsimp only [mkSessQueryCodeOfChal_opCap, mkSessQueryCodeOfChal_cap]
      exact (queryCountsOK_mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI hw0 chalQC hChal).q_le g offs dst o,
   fun g offs dst o => by
      dsimp only [mkSessQueryCodeOfChal_opCap, mkSessQueryCodeOfChal_cap]
      exact (queryCountsOK_mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI hw0 chalQC hChal).h_le g offs dst o,
   fun g offs dst o => by
      dsimp only [mkSessQueryCodeOfChal_opCap, mkSessQueryCodeOfChal_cap]
      exact (queryCountsOK_mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hI hw0 chalQC hChal).m_le g offs dst o⟩

private theorem queryCountsOK_mkNativeChalQueryCode {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [Zero Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hadm : ∀ g₀ : I.Tag, Computational.Proofs.WordRAM.Native.SessLay.adm ℓ Pt (I.cod g₀) = true)
    (hw0 : 0 < w)
    (chalSer : (g₀ : I.Tag) → NSerI w (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
      regQ (I.dom g₀) [])
    (hSer : ∀ g₀ o, PlainProg ((chalSer g₀).code o)) :
    QueryCountsOK (mkNativeChalQueryCode hI hadm w hw0 cap chalSer)
      (fun _ => 1) (fun _ => 1) (fun _ => 0) :=
  ⟨fun g₀ offs dst o => (counts_codeQueryN_pqGuard (fun o' => plainProg_nwSerCode _ regX o' (hSer g₀))
      (plainProg_sLayPtDesCode hw0 _ _) offs dst o).1,
   fun g₀ offs dst o => (counts_codeQueryN_pqGuard (fun o' => plainProg_nwSerCode _ regX o' (hSer g₀))
      (plainProg_sLayPtDesCode hw0 _ _) offs dst o).2.1,
   fun g₀ offs dst o => (counts_codeQueryN_pqGuard (fun o' => plainProg_nwSerCode _ regX o' (hSer g₀))
      (plainProg_sLayPtDesCode hw0 _ _) offs dst o).2.2⟩

private theorem queryCountsOK_fsChalQC_tight {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (capTag : ReductionDsl.FSAEADTag → ℕ) :
    QueryCountsOK (fsChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat)
      (fun _ => 1) (fun _ => 1) (fun _ => 0) :=
  ⟨fun _ offs dst o => (counts_codeQueryN_pqGuard
      (fun o' => plainProg_nwSerCode _ regX o' (plainProg_prefixedFlatSer _ _ _ _))
      (plainProg_sLayPtDesCodeCap hw0 _ _) offs dst o).1,
   fun _ offs dst o => (counts_codeQueryN_pqGuard
      (fun o' => plainProg_nwSerCode _ regX o' (plainProg_prefixedFlatSer _ _ _ _))
      (plainProg_sLayPtDesCodeCap hw0 _ _) offs dst o).2.1,
   fun _ offs dst o => (counts_codeQueryN_pqGuard
      (fun o' => plainProg_nwSerCode _ regX o' (plainProg_prefixedFlatSer _ _ _ _))
      (plainProg_sLayPtDesCodeCap hw0 _ _) offs dst o).2.2⟩

private theorem queryCountsOK_f8ChalQC_tight35 {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (capTag : SMTag → ℕ) :
    QueryCountsOK (f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat)
      (fun _ => 1) (fun _ => 1) (fun _ => 0) := by
  have hAll : ∀ g₀ offs dst o,
      progQueryCount ((f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).gQ g₀ offs dst o) ≤ 1 ∧
      progHaltCount ((f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).gQ g₀ offs dst o) ≤ 1 ∧
      progMacroCount ((f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).gQ g₀ offs dst o) ≤ 0 := by
    intro g₀ offs dst o
    cases g₀ with
    | tr | ch | dl | ij =>
        exact counts_codeQueryN_pqGuard
          (fun o' => plainProg_nwSerCode _ regX o' (plainProg_prefixedFlatSer _ _ _ _))
          (plainProg_sLayPtDesCodeCap hw0 _ _) offs dst o
    | cr =>
        exact counts_codeQueryNPost_pqGuard
          (fun o' => plainProg_nwSerCode _ regX o' (plainProg_prefixedFlatSer _ _ _ _))
          (plainProg_sLayPtDesCodeCap hw0 _ _)
          (plainGen_compileExpr w _ (plainExt_loopBase _) _) offs dst o
  exact ⟨fun g₀ offs dst o => (hAll g₀ offs dst o).1,
    fun g₀ offs dst o => (hAll g₀ offs dst o).2.1,
    fun g₀ offs dst o => (hAll g₀ offs dst o).2.2⟩

private theorem queryCountsOK_dfChalQC_tight {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (capTag : SMTagDF → ℕ) :
    QueryCountsOK (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat)
      (fun _ => 1) (fun _ => 1) (fun _ => 0) := by
  have hAll : ∀ g₀ offs dst o,
      progQueryCount ((dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).gQ g₀ offs dst o) ≤ 1 ∧
      progHaltCount ((dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).gQ g₀ offs dst o) ≤ 1 ∧
      progMacroCount ((dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).gQ g₀ offs dst o) ≤ 0 := by
    intro g₀ offs dst o
    cases g₀ with
    | tr | ch | dl | ij | df =>
        exact counts_codeQueryN_pqGuard
          (fun o' => plainProg_nwSerCode _ regX o' (plainProg_prefixedFlatSer _ _ _ _))
          (plainProg_sLayPtDesCodeCap hw0 _ _) offs dst o
    | cr =>
        exact counts_codeQueryNPost_pqGuard
          (fun o' => plainProg_nwSerCode _ regX o' (plainProg_prefixedFlatSer _ _ _ _))
          (plainProg_sLayPtDesCodeCap hw0 _ _)
          (plainGen_compileExpr w _ (plainExt_loopBase _) _) offs dst o
  exact ⟨fun g₀ offs dst o => (hAll g₀ offs dst o).1,
    fun g₀ offs dst o => (hAll g₀ offs dst o).2.1,
    fun g₀ offs dst o => (hAll g₀ offs dst o).2.2⟩

theorem queryCountsOK_f8SessQueryCode_opCap {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : SMTag → ℕ) :
    QueryCountsOK (f8SessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat)
      (fun _ => 1) (fun _ => 1) (fun _ => 0) :=
  queryCountsOK_mkSessQueryCodeOfChal_opCap _ hw0 capOp _ (queryCountsOK_f8ChalQC_tight35 hw0 capTag)

theorem queryCountsOK_dfSessQueryCode_opCap {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : SMTagDF → ℕ) :
    QueryCountsOK (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat)
      (fun _ => 1) (fun _ => 1) (fun _ => 0) :=
  queryCountsOK_mkSessQueryCodeOfChal_opCap _ hw0 capOp _ (queryCountsOK_dfChalQC_tight hw0 capTag)

theorem queryCountsOK_ckaSessQueryCode_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capChal : ℕ) :
    QueryCountsOK (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capChal)
      (fun _ => 1) (fun _ => 1) (fun _ => 0) := by
  have hBase := queryCountsOK_mkNativeChalQueryCode (cap := capChal)
    (Computational.Proofs.WordRAM.Session.Fig8WireBij.ckaWireBij ℓ Pt)
    Computational.Proofs.WordRAM.Native.SessAnsBridge.ckaCod_adm hw0
    (ckaChalSer (ℓ := ℓ) (Pt := Pt) w Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true])
    (fun _ => plainProg_prefixedFlatSer _ _ _ _)
  exact queryCountsOK_mkSessQueryCodeOfChal_opCap _ hw0 capOp _ ⟨hBase.q_le, hBase.h_le, hBase.m_le⟩

theorem queryCountsOK_prngSessQueryCode_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capChal : ℕ) :
    QueryCountsOK (prngSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capChal)
      (fun _ => 1) (fun _ => 1) (fun _ => 0) := by
  have hBase := queryCountsOK_mkNativeChalQueryCode (cap := capChal)
    (Computational.Proofs.WordRAM.Session.Fig8WireBij.prngWireBij ℓ Pt)
    Computational.Proofs.WordRAM.Native.SessAnsBridge.prngCod_adm hw0
    (prngChalSer (ℓ := ℓ) (Pt := Pt) w Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true])
    (fun _ => plainProg_prefixedFlatSer _ _ _ _)
  exact queryCountsOK_mkSessQueryCodeOfChal_opCap _ hw0 capOp _ ⟨hBase.q_le, hBase.h_le, hBase.m_le⟩

theorem queryCountsOK_fsSessQueryCode_opCap {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : ReductionDsl.FSAEADTag → ℕ) :
    QueryCountsOK (fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat)
      (fun _ => 1) (fun _ => 1) (fun _ => 0) :=
  queryCountsOK_mkSessQueryCodeOfChal_opCap _ hw0 capOp _ (queryCountsOK_fsChalQC_tight hw0 capTag)

end SessionQueryCounts

/-! ## §5. AST Query-Site Counters & Master `compileDynFig8Red` / `compileDynOuterDFRed` Bridges -/

section AstQCount

/-- Additive count of query-emitting operator nodes in an `Expr`. -/
@[expose] def exprQCount {S : Sig} {O : Ops S} (opQ : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .op o a => opQ o + exprQCount opQ a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a => exprQCount opQ a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprQCount opQ a + exprQCount opQ b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c =>
      exprQCount opQ a + exprQCount opQ b + exprQCount opQ c

/-- Additive count of query-emitting operator, sampler, and query nodes in a `Comp`. -/
@[expose] def compQCount {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opQ : O.Op → ℕ) (sQ : I.smp.Samp → ℕ) (qQ : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => exprQCount opQ e
  | _, _, .bind c k => compQCount opQ sQ qQ c + compQCount opQ sQ qQ k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprQCount opQ b + compQCount opQ sQ qQ c + compQCount opQ sQ qQ d
  | _, _, .sample s e => sQ s + exprQCount opQ e
  | _, _, .query g e => qQ g + exprQCount opQ e
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      exprQCount opQ e + compQCount opQ sQ qQ body
  | _, _, .consumeFirstM _ l p mk =>
      exprQCount opQ l + compQCount opQ sQ qQ p + exprQCount opQ mk
  | _, _, .foldM _ l z f =>
      exprQCount opQ l + exprQCount opQ z + compQCount opQ sQ qQ f

/-- Indicator of tabled (non-pure) operators in `atomicFig8Ops`. -/
@[expose] def fig8OpIsQ {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} :
    (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → ℕ
  | .inl (.inl _) => 0
  | _ => 1

/-- Indicator of tabled (non-pure) operators in `dynExtOps (atomicFig8Ops ...)`. -/
@[expose] def dynFig8OpIsQ {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} :
    (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)).Op → ℕ
  | .inl (.inl (.inl _)) => 0
  | .inr _ => 0
  | .inl _ => 1

/-- Indicator of tabled (non-pure) operators in `dynExtOps (atomicFsOps ...)`. -/
@[expose] def dynFsOpIsQ {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ
  | .inl (.inl _) => 0
  | .inr _ => 0
  | .inl (.inr _) => 1

/-- Indicator of `samplePt` in `atomicSamplers`. -/
@[expose] def atomicSampIsQ : UniformSamplerTag ReductionDsl.AtomicUnifBase → ℕ
  | .base .pt => 1
  | _ => 0

/-- Total AST query-site count across `init`, `handle`, `finish` of an `atomicFig8Ops` reduction. -/
@[expose] def fig8RedQCount {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
    {I : Iface (atomicSig ℓ Pt) T} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) : ℕ :=
  compQCount fig8OpIsQ atomicSampIsQ (fun _ => 1) R₀.init +
    compQCount fig8OpIsQ atomicSampIsQ (fun _ => 1) R₀.handle +
    compQCount fig8OpIsQ atomicSampIsQ (fun _ => 1) R₀.finish

theorem exprQCount_mono {S : Sig} {O : Ops S} {f g : O.Op → ℕ} (h : ∀ o, f o ≤ g o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprQCount f e ≤ exprQCount g e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op o a => Nat.add_le_add (h o) (exprQCount_mono h a)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprQCount_mono h a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => Nat.add_le_add (exprQCount_mono h a) (exprQCount_mono h b)
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c =>
      Nat.add_le_add (Nat.add_le_add (exprQCount_mono h a) (exprQCount_mono h b))
        (exprQCount_mono h c)

theorem compQCount_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {op₁ op₂ : O.Op → ℕ} {s₁ s₂ : I.smp.Samp → ℕ} {q₁ q₂ : I.Tag → ℕ}
    (ho : ∀ o, op₁ o ≤ op₂ o) (hs : ∀ s, s₁ s ≤ s₂ s) (hq : ∀ g, q₁ g ≤ q₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compQCount op₁ s₁ q₁ c ≤ compQCount op₂ s₂ q₂ c
  | _, _, .ret e => exprQCount_mono ho e
  | _, _, .bind c k =>
      Nat.add_le_add (compQCount_mono ho hs hq c) (compQCount_mono ho hs hq k)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      Nat.add_le_add (Nat.add_le_add (exprQCount_mono ho b) (compQCount_mono ho hs hq c))
        (compQCount_mono ho hs hq d)
  | _, _, .sample s e => Nat.add_le_add (hs s) (exprQCount_mono ho e)
  | _, _, .query g e => Nat.add_le_add (hq g) (exprQCount_mono ho e)
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      Nat.add_le_add (exprQCount_mono ho e) (compQCount_mono ho hs hq b)
  | _, _, .consumeFirstM _ l p mk =>
      Nat.add_le_add (Nat.add_le_add (exprQCount_mono ho l) (compQCount_mono ho hs hq p))
        (exprQCount_mono ho mk)
  | _, _, .foldM _ l z f =>
      Nat.add_le_add (Nat.add_le_add (exprQCount_mono ho l) (exprQCount_mono ho z))
        (compQCount_mono ho hs hq f)

theorem exprQCount_renameM {S : Sig} {O : Ops S} (opQ : O.Op → ℕ) :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t),
      exprQCount opQ (e.renameM ξ) = exprQCount opQ e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, ξ, _, .op _ a => by dsimp only [Expr.renameM, exprQCount]; rw [exprQCount_renameM]
  | _, _, ξ, _, .mulK _ a | _, _, ξ, _, .divK _ a | _, _, ξ, _, .modK _ a | _, _, ξ, _, .not a
  | _, _, ξ, _, .fst a | _, _, ξ, _, .snd a | _, _, ξ, _, .inl a | _, _, ξ, _, .inr a
  | _, _, ξ, _, .some a | _, _, ξ, _, .len a | _, _, ξ, _, .tconst a =>
      exprQCount_renameM opQ ξ a
  | _, _, ξ, _, .add a b | _, _, ξ, _, .sub a b | _, _, ξ, _, .lt a b | _, _, ξ, _, .eqN a b
  | _, _, ξ, _, .and a b | _, _, ξ, _, .pair a b | _, _, ξ, _, .cons a b | _, _, ξ, _, .take a b
  | _, _, ξ, _, .appendL _ a b | _, _, ξ, _, .findB _ a b | _, _, ξ, _, .anyB _ a b
  | _, _, ξ, _, .mapB _ a b | _, _, ξ, _, .tget a b | _, _, ξ, _, .letE a b => by
      dsimp only [Expr.renameM, exprQCount]; rw [exprQCount_renameM, exprQCount_renameM]
  | _, _, ξ, _, .ite a b c | _, _, ξ, _, .caseOpt a b c | _, _, ξ, _, .caseSum a b c
  | _, _, ξ, _, .foldrB _ a b c | _, _, ξ, _, .tset a b c => by
      dsimp only [Expr.renameM, exprQCount]
      rw [exprQCount_renameM, exprQCount_renameM, exprQCount_renameM]

theorem compQCount_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opQ : O.Op → ℕ) (sQ : I.smp.Samp → ℕ) (qQ : I.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      compQCount opQ sQ qQ (c.renameM ξ) = compQCount opQ sQ qQ c
  | _, _, ξ, _, .ret e => exprQCount_renameM opQ ξ e
  | _, _, ξ, _, .bind c k => by
      dsimp only [Comp.renameM, compQCount]; rw [compQCount_renameM, compQCount_renameM]
  | _, _, ξ, _, .ite b c d | _, _, ξ, _, .caseOpt b c d | _, _, ξ, _, .caseSum b c d => by
      dsimp only [Comp.renameM, compQCount]
      rw [exprQCount_renameM, compQCount_renameM, compQCount_renameM]
  | _, _, ξ, _, .sample _ e | _, _, ξ, _, .query _ e => by
      dsimp only [Comp.renameM, compQCount]; rw [exprQCount_renameM]
  | _, _, ξ, _, .iter _ e b | _, _, ξ, _, .findM _ e b | _, _, ξ, _, .anyM _ e b
  | _, _, ξ, _, .mapM _ e b => by
      dsimp only [Comp.renameM, compQCount]; rw [exprQCount_renameM, compQCount_renameM]
  | _, _, ξ, _, .consumeFirstM _ l p mk => by
      dsimp only [Comp.renameM, compQCount]
      rw [exprQCount_renameM, compQCount_renameM, exprQCount_renameM]
  | _, _, ξ, _, .foldM _ l z f => by
      dsimp only [Comp.renameM, compQCount]
      rw [exprQCount_renameM, exprQCount_renameM, compQCount_renameM]

private theorem compQW_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qW : I.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      compQW qW (c.renameM ξ) = compQW qW c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, ξ, _, .bind c k | _, _, ξ, _, .ite _ c k | _, _, ξ, _, .caseOpt _ c k
  | _, _, ξ, _, .caseSum _ c k => by
      dsimp only [Comp.renameM, compQW]; rw [compQW_renameM, compQW_renameM]
  | _, _, ξ, _, .iter _ _ b | _, _, ξ, _, .findM _ _ b | _, _, ξ, _, .anyM _ _ b
  | _, _, ξ, _, .mapM _ _ b | _, _, ξ, _, .consumeFirstM _ _ b _ | _, _, ξ, _, .foldM _ _ _ b =>
      compQW_renameM qW _ b

private theorem compQW_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compQW (I := Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I f) qW (reSampC f c) =
        compQW qW c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [reSampC, compQW]; rw [compQW_reSampC, compQW_reSampC]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQW_reSampC f qW b

private theorem compQW_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (qW : J.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t)
      (h : Computational.Proofs.WordRAM.Session.Fig8Compile.noSamp isSamplePt c = true),
      compQW (I := Computational.Proofs.WordRAM.Session.Fig8Compile.withBaseSmp J) qW
        (dropSamplePtC c h) = compQW (I := withAtomicSmp J) qW c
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
      dsimp only [dropSamplePtC, compQW]
      rw [compQW_dropSamplePtC qW c _, compQW_dropSamplePtC qW k _]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => compQW_dropSamplePtC qW b h

private theorem compQW_liftE_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      compQW (fun _ => 1) (liftE I E tbl stbl e) ≤
        exprQCount (fun o => if (tbl o).isSome then 1 else 0) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op o a => by
      dsimp only [liftE, exprQCount]
      split_ifs with h
      · have ih := compQW_liftE_le I E tbl stbl a
        dsimp only [compQW]; omega
      · dsimp only [guardQ]
        split_ifs
        · exact Nat.zero_le _
        · have ih := compQW_liftE_le I E tbl stbl a
          dsimp only [compQW]; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      dsimp only [liftE, guardQ, exprQCount]
      split_ifs
      · exact Nat.zero_le _
      · have ih := compQW_liftE_le I E tbl stbl a
        dsimp only [compQW]; omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftE, guardQ, exprQCount]
      split_ifs
      · exact Nat.zero_le _
      · have iha := compQW_liftE_le I E tbl stbl a
        have ihb := compQW_liftE_le I E tbl stbl b
        dsimp only [compQW, Comp.wk1]
        try rw [compQW_renameM]
        omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [liftE, guardQ, exprQCount]
      split_ifs
      · exact Nat.zero_le _
      · have iha := compQW_liftE_le I E tbl stbl a
        have ihb := compQW_liftE_le I E tbl stbl b
        have ihc := compQW_liftE_le I E tbl stbl c
        dsimp only [compQW, Comp.wk1, Comp.wk2]
        repeat rw [compQW_renameM]
        omega

private theorem compQW_liftC_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compQW (fun _ => 1) (liftC I E tbl stbl c) ≤
        compQCount (fun o => if (tbl o).isSome then 1 else 0)
          (fun s => if (stbl s).isSome then 1 else 0) (fun _ => 1) c
  | _, _, .ret e => compQW_liftE_le I E tbl stbl e
  | _, _, .bind c k =>
      Nat.add_le_add (compQW_liftC_le I E tbl stbl c) (compQW_liftC_le I E tbl stbl k)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have ihb := compQW_liftE_le I E tbl stbl b
      have ihc := compQW_liftC_le I E tbl stbl c
      have ihd := compQW_liftC_le I E tbl stbl d
      dsimp only [liftC, compQCount]
      split_ifs <;> simp only [compQW, Comp.wk1, compQW_renameM] <;> omega
  | _, _, .sample s e => by
      have ihe := compQW_liftE_le I E tbl stbl e
      dsimp only [compQCount]
      change compQW (fun _ => 1) (if h : (stbl s).isSome then
        if qFree tbl e then .query (I := withOpQ I E tbl stbl) (.inr (.inl ⟨s, h⟩)) e
        else .bind (liftE I E tbl stbl e) (.query (I := withOpQ I E tbl stbl) (.inr (.inl ⟨s, h⟩)) (.var .zero))
        else if qFree tbl e then .sample (I := withOpQ I E tbl stbl) s e
        else .bind (liftE I E tbl stbl e) (.sample (I := withOpQ I E tbl stbl) s (.var .zero))) ≤ _
      by_cases h : (stbl s).isSome <;> by_cases hq : qFree tbl e = true <;>
        simp only [h, hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, compQW] <;> omega
  | _, _, .query g e => by
      have ihe := compQW_liftE_le I E tbl stbl e
      dsimp only [compQCount]
      change compQW (fun _ => 1) (if qFree tbl e then .query (I := withOpQ I E tbl stbl) (.inr (.inr g)) e
        else .bind (liftE I E tbl stbl e) (.query (I := withOpQ I E tbl stbl) (.inr (.inr g)) (.var .zero))) ≤ _
      split_ifs <;> (try simp only [compQW]) <;> omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have ihe := compQW_liftE_le I E tbl stbl e
      have ihb := compQW_liftC_le I E tbl stbl b
      dsimp only [liftC, compQCount]
      split_ifs <;> simp only [compQW, compQW_renameM] <;> omega
  | _, _, .consumeFirstM _ l p mk => by
      have ihl := compQW_liftE_le I E tbl stbl l
      have ihp := compQW_liftC_le I E tbl stbl p
      have ihmk := compQW_liftE_le I E tbl stbl mk
      dsimp only [liftC, compQCount]
      split_ifs <;> simp only [compQW, compQW_renameM] <;> omega
  | _, _, .foldM _ l z f => by
      have ihl := compQW_liftE_le I E tbl stbl l
      have ihz := compQW_liftE_le I E tbl stbl z
      have ihf := compQW_liftC_le I E tbl stbl f
      dsimp only [liftC, compQCount]
      split_ifs <;> simp only [compQW, Comp.wk1, compQW_renameM] <;> omega

private theorem exprQCount_inlOpsE {S : Sig} {O₁ O₂ : Ops S} (opQ : (Ops.sum O₁ O₂).Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t),
      exprQCount opQ (inlOpsE (O₂ := O₂) e) = exprQCount (fun o => opQ (.inl o)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by dsimp only [inlOpsE, exprQCount]; congr 1; exact exprQCount_inlOpsE opQ a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprQCount_inlOpsE opQ a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [inlOpsE, exprQCount]; rw [exprQCount_inlOpsE, exprQCount_inlOpsE]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [inlOpsE, exprQCount]
      rw [exprQCount_inlOpsE, exprQCount_inlOpsE, exprQCount_inlOpsE]

private theorem compQCount_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opQ : (Ops.sum O₁ O₂).Op → ℕ) (sQ : I.smp.Samp → ℕ) (qQ : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      compQCount opQ sQ qQ (inlOpsC (O₂ := O₂) c) =
        compQCount (fun o => opQ (.inl o)) sQ qQ c
  | _, _, .ret e => exprQCount_inlOpsE opQ e
  | _, _, .bind c k => by dsimp only [inlOpsC, compQCount]; rw [compQCount_inlOpsC, compQCount_inlOpsC]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [inlOpsC, compQCount]
      rw [exprQCount_inlOpsE, compQCount_inlOpsC, compQCount_inlOpsC]
  | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [inlOpsC, compQCount]; rw [exprQCount_inlOpsE]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [inlOpsC, compQCount]; rw [exprQCount_inlOpsE, compQCount_inlOpsC]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [inlOpsC, compQCount]
      rw [exprQCount_inlOpsE, compQCount_inlOpsC, exprQCount_inlOpsE]
  | _, _, .foldM _ l z f => by
      dsimp only [inlOpsC, compQCount]
      rw [exprQCount_inlOpsE, exprQCount_inlOpsE, compQCount_inlOpsC]

private theorem fig8ToSessOps_lift_compQW_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) :
    compQW (fun _ => 1)
        (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
            (inlOpsC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT)
              (ReductionDsl.atomicCurveCheckOps ℓ decT encT)) c))) ≤
      compQCount fig8OpIsQ atomicSampIsQ (fun _ => 1) c := by
  refine (compQW_liftC_le _ _ _ _ _).trans ?_
  rw [compQCount_inlOpsC, compQCount_inlOpsC]
  refine compQCount_mono (fun o => ?_) (fun s => ?_) (fun _ => le_rfl) c
  · rcases o with (p | (⟨⟩ | o)) | o <;> rfl
  · rcases s with _ | _ | (_ | _ | _ | _) <;> rfl

/-- Generic site-count upper bound for any `compileFig8Adv` using `sessPureExtCode`,
`sessBaseExtCodeC w hw0 qc`, and `nativeRC` with plain `CodecCode` `cc` and `QueryCountsOK` `qc`. -/
private theorem compileFig8Adv_sites_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hQC : QueryCountsOK qc (fun _ => 1) (fun _ => 1) (fun _ => 0))
    (cc : CodecCode (atomicSig ℓ Pt))
    (hDes : ∀ t o, PlainProg (cc.des t o)) (hSer : ∀ t o, PlainProg (cc.ser t o))
    (FB HB dst xI xS xF : ℕ)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn .bool .bool) :
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let R_base := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
    let p := mkSessRedParams w hw0 qc (nativeRC E (sessBaseExtCodeC w hw0 qc) R_base cc FB HB dst xI xS xF)
    let T := compileFig8Adv w p R₀
    red1QSites T ≤ fig8RedQCount R₀ ∧ red1HSites T ≤ fig8RedQCount R₀ + 3 := by
  intro E R_base p T
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  have hT : T = compileRedB 35 w E (reSampEC f (sessBaseExtCodeC w hw0 qc)) (reSampR f R_base)
      (nativeRC E (reSampEC f (sessBaseExtCodeC w hw0 qc)) (reSampR f R_base) cc FB HB dst xI xS xF) := by
    dsimp only [T, compileFig8Adv, compileSessAdv, p, mkSessRedParams]
    rw [nativeRC_reSampR f E (sessBaseExtCodeC w hw0 qc) R_base cc FB HB dst xI xS xF,
      compileRedB_reSampR f 35 w E (sessBaseExtCodeC w hw0 qc) R_base]
  have hEC : reSampEC f (sessBaseExtCodeC w hw0 qc) =
      concreteExtCodeC (atomicSampCodeR (ℓ := ℓ) (Pt := Pt) w hw0 rfl) (reSampQC f qc) := by
    dsimp only [concreteExtCodeC, reSampQC, f]
    exact reSampEC_sessBaseExtCodeC_eq (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) w hw0 qc
  have hE : PlainExt E := plainExt_sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w hWin
  have hS : ∀ s, PlainGen ((atomicSampCodeR (ℓ := ℓ) (Pt := Pt)
      (I := Computational.Proofs.WordRAM.Compile.ReSamp.reSampI
        (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) w hw0 rfl).gS s) :=
    plainGen_atomicSampCodeR hw0 rfl
  have hQ : QueryCountsOK (reSampQC f qc) (fun _ => 1) (fun _ => 1) (fun _ => 0) :=
    queryCountsOK_reSampQC f qc _ _ _ hQC
  let rc := nativeRC E (concreteExtCodeC (atomicSampCodeR (ℓ := ℓ) (Pt := Pt) w hw0 rfl) (reSampQC f qc))
    (reSampR f R_base) cc FB HB dst xI xS xF
  obtain ⟨hPI1, hPI2⟩ : PlainProg rc.init.pre ∧ PlainProg rc.init.suf := by
    dsimp only [rc, nativeRC]; exact plainProg_initPCN cc FB HB dst _ xI _ rIn aIn (hDes rIn) (hSer aIn)
  obtain ⟨hPH1, hPH2⟩ : PlainProg rc.step.pre ∧ PlainProg rc.step.suf := by
    dsimp only [rc, nativeRC]; exact plainProg_handlePCN cc FB dst _ xS _ Cd.Q Cd.R (hDes Cd.Q) (hSer Cd.R)
  obtain ⟨hPF1, hPF2⟩ : PlainProg rc.fin.pre ∧ PlainProg rc.fin.suf := by
    dsimp only [rc, nativeRC]; exact plainProg_finishPCN cc FB dst _ xF _ .bool .bool (hDes .bool) (hSer .bool)
  have hI := compilePhase_counts_le w E hE _ hS (reSampQC f qc) _ _ _ hQ rc.init hPI1 hPI2 (reSampR f R_base).init
  have hH := compilePhase_counts_le w E hE _ hS (reSampQC f qc) _ _ _ hQ rc.step hPH1 hPH2 (reSampR f R_base).handle
  have hF := compilePhase_counts_le w E hE _ hS (reSampQC f qc) _ _ _ hQ rc.fin hPF1 hPF2 (reSampR f R_base).finish
  let J := withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
  have hQI : compQW (fun _ => 1) (reSampR f R_base).init ≤
      compQCount fig8OpIsQ atomicSampIsQ (fun _ => 1) R₀.init := by
    dsimp only [reSampR, R_base, liftSessBaseRed, liftRed, fig8ToSessOps,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    calc compQW (I := Computational.Proofs.WordRAM.Compile.ReSamp.reSampI _ f) (fun _ => 1) _
        = compQW (I := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (fun _ => 1) _ :=
          compQW_reSampC f (fun _ => 1) _
      _ = compQW (I := J) (fun _ => 1) _ :=
          compQW_dropSamplePtC (J := J) (fun _ => 1) _ _
      _ ≤ _ := fig8ToSessOps_lift_compQW_le I R₀.init
  have hQH : compQW (fun _ => 1) (reSampR f R_base).handle ≤
      compQCount fig8OpIsQ atomicSampIsQ (fun _ => 1) R₀.handle := by
    dsimp only [reSampR, R_base, liftSessBaseRed, liftRed, fig8ToSessOps,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    calc compQW (I := Computational.Proofs.WordRAM.Compile.ReSamp.reSampI _ f) (fun _ => 1) _
        = compQW (I := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (fun _ => 1) _ :=
          compQW_reSampC f (fun _ => 1) _
      _ = compQW (I := J) (fun _ => 1) _ :=
          compQW_dropSamplePtC (J := J) (fun _ => 1) _ _
      _ ≤ _ := fig8ToSessOps_lift_compQW_le I R₀.handle
  have hQF : compQW (fun _ => 1) (reSampR f R_base).finish ≤
      compQCount fig8OpIsQ atomicSampIsQ (fun _ => 1) R₀.finish := by
    dsimp only [reSampR, R_base, liftSessBaseRed, liftRed, fig8ToSessOps,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    calc compQW (I := Computational.Proofs.WordRAM.Compile.ReSamp.reSampI _ f) (fun _ => 1) _
        = compQW (I := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (fun _ => 1) _ :=
          compQW_reSampC f (fun _ => 1) _
      _ = compQW (I := J) (fun _ => 1) _ :=
          compQW_dropSamplePtC (J := J) (fun _ => 1) _ _
      _ ≤ _ := fig8ToSessOps_lift_compQW_le I R₀.finish
  have hSum : compQW (fun _ => 1) (reSampR f R_base).init +
      compQW (fun _ => 1) (reSampR f R_base).handle +
      compQW (fun _ => 1) (reSampR f R_base).finish ≤ fig8RedQCount R₀ :=
    Nat.add_le_add (Nat.add_le_add hQI hQH) hQF
  rw [hT, hEC]
  dsimp only [red1QSites, red1HSites, compileRedB]
  change (advQuerySitesAux 0 (compilePhase w E _ rc.init (reSampR f R_base).init)).length +
      (advQuerySitesAux 0 (compilePhase w E _ rc.step (reSampR f R_base).handle)).length +
      (advQuerySitesAux 0 (compilePhase w E _ rc.fin (reSampR f R_base).finish)).length ≤ _ ∧
    (advHaltSitesAux 0 (compilePhase w E _ rc.init (reSampR f R_base).init)).length +
      (advHaltSitesAux 0 (compilePhase w E _ rc.step (reSampR f R_base).handle)).length +
      (advHaltSitesAux 0 (compilePhase w E _ rc.fin (reSampR f R_base).finish)).length ≤ _
  rw [advQuerySitesAux_length_eq_progQueryCount, advQuerySitesAux_length_eq_progQueryCount,
    advQuerySitesAux_length_eq_progQueryCount, advHaltSitesAux_length_eq_progHaltCount,
    advHaltSitesAux_length_eq_progHaltCount, advHaltSitesAux_length_eq_progHaltCount]
  exact ⟨by omega, by omega⟩

/-- **Master site-count theorem for `compileDynFig8Red`**: requires only `RAMWordWindow w`,
`QueryCountsOK qc`, and `fig8RedQCount R₀ ≤ Q`. -/
theorem compileDynFig8Red_sites_le {ℓ w n q Q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hQC : QueryCountsOK qc (fun _ => 1) (fun _ => 1) (fun _ => 0))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (Computational.Proofs.WordRAM.Session.DynIdBase.dynInTy .unit)
      .unit .bool .bool)
    (xS : ℕ) (hQ : fig8RedQCount R₀ ≤ Q) :
    let T := compileDynFig8Red C K Dh encPt encT decT lam I w hw0 n q qc R₀ xS
    red1QSites T ≤ Q ∧ red1HSites T ≤ Q + 3 := by
  have h := compileFig8Adv_sites_le hWin hw0 C K Dh encPt encT decT lam I qc hQC
    (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0
      (Computational.Proofs.WordRAM.Session.Fig8SimBridge.fig8StepTD ℓ w n)
      (Computational.Proofs.WordRAM.Session.Fig8SimBridge.fig8StepTS ℓ w n q))
    (plainProg_dynFig8SmCodecCode_des hw0 _ _) (plainProg_fig8SmSer (ℓ := ℓ) (Pt := Pt) (w := w))
    (Computational.Proofs.WordRAM.Session.DynIdsTransducers.dynFig8FB ℓ n)
    (Computational.Proofs.WordRAM.Session.DynIdsTransducers.dynFig8HB ℓ n)
    Computational.Proofs.WordRAM.Session.DynIdsTransducers.dynFig8Dst
    (Computational.Proofs.WordRAM.Session.DynIdsTransducers.dynFig8XI ℓ q)
    xS Computational.Proofs.WordRAM.Session.DynIdsTransducers.dynFig8XF R₀
  exact ⟨h.1.trans hQ, h.2.trans (Nat.add_le_add_right hQ 3)⟩

/-- **Master site-count theorem for `compileDynOuterDFRed`**: requires only `RAMWordWindow w`,
`QueryCountsOK qc`, and `fig8RedQCount R₀ ≤ Q`. -/
theorem compileDynOuterDFRed_sites_le {ℓ w n q Q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hQC : QueryCountsOK qc (fun _ => 1) (fun _ => 1) (fun _ => 0))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      (Computational.Proofs.WordRAM.Session.DynIdBase.dynInTy .unit) .unit .bool .bool)
    (hQ : fig8RedQCount R₀ ≤ Q) :
    let T := compileDynOuterDFRed C K Dh encPt encT decT lam I w hw0 n q qc R₀
    red1QSites T ≤ Q ∧ red1HSites T ≤ Q + 3 := by
  have h := compileFig8Adv_sites_le hWin hw0 C K Dh encPt encT decT lam I qc hQC
    (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0
      (Computational.Proofs.WordRAM.Session.OuterDFSliceInst.outerDFTD ℓ n)
      (Computational.Proofs.WordRAM.Session.OuterDFSliceInst.outerDFTS ℓ n q))
    (plainProg_dynFig8SmDFCodecCode_des hw0 _ _) (plainProg_fig8SmSer (ℓ := ℓ) (Pt := Pt) (w := w))
    (Computational.Proofs.WordRAM.Session.OuterDFSliceInst.outerFB ℓ n)
    (Computational.Proofs.WordRAM.Session.OuterDFSliceInst.outerHB ℓ n)
    Computational.Proofs.WordRAM.Session.OuterDFSliceInst.outerDst
    (Computational.Proofs.WordRAM.Session.OuterDFSliceInst.outerDFXI ℓ q)
    (Computational.Proofs.WordRAM.Session.OuterDFSliceInst.outerDFXS ℓ n q)
    Computational.Proofs.WordRAM.Session.OuterDFSliceInst.outerDFXF R₀
  exact ⟨h.1.trans hQ, h.2.trans (Nat.add_le_add_right hQ 3)⟩

end AstQCount

/-! ## §6. AST Query-Count Transfer Across Compilers, Macro Counts, & Dominance Lemmas -/

section CompilerTransfers

theorem exprQCount_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opQ₂ : O₂.Op → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprQCount opQ₂ (compilePureAuxExpr M e) =
        exprQCount (fun o => exprQCount opQ₂ (M.opMacro o)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      dsimp only [compilePureAuxExpr, callPureMacroAux, exprQCount]
      rw [exprQCount_renameM, exprQCount_compilePureAuxExpr]; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprQCount_compilePureAuxExpr M opQ₂ a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [compilePureAuxExpr, exprQCount]
      rw [exprQCount_compilePureAuxExpr, exprQCount_compilePureAuxExpr]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [compilePureAuxExpr, exprQCount]
      rw [exprQCount_compilePureAuxExpr, exprQCount_compilePureAuxExpr,
        exprQCount_compilePureAuxExpr]

theorem compQCount_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (opQ₂ : O₂.Op → ℕ) (sQ₂ : I₂.smp.Samp → ℕ) (qQ₂ : I₂.Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compQCount opQ₂ sQ₂ qQ₂ (compilePureAuxComp M c) =
        compQCount (fun o => exprQCount opQ₂ (M.opMacro o))
          (fun s => compQCount opQ₂ sQ₂ qQ₂ (M.sampMacro s))
          (fun g => compQCount opQ₂ sQ₂ qQ₂ (M.queryMacro g)) c
  | _, _, .ret e => exprQCount_compilePureAuxExpr M opQ₂ e
  | _, _, .bind c k => by
      dsimp only [compilePureAuxComp, compQCount]
      rw [compQCount_compilePureAuxComp, compQCount_compilePureAuxComp]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [compilePureAuxComp, compQCount]
      rw [exprQCount_compilePureAuxExpr, compQCount_compilePureAuxComp,
        compQCount_compilePureAuxComp]
  | _, _, .sample _ e => by
      dsimp only [compilePureAuxComp, callMacroAux, compQCount]
      rw [exprQCount_compilePureAuxExpr, compQCount_renameM]; omega
  | _, _, .query _ e => by
      dsimp only [compilePureAuxComp, callMacroAux, compQCount]
      rw [exprQCount_compilePureAuxExpr, compQCount_renameM]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [compilePureAuxComp, compQCount]
      rw [exprQCount_compilePureAuxExpr, compQCount_compilePureAuxComp]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [compilePureAuxComp, compQCount]
      rw [exprQCount_compilePureAuxExpr, compQCount_compilePureAuxComp,
        exprQCount_compilePureAuxExpr]
  | _, _, .foldM _ l z f => by
      dsimp only [compilePureAuxComp, compQCount]
      rw [exprQCount_compilePureAuxExpr, exprQCount_compilePureAuxExpr,
        compQCount_compilePureAuxComp]

theorem exprQCount_compilePureExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opQ₂ : O₂.Op → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprQCount opQ₂ (compilePureExpr M e) =
        exprQCount (fun o => exprQCount opQ₂ (M.opMacro o)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      dsimp only [compilePureExpr, exprQCount]
      rw [exprQCount_renameM, exprQCount_compilePureExpr]; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprQCount_compilePureExpr M opQ₂ a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [compilePureExpr, exprQCount]
      rw [exprQCount_compilePureExpr, exprQCount_compilePureExpr]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [compilePureExpr, exprQCount]
      rw [exprQCount_compilePureExpr, exprQCount_compilePureExpr, exprQCount_compilePureExpr]

theorem compQCount_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (opQ₂ : O₂.Op → ℕ) (sQ₂ : I₂.smp.Samp → ℕ) (qQ₂ : I₂.Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compQCount opQ₂ sQ₂ qQ₂ (compilePureComp M c) =
        compQCount (fun o => exprQCount opQ₂ (M.opMacro o))
          (fun s => compQCount opQ₂ sQ₂ qQ₂ (M.sampMacro s))
          (fun g => compQCount opQ₂ sQ₂ qQ₂ (M.queryMacro g)) c
  | _, _, .ret e => exprQCount_compilePureExpr M opQ₂ e
  | _, _, .bind c k => by
      dsimp only [compilePureComp, compQCount]
      rw [compQCount_compilePureComp, compQCount_compilePureComp]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [compilePureComp, compQCount]
      rw [exprQCount_compilePureExpr, compQCount_compilePureComp, compQCount_compilePureComp]
  | _, _, .sample _ e => by
      dsimp only [compilePureComp, compQCount]
      rw [exprQCount_compilePureExpr, compQCount_renameM]; omega
  | _, _, .query _ e => by
      dsimp only [compilePureComp, compQCount]
      rw [exprQCount_compilePureExpr, compQCount_renameM]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [compilePureComp, compQCount]
      rw [exprQCount_compilePureExpr, compQCount_compilePureComp]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [compilePureComp, compQCount]
      rw [exprQCount_compilePureExpr, compQCount_compilePureComp, exprQCount_compilePureExpr]
  | _, _, .foldM _ l z f => by
      dsimp only [compilePureComp, compQCount]
      rw [exprQCount_compilePureExpr, exprQCount_compilePureExpr, compQCount_compilePureComp]

private theorem exprQCount_exprWk1_zero {S : Sig} {O : Ops S} (opQ : O.Op → ℕ)
    {a t : Ty S} {Γ : List (Ty S)} {e : Expr O Γ t} (h : exprQCount opQ e = 0) :
    exprQCount opQ (exprWk1 (a := a) e) = 0 := by
  rw [exprWk1, exprQCount_renameM, h]

private theorem exprQCount_liftEnv1_zero {S : Sig} {O : Ops S} (opQ : O.Op → ℕ)
    {a : Ty S} {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (hEnv : ∀ ⦃u⦄ (v : Var Γ u), exprQCount opQ (envMap v) = 0) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), exprQCount opQ (liftEnv1 envMap v) = 0
  | _, .zero => rfl
  | _, .succ v => exprQCount_exprWk1_zero opQ (hEnv v)

private theorem exprQCount_liftEnv2_zero {S : Sig} {O : Ops S} (opQ : O.Op → ℕ)
    {a b : Ty S} {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (hEnv : ∀ ⦃u⦄ (v : Var Γ u), exprQCount opQ (envMap v) = 0) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), exprQCount opQ (liftEnv2 envMap v) = 0
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ v) => exprQCount_exprWk1_zero opQ (exprQCount_exprWk1_zero opQ (hEnv v))

private theorem exprQCount_liftEnvFst_zero {S : Sig} {O : Ops S} (opQ : O.Op → ℕ)
    {a rStTy : Ty S} {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (hEnv : ∀ ⦃u⦄ (v : Var Γ u), exprQCount opQ (envMap v) = 0) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), exprQCount opQ (liftEnvFst (rStTy := rStTy) envMap v) = 0
  | _, .zero => rfl
  | _, .succ v => exprQCount_exprWk1_zero opQ (hEnv v)

private theorem exprQCount_liftEnvFold_zero {S : Sig} {O : Ops S} (opQ : O.Op → ℕ)
    {a b rStTy : Ty S} {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (hEnv : ∀ ⦃u⦄ (v : Var Γ u), exprQCount opQ (envMap v) = 0) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), exprQCount opQ (liftEnvFold (rStTy := rStTy) envMap v) = 0
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ v) => exprQCount_exprWk1_zero opQ (exprQCount_exprWk1_zero opQ (hEnv v))

private theorem exprQCount_liftEnvPred2_zero {S : Sig} {O : Ops S} (opQ : O.Op → ℕ)
    {a x : Ty S} {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (hEnv : ∀ ⦃u⦄ (v : Var Γ u), exprQCount opQ (envMap v) = 0) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), exprQCount opQ (liftEnvPred2 (x := x) envMap v) = 0
  | _, .zero => rfl
  | _, .succ v => exprQCount_exprWk1_zero opQ (exprQCount_exprWk1_zero opQ (hEnv v))

private theorem exprQCount_liftEnvMk3_zero {S : Sig} {O : Ops S} (opQ : O.Op → ℕ)
    {a y x : Ty S} {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (hEnv : ∀ ⦃u⦄ (v : Var Γ u), exprQCount opQ (envMap v) = 0) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), exprQCount opQ (liftEnvMk3 (y := y) (x := x) envMap v) = 0
  | _, .zero => rfl
  | _, .succ v =>
      exprQCount_exprWk1_zero opQ (exprQCount_exprWk1_zero opQ (exprQCount_exprWk1_zero opQ (hEnv v)))

theorem exprQCount_substExpr_zero {S : Sig} {O : Ops S} (opQ : O.Op → ℕ)
    {Γ Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    (hEnv : ∀ ⦃u⦄ (v : Var Γ u), exprQCount opQ (envMap v) = 0) :
    ∀ {t : Ty S} (e : Expr O Γ t), exprQCount opQ (substExpr envMap e) = exprQCount opQ e
  | _, .var v => hEnv v
  | _, .unit | _, .bool _ | _, .nat _ | _, .none | _, .nil => rfl
  | _, .op _ a => by dsimp only [substExpr, exprQCount]; rw [exprQCount_substExpr_zero opQ envMap hEnv]
  | _, .mulK _ a | _, .divK _ a | _, .modK _ a | _, .not a | _, .fst a | _, .snd a | _, .inl a
  | _, .inr a | _, .some a | _, .len a | _, .tconst a => exprQCount_substExpr_zero opQ envMap hEnv a
  | _, .add a b | _, .sub a b | _, .lt a b | _, .eqN a b | _, .and a b | _, .pair a b
  | _, .cons a b | _, .take a b | _, .appendL _ a b | _, .tget a b => by
      dsimp only [substExpr, exprQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv a, exprQCount_substExpr_zero opQ envMap hEnv b]
  | _, .findB _ a b | _, .anyB _ a b | _, .mapB _ a b | _, .letE a b => by
      dsimp only [substExpr, exprQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv a,
        exprQCount_substExpr_zero opQ (liftEnv1 envMap) (exprQCount_liftEnv1_zero opQ hEnv) b]
  | _, .ite a b c | _, .tset a b c => by
      dsimp only [substExpr, exprQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv a,
        exprQCount_substExpr_zero opQ envMap hEnv b,
        exprQCount_substExpr_zero opQ envMap hEnv c]
  | _, .caseOpt a b c => by
      dsimp only [substExpr, exprQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv a,
        exprQCount_substExpr_zero opQ envMap hEnv b,
        exprQCount_substExpr_zero opQ (liftEnv1 envMap) (exprQCount_liftEnv1_zero opQ hEnv) c]
  | _, .caseSum a b c => by
      dsimp only [substExpr, exprQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv a,
        exprQCount_substExpr_zero opQ (liftEnv1 envMap) (exprQCount_liftEnv1_zero opQ hEnv) b,
        exprQCount_substExpr_zero opQ (liftEnv1 envMap) (exprQCount_liftEnv1_zero opQ hEnv) c]
  | _, .foldrB _ a b c => by
      dsimp only [substExpr, exprQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv a,
        exprQCount_substExpr_zero opQ envMap hEnv b,
        exprQCount_substExpr_zero opQ (liftEnv2 envMap) (exprQCount_liftEnv2_zero opQ hEnv) c]

private theorem compQCount_substNoQueryComp_le {S : Sig} {O : Ops S}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (opQ : O.Op → ℕ) (sQ₂ : I₂.smp.Samp → ℕ) (qQ₂ : I₂.Tag → ℕ)
    (sQ₁ : I₁.smp.Samp → ℕ)
    (hSamp : ∀ s {Δ} (e : Expr O Δ (I₁.smp.sDom s)),
      compQCount opQ sQ₂ qQ₂ (mapSamp s e) ≤ sQ₁ s + exprQCount opQ e) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (_ : ∀ ⦃u⦄ (v : Var Γ u), exprQCount opQ (envMap v) = 0)
      (c : Comp O I₁ Γ t) (hc : c.queries (fun _ => 1) (fun _ => 0) = 0),
      compQCount opQ sQ₂ qQ₂ (substNoQueryComp mapSamp envMap c hc) ≤
        compQCount opQ sQ₁ (fun _ => 0) c
  | _, _, _, envMap, hEnv, .ret e, _ => by
      dsimp only [substNoQueryComp, compQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv e]
  | _, _, _, envMap, hEnv, .bind c k, hc => by
      dsimp only [substNoQueryComp, compQCount]
      exact Nat.add_le_add
        (compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp envMap hEnv c _)
        (compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp (liftEnv1 envMap)
          (exprQCount_liftEnv1_zero opQ hEnv) k _)
  | _, _, _, envMap, hEnv, .ite b c d, hc => by
      dsimp only [substNoQueryComp, compQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv b]
      have h1 := compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp envMap hEnv c (by simp [Comp.queries] at hc; omega)
      have h2 := compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp envMap hEnv d (by simp [Comp.queries] at hc; omega)
      omega
  | _, _, _, envMap, hEnv, .caseOpt e n s, hc => by
      dsimp only [substNoQueryComp, compQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv e]
      have hn := compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp envMap hEnv n (by simp [Comp.queries] at hc; omega)
      have hs := compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp (liftEnv1 envMap)
        (exprQCount_liftEnv1_zero opQ hEnv) s (by simp [Comp.queries] at hc; omega)
      omega
  | _, _, _, envMap, hEnv, .caseSum e l r, hc => by
      dsimp only [substNoQueryComp, compQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv e]
      have hl := compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp (liftEnv1 envMap)
        (exprQCount_liftEnv1_zero opQ hEnv) l (by simp [Comp.queries] at hc; omega)
      have hr := compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp (liftEnv1 envMap)
        (exprQCount_liftEnv1_zero opQ hEnv) r (by simp [Comp.queries] at hc; omega)
      omega
  | _, _, _, envMap, hEnv, .sample s e, _ => by
      dsimp only [substNoQueryComp, compQCount]
      exact (hSamp s (substExpr envMap e)).trans
        (by rw [exprQCount_substExpr_zero opQ envMap hEnv e])
  | _, _, _, _, _, .query _ _, hc => by simp [Comp.queries] at hc
  | _, _, _, envMap, hEnv, .iter 0 e _, _ => by
      dsimp only [substNoQueryComp, compQCount, exprQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv e]; omega
  | _, _, _, envMap, hEnv, .iter (n + 1) e body, hc => by
      dsimp only [substNoQueryComp, compQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv e]
      exact Nat.add_le_add_left
        (compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp (liftEnv1 envMap)
          (exprQCount_liftEnv1_zero opQ hEnv) body _) _
  | _, _, _, envMap, hEnv, .findM 0 l _, _ => by
      dsimp only [substNoQueryComp, compQCount, exprQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv l]; omega
  | _, _, _, envMap, hEnv, .findM (K + 1) l p, hc => by
      dsimp only [substNoQueryComp, compQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv l]
      exact Nat.add_le_add_left
        (compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp (liftEnv1 envMap)
          (exprQCount_liftEnv1_zero opQ hEnv) p _) _
  | _, _, _, envMap, hEnv, .anyM 0 l _, _ => by
      dsimp only [substNoQueryComp, compQCount, exprQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv l]; omega
  | _, _, _, envMap, hEnv, .anyM (K + 1) l p, hc => by
      dsimp only [substNoQueryComp, compQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv l]
      exact Nat.add_le_add_left
        (compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp (liftEnv1 envMap)
          (exprQCount_liftEnv1_zero opQ hEnv) p _) _
  | _, _, _, envMap, hEnv, .mapM 0 _ _, _ => by
      dsimp only [substNoQueryComp, compQCount, exprQCount]; exact Nat.zero_le _
  | _, _, _, envMap, hEnv, .mapM (K + 1) l f, hc => by
      dsimp only [substNoQueryComp, compQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv l]
      exact Nat.add_le_add_left
        (compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp (liftEnv1 envMap)
          (exprQCount_liftEnv1_zero opQ hEnv) f _) _
  | _, _, _, envMap, hEnv, .consumeFirstM 0 _ _ _, _ => by
      dsimp only [substNoQueryComp, compQCount, exprQCount]; exact Nat.zero_le _
  | _, _, _, envMap, hEnv, .consumeFirstM (K + 1) l p mk, hc => by
      dsimp only [substNoQueryComp, compQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv l,
        exprQCount_substExpr_zero opQ (liftEnv1 envMap) (exprQCount_liftEnv1_zero opQ hEnv) mk]
      have hp := compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp (liftEnv1 envMap)
        (exprQCount_liftEnv1_zero opQ hEnv) p (by simp [Comp.queries] at hc; omega)
      omega
  | _, _, _, envMap, hEnv, .foldM 0 l z _, _ => by
      dsimp only [substNoQueryComp, compQCount, exprQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv l, exprQCount_substExpr_zero opQ envMap hEnv z]; omega
  | _, _, _, envMap, hEnv, .foldM (K + 1) l z f, hc => by
      dsimp only [substNoQueryComp, compQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv l, exprQCount_substExpr_zero opQ envMap hEnv z]
      have hf := compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp (liftEnv2 envMap)
        (exprQCount_liftEnv2_zero opQ hEnv) f (by simp [Comp.queries] at hc; omega)
      omega

theorem compQCount_substQueryComp_le {S : Sig} {O : Ops S}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂} {rStTy : Ty S}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (opQ : O.Op → ℕ) (sQ₂ : I₂.smp.Samp → ℕ) (qQ₂ : I₂.Tag → ℕ)
    (sQ₁ : I₁.smp.Samp → ℕ)
    (hSamp : ∀ s {Δ} (e : Expr O Δ (I₁.smp.sDom s)),
      compQCount opQ sQ₂ qQ₂ (mapSamp s e) ≤ sQ₁ s + exprQCount opQ e) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (rExpr : Expr O Δ rStTy)
      (_ : ∀ ⦃u⦄ (v : Var Γ u), exprQCount opQ (envMap v) = 0)
      (_ : exprQCount opQ rExpr = 0)
      (c : Comp O I₁ Γ t),
      compQCount opQ sQ₂ qQ₂ (substQueryComp mapSamp qImpl envMap rExpr c) ≤
        compQCount opQ sQ₁ (fun g => compQCount opQ sQ₂ qQ₂ (qImpl g)) c
  | _, _, _, envMap, rExpr, hEnv, hR, .ret e => by
      dsimp only [substQueryComp, compQCount, exprQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv e, hR]; omega
  | _, _, _, envMap, rExpr, hEnv, hR, .bind c k => by
      dsimp only [substQueryComp, compQCount]
      exact Nat.add_le_add
        (compQCount_substQueryComp_le mapSamp qImpl opQ sQ₂ qQ₂ sQ₁ hSamp envMap rExpr hEnv hR c)
        (compQCount_substQueryComp_le mapSamp qImpl opQ sQ₂ qQ₂ sQ₁ hSamp
          (liftEnvFst envMap) (.snd (.var .zero)) (exprQCount_liftEnvFst_zero opQ hEnv) rfl k)
  | _, _, _, envMap, rExpr, hEnv, hR, .ite b c d => by
      dsimp only [substQueryComp, compQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv b]
      have hc := compQCount_substQueryComp_le mapSamp qImpl opQ sQ₂ qQ₂ sQ₁ hSamp envMap rExpr hEnv hR c
      have hd := compQCount_substQueryComp_le mapSamp qImpl opQ sQ₂ qQ₂ sQ₁ hSamp envMap rExpr hEnv hR d
      omega
  | _, _, _, envMap, rExpr, hEnv, hR, .caseOpt e n s => by
      dsimp only [substQueryComp, compQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv e]
      have hn := compQCount_substQueryComp_le mapSamp qImpl opQ sQ₂ qQ₂ sQ₁ hSamp envMap rExpr hEnv hR n
      have hs := compQCount_substQueryComp_le mapSamp qImpl opQ sQ₂ qQ₂ sQ₁ hSamp
        (liftEnv1 envMap) _ (exprQCount_liftEnv1_zero opQ hEnv) (exprQCount_exprWk1_zero opQ hR) s
      omega
  | _, _, _, envMap, rExpr, hEnv, hR, .caseSum e l r => by
      dsimp only [substQueryComp, compQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv e]
      have hl := compQCount_substQueryComp_le mapSamp qImpl opQ sQ₂ qQ₂ sQ₁ hSamp
        (liftEnv1 envMap) _ (exprQCount_liftEnv1_zero opQ hEnv) (exprQCount_exprWk1_zero opQ hR) l
      have hr := compQCount_substQueryComp_le mapSamp qImpl opQ sQ₂ qQ₂ sQ₁ hSamp
        (liftEnv1 envMap) _ (exprQCount_liftEnv1_zero opQ hEnv) (exprQCount_exprWk1_zero opQ hR) r
      omega
  | _, _, _, envMap, rExpr, hEnv, hR, .sample s e => by
      have hR1 := exprQCount_exprWk1_zero (a := I₁.smp.sTy s) opQ hR
      dsimp only [substQueryComp, compQCount, exprQCount]
      have hs := hSamp s (substExpr envMap e)
      rw [exprQCount_substExpr_zero opQ envMap hEnv e] at hs
      omega
  | _, _, _, envMap, rExpr, hEnv, hR, .query g e => by
      dsimp only [substQueryComp, callBinaryComp, compQCount, exprQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv e, hR, compQCount_renameM]; omega
  | _, _, _, envMap, rExpr, hEnv, hR, .iter _ e body => by
      dsimp only [substQueryComp, compQCount, exprQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv e, hR]
      have hb := compQCount_substQueryComp_le mapSamp qImpl opQ sQ₂ qQ₂ sQ₁ hSamp
        (liftEnvFst envMap) (.snd (.var .zero)) (exprQCount_liftEnvFst_zero opQ hEnv) rfl body
      omega
  | _, _, _, envMap, rExpr, hEnv, hR, .foldM _ l z f => by
      dsimp only [substQueryComp, compQCount, exprQCount]
      rw [exprQCount_substExpr_zero opQ envMap hEnv l, exprQCount_substExpr_zero opQ envMap hEnv z, hR]
      have hf := compQCount_substQueryComp_le mapSamp qImpl opQ sQ₂ qQ₂ sQ₁ hSamp
        (liftEnvFold envMap) (.snd (.var (.succ .zero))) (exprQCount_liftEnvFold_zero opQ hEnv) rfl f
      omega
  | _, _, _, _, rExpr, _, hR, .findM 0 _ _ => by
      dsimp only [substQueryComp, compQCount, exprQCount]; omega
  | _, _, .opt a, envMap, rExpr, hEnv, hR, .findM (K + 1) l p => by
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [compQCount, exprQCount]
        rw [exprQCount_exprWk1_zero opQ hR]
        have hnq := compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp envMap hEnv
          (.findM (K + 1) l p) hc0
        have hmo := compQCount_mono (op₁ := opQ) (s₁ := sQ₁)
          (q₂ := fun g => compQCount opQ sQ₂ qQ₂ (qImpl g))
          (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => Nat.zero_le _)
          (.findM (K + 1) l p : Comp O I₁ _ _)
        dsimp only [compQCount] at hnq hmo; omega
      · dsimp only [compQCount, exprQCount]
        rw [exprQCount_substExpr_zero opQ envMap hEnv l, hR]
        have hp := compQCount_substQueryComp_le mapSamp qImpl opQ sQ₂ qQ₂ sQ₁ hSamp
          (liftEnvPred2 (x := .prod (.opt a) rStTy) envMap) (.snd (.var (.succ .zero)))
          (exprQCount_liftEnvPred2_zero opQ hEnv) (by simp only [exprQCount]) p
        omega
  | _, _, _, _, rExpr, _, hR, .anyM 0 _ _ => by
      dsimp only [substQueryComp, compQCount, exprQCount]; omega
  | _, _, _, envMap, rExpr, hEnv, hR, .anyM (K + 1) l p => by
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [compQCount, exprQCount]
        rw [exprQCount_exprWk1_zero opQ hR]
        have hnq := compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp envMap hEnv
          (.anyM (K + 1) l p) hc0
        have hmo := compQCount_mono (op₁ := opQ) (s₁ := sQ₁)
          (q₂ := fun g => compQCount opQ sQ₂ qQ₂ (qImpl g))
          (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => Nat.zero_le _)
          (.anyM (K + 1) l p : Comp O I₁ _ _)
        dsimp only [compQCount] at hnq hmo; omega
      · dsimp only [compQCount, exprQCount]
        rw [exprQCount_substExpr_zero opQ envMap hEnv l, hR]
        have hp := compQCount_substQueryComp_le mapSamp qImpl opQ sQ₂ qQ₂ sQ₁ hSamp
          (liftEnvPred2 (x := .prod .bool rStTy) envMap) (.snd (.var (.succ .zero)))
          (exprQCount_liftEnvPred2_zero opQ hEnv) (by simp only [exprQCount]) p
        omega
  | _, _, _, _, rExpr, _, hR, .mapM 0 _ _ => by
      dsimp only [substQueryComp, compQCount, exprQCount]; omega
  | _, _, .list b, envMap, rExpr, hEnv, hR, .mapM (K + 1) l f => by
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [compQCount, exprQCount]
        rw [exprQCount_exprWk1_zero opQ hR]
        have hnq := compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp envMap hEnv
          (.mapM (K + 1) l f) hc0
        have hmo := compQCount_mono (op₁ := opQ) (s₁ := sQ₁)
          (q₂ := fun g => compQCount opQ sQ₂ qQ₂ (qImpl g))
          (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => Nat.zero_le _)
          (.mapM (K + 1) l f : Comp O I₁ _ _)
        dsimp only [compQCount] at hnq hmo; omega
      · dsimp only [compQCount, exprQCount]
        rw [exprQCount_substExpr_zero opQ envMap hEnv l, hR]
        have hf := compQCount_substQueryComp_le mapSamp qImpl opQ sQ₂ qQ₂ sQ₁ hSamp
          (liftEnvPred2 (x := .prod (.list b) rStTy) envMap) (.snd (.var (.succ .zero)))
          (exprQCount_liftEnvPred2_zero opQ hEnv) (by simp only [exprQCount]) f
        omega
  | _, _, _, _, rExpr, _, hR, .consumeFirstM 0 _ _ _ => by
      dsimp only [substQueryComp, compQCount, exprQCount]; omega
  | _, _, .prod .bool (.list a), envMap, rExpr, hEnv, hR, .consumeFirstM (K + 1) l p mk => by
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [compQCount, exprQCount]
        rw [exprQCount_exprWk1_zero opQ hR]
        have hnq := compQCount_substNoQueryComp_le mapSamp opQ sQ₂ qQ₂ sQ₁ hSamp envMap hEnv
          (.consumeFirstM (K + 1) l p mk) hc0
        have hmo := compQCount_mono (op₁ := opQ) (s₁ := sQ₁)
          (q₂ := fun g => compQCount opQ sQ₂ qQ₂ (qImpl g))
          (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => Nat.zero_le _)
          (.consumeFirstM (K + 1) l p mk : Comp O I₁ _ _)
        dsimp only [compQCount] at hnq hmo; omega
      · dsimp only [compQCount, exprQCount]
        rw [exprQCount_substExpr_zero opQ envMap hEnv l, hR,
          exprQCount_substExpr_zero opQ (liftEnvMk3 envMap) (exprQCount_liftEnvMk3_zero opQ hEnv) mk]
        have hp := compQCount_substQueryComp_le mapSamp qImpl opQ sQ₂ qQ₂ sQ₁ hSamp
          (liftEnvPred2 (x := .prod (.prod .bool (.list a)) rStTy) envMap) (.snd (.var (.succ .zero)))
          (exprQCount_liftEnvPred2_zero opQ hEnv) (by simp only [exprQCount]) p
        omega

theorem exprQCount_elimDynExpr_fig8_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t),
      exprQCount fig8OpIsQ (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e) ≤
        exprQCount dynFig8OpIsQ e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op o a => by
      have ha := exprQCount_elimDynExpr_fig8_le a
      rcases o with o₀ | o_d
      · dsimp only [elimDynExpr, exprQCount]
        rcases o₀ with (p | o') | o' <;> (dsimp only [fig8OpIsQ, dynFig8OpIsQ]; omega)
      · cases o_d with
        | idKey isB =>
            cases isB <;>
              simp only [elimDynExpr, exprQCount, dynFig8OpIsQ, Bool.false_eq_true, ↓reduceIte] <;>
              omega
        | lIds66 odd =>
            cases odd <;>
              (dsimp only [elimDynExpr, exprQCount, dynFig8OpIsQ]
               simp only [Bool.false_eq_true, ↓reduceIte]
               change exprQCount fig8OpIsQ (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) a) + 0 ≤
                 0 + exprQCount dynFig8OpIsQ a
               omega)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprQCount_elimDynExpr_fig8_le a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b =>
      Nat.add_le_add (exprQCount_elimDynExpr_fig8_le a) (exprQCount_elimDynExpr_fig8_le b)
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c =>
      Nat.add_le_add
        (Nat.add_le_add (exprQCount_elimDynExpr_fig8_le a) (exprQCount_elimDynExpr_fig8_le b))
        (exprQCount_elimDynExpr_fig8_le c)

theorem compQCount_elimDynComp_fig8_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sQ : I.smp.Samp → ℕ) (qQ : I.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t),
      compQCount fig8OpIsQ sQ qQ (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) ≤
        compQCount dynFig8OpIsQ sQ qQ c
  | _, _, .ret e => exprQCount_elimDynExpr_fig8_le e
  | _, _, .bind c k =>
      Nat.add_le_add (compQCount_elimDynComp_fig8_le sQ qQ c)
        (compQCount_elimDynComp_fig8_le sQ qQ k)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      Nat.add_le_add
        (Nat.add_le_add (exprQCount_elimDynExpr_fig8_le b) (compQCount_elimDynComp_fig8_le sQ qQ c))
        (compQCount_elimDynComp_fig8_le sQ qQ d)
  | _, _, .sample _ e | _, _, .query _ e => Nat.add_le_add_left (exprQCount_elimDynExpr_fig8_le e) _
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      Nat.add_le_add (exprQCount_elimDynExpr_fig8_le e) (compQCount_elimDynComp_fig8_le sQ qQ b)
  | _, _, .consumeFirstM _ l p mk =>
      Nat.add_le_add
        (Nat.add_le_add (exprQCount_elimDynExpr_fig8_le l) (compQCount_elimDynComp_fig8_le sQ qQ p))
        (exprQCount_elimDynExpr_fig8_le mk)
  | _, _, .foldM _ l z f =>
      Nat.add_le_add
        (Nat.add_le_add (exprQCount_elimDynExpr_fig8_le l) (exprQCount_elimDynExpr_fig8_le z))
        (compQCount_elimDynComp_fig8_le sQ qQ f)

/-! ### §6.1 Macro Query Counts (`smOpMacro`, `ckaOpMacro`, Samplers, Adapters) -/

/-- Exact atomic query count of `smOpMacro o`. -/
@[expose] def smOpQ : SMOp → ℕ
  | .eqCt => 1
  | _ => 0

/-- Exact atomic query count of `ckaOpMacro o`. -/
@[expose] def ckaOpQ : CKAOp → ℕ
  | .ckaInitA => 2
  | .ckaSend => 6
  | .ckaReceive => 2
  | .prngUp => 2
  | .fsSend => 6
  | .fsReceive _ => 8
  | .eqT | .eqI | .lamI => 1
  | _ => 0

/-- Exact atomic query count of `ckaSampMacro`/`prngSampMacro`/`fsSampMacro` (`CKASamp.i` uses
`samplePt` = 1 query; all other `CKASamp`s are pure uniform random words). -/
@[expose] def ckaSampQ : CKASamp → ℕ
  | .i => 1
  | _ => 0

/-- Expression-free sampler-weight counter: equals `compQCount (fun _ => 0) sQ (fun _ => 0)`. -/
@[expose] def compSampCount {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (sQ : I.smp.Samp → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .query _ _ => 0
  | _, _, .sample s _ => sQ s
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compSampCount sQ c + compSampCount sQ k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compSampCount sQ b

theorem exprQCount_zero {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprQCount (fun _ => 0) e = 0
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by dsimp only [exprQCount]; rw [exprQCount_zero]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprQCount_zero a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by dsimp only [exprQCount]; rw [exprQCount_zero, exprQCount_zero]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [exprQCount]; rw [exprQCount_zero, exprQCount_zero, exprQCount_zero]

theorem compQCount_split_samp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opQ : O.Op → ℕ) (sQ : I.smp.Samp → ℕ) (qQ : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compQCount opQ sQ qQ c = compQCount opQ (fun _ => 0) qQ c + compSampCount sQ c
  | _, _, .ret _ => rfl
  | _, _, .bind c k => by
      dsimp only [compQCount, compSampCount]
      rw [compQCount_split_samp opQ sQ qQ c, compQCount_split_samp opQ sQ qQ k]; omega
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      dsimp only [compQCount, compSampCount]
      rw [compQCount_split_samp opQ sQ qQ c, compQCount_split_samp opQ sQ qQ d]; omega
  | _, _, .sample _ _ => by dsimp only [compQCount, compSampCount]; omega
  | _, _, .query _ _ => by dsimp only [compQCount, compSampCount]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b => by
      dsimp only [compQCount, compSampCount]
      rw [compQCount_split_samp opQ sQ qQ b]; omega
  | _, _, .consumeFirstM _ _ p _ => by
      dsimp only [compQCount, compSampCount]
      rw [compQCount_split_samp opQ sQ qQ p]; omega
  | _, _, .foldM _ _ _ f => by
      dsimp only [compQCount, compSampCount]
      rw [compQCount_split_samp opQ sQ qQ f]; omega

theorem compQCount_split_qWeight {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opQ : O.Op → ℕ) (sQ : I.smp.Samp → ℕ) (qQ : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compQCount opQ sQ qQ c = compQCount opQ sQ (fun _ => 0) c + compQWeight qQ c
  | _, _, .ret _ => rfl
  | _, _, .bind c k => by
      dsimp only [compQCount, compQWeight]
      rw [compQCount_split_qWeight opQ sQ qQ c, compQCount_split_qWeight opQ sQ qQ k]; omega
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      dsimp only [compQCount, compQWeight]
      rw [compQCount_split_qWeight opQ sQ qQ c, compQCount_split_qWeight opQ sQ qQ d]; omega
  | _, _, .sample _ _ => by dsimp only [compQCount, compQWeight]; omega
  | _, _, .query _ _ => by dsimp only [compQCount, compQWeight]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b => by
      dsimp only [compQCount, compQWeight]
      rw [compQCount_split_qWeight opQ sQ qQ b]; omega
  | _, _, .consumeFirstM _ _ p _ => by
      dsimp only [compQCount, compQWeight]
      rw [compQCount_split_qWeight opQ sQ qQ p]; omega
  | _, _, .foldM _ _ _ f => by
      dsimp only [compQCount, compQWeight]
      rw [compQCount_split_qWeight opQ sQ qQ f]; omega

theorem compSampCount_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (sQ : I.smp.Samp → ℕ) :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      compSampCount sQ (c.renameM ξ) = compSampCount sQ c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, ξ, _, .bind c k | _, _, ξ, _, .ite _ c k | _, _, ξ, _, .caseOpt _ c k
  | _, _, ξ, _, .caseSum _ c k => by
      dsimp only [Comp.renameM, compSampCount]; rw [compSampCount_renameM, compSampCount_renameM]
  | _, _, ξ, _, .iter _ _ b | _, _, ξ, _, .findM _ _ b | _, _, ξ, _, .anyM _ _ b
  | _, _, ξ, _, .mapM _ _ b | _, _, ξ, _, .consumeFirstM _ _ b _ | _, _, ξ, _, .foldM _ _ _ b =>
      compSampCount_renameM sQ _ b

private theorem exprQCount_unitsPowExpr {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} :
    ∀ n : ℕ, exprQCount (fig8OpIsQ (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam)) (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) n) = 0
  | 0 => rfl
  | n + 1 => by
      dsimp only [unitsPowExpr, exprQCount]
      exact exprQCount_unitsPowExpr n

private theorem exprQCount_optBytesEqExpr_fig8 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (ReductionDsl.B 32))) :
    exprQCount fig8OpIsQ (optBytesEqExpr ℓ Pt C Dh encPt encT lam x y) =
      exprQCount fig8OpIsQ x + 2 * exprQCount fig8OpIsQ y := by
  dsimp only [optBytesEqExpr, opPure, exprQCount, fig8OpIsQ]
  rw [exprQCount_renameM]; omega

private theorem exprQCount_optPtEqExpr_fig8 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt ReductionDsl.PtT)) :
    exprQCount fig8OpIsQ (optPtEqExpr ℓ Pt C Dh encPt encT lam x y) =
      exprQCount fig8OpIsQ x + 2 * exprQCount fig8OpIsQ y + 1 := by
  dsimp only [optPtEqExpr, opGrp, exprQCount, fig8OpIsQ]
  rw [exprQCount_renameM]; omega

private theorem exprQCount_lPubOfExpr_fig8 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.wireSaltCtT) :
    exprQCount fig8OpIsQ (lPubOfExpr ℓ Pt C Dh encPt encT lam cV) = exprQCount fig8OpIsQ cV := by
  dsimp only [lPubOfExpr, opPure, exprQCount, fig8OpIsQ]; omega

private theorem exprQCount_chainGenExpr_fig8 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.BV256) :
    exprQCount fig8OpIsQ (chainGenExpr ℓ Pt C Dh encPt encT lam ck) = exprQCount fig8OpIsQ ck + 2 := by
  dsimp only [chainGenExpr, opPure, opSym, exprQCount, fig8OpIsQ]

private theorem exprQCount_appAux_fig8 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [a, .prod ReductionDsl.IdKey ReductionDsl.IdKey] b)
    (arg : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a)
    (vAux : Var Γ (.prod ReductionDsl.IdKey ReductionDsl.IdKey)) :
    exprQCount fig8OpIsQ (appAux ℓ Pt C Dh encPt encT lam f arg vAux) =
      exprQCount fig8OpIsQ arg + exprQCount fig8OpIsQ f := by
  dsimp only [appAux, exprQCount]; rw [exprQCount_renameM]

private theorem exprQCount_aeadEncExpr_fig8 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    exprQCount fig8OpIsQ (aeadEncExpr ℓ Pt C Dh encPt encT lam) = 4 := by
  dsimp only [aeadEncExpr, opPure, opSym, opPtEncPk, pkLitExpr, exprQCount, fig8OpIsQ]

private theorem exprQCount_aeadDecExpr_fig8 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    exprQCount fig8OpIsQ (aeadDecExpr ℓ Pt C Dh encPt encT lam) = 4 := by
  dsimp only [aeadDecExpr, opPure, opSym, opPtEncPk, pkLitExpr, exprQCount, fig8OpIsQ]
  rw [exprQCount_optBytesEqExpr_fig8]; rfl

theorem smOpMacro_qCount {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (o : SMOp) :
    exprQCount fig8OpIsQ (smOpMacro ℓ Pt C Dh encPt encT lam o) = smOpQ o := by
  cases o with
  | init | send | receive _ | injOK | stOK | relabelSt => rfl
  | blank => dsimp only [smOpMacro, smBlankExpr, opPure, exprQCount, fig8OpIsQ, smOpQ]
  | eqMsg =>
      dsimp only [smOpMacro, eqMExpr, opPure, exprQCount, fig8OpIsQ, smOpQ]
      rw [exprQCount_optBytesEqExpr_fig8]; rfl
  | eqCt =>
      dsimp only [smOpMacro, smEqCtExpr, lctEqBody, opPure, exprQCount, fig8OpIsQ, smOpQ]
      rw [exprQCount_optPtEqExpr_fig8]; rfl

theorem ckaOpMacro_qCount {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    exprQCount fig8OpIsQ (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) = ckaOpQ o := by
  cases o with
  | ckaInitB | prngInit | fsInitSender | fsInitReceiver => rfl
  | ckaInitA => dsimp only [ckaOpMacro, ckaInitAExpr, opGrp, exprQCount, fig8OpIsQ, ckaOpQ]
  | ckaSend => dsimp only [ckaOpMacro, ckaSendExpr, opGrp, exprQCount, fig8OpIsQ, ckaOpQ]
  | ckaReceive => dsimp only [ckaOpMacro, ckaRecvExpr, opGrp, exprQCount, fig8OpIsQ, ckaOpQ]
  | prngUp => dsimp only [ckaOpMacro, prngUpExpr, opGrp, opSym, exprQCount, fig8OpIsQ, ckaOpQ]
  | eqT => dsimp only [ckaOpMacro, eqPtExpr, opGrp, exprQCount, fig8OpIsQ, ckaOpQ]
  | eqI => dsimp only [ckaOpMacro, eqPtExpr, opGrp, exprQCount, fig8OpIsQ, ckaOpQ]
  | lamI => dsimp only [ckaOpMacro, lamIExpr, opGrp, exprQCount, fig8OpIsQ, ckaOpQ]
  | eqM =>
      dsimp only [ckaOpMacro, eqMExpr, opPure, exprQCount, fig8OpIsQ, ckaOpQ]
      rw [exprQCount_optBytesEqExpr_fig8]; rfl
  | eqE =>
      dsimp only [ckaOpMacro, eqEExpr, lctEqBody, opPure, exprQCount, fig8OpIsQ, ckaOpQ]
  | defaultE =>
      dsimp only [ckaOpMacro, defaultEExpr, opPure, exprQCount, fig8OpIsQ, ckaOpQ]
  | fsSend =>
      dsimp only [ckaOpMacro, fsSendExpr, exprQCount, ckaOpQ]
      rw [exprQCount_chainGenExpr_fig8, exprQCount_appAux_fig8, exprQCount_aeadEncExpr_fig8]; rfl
  | fsReceive _ =>
      dsimp only [ckaOpMacro, fsRecvExpr, exprQCount, ckaOpQ]
      rw [exprQCount_lPubOfExpr_fig8, exprQCount_unitsPowExpr,
        exprQCount_chainGenExpr_fig8, exprQCount_chainGenExpr_fig8,
        exprQCount_appAux_fig8, exprQCount_aeadDecExpr_fig8]
      dsimp only [exprQCount]

private theorem exprQCount_fig8SplitIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) :
    exprQCount fig8OpIsQ (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) = 0 := by
  dsimp only [fig8SplitIn, idKeyLitExpr, opPure, exprQCount, fig8OpIsQ]

private theorem exprQCount_fig8AdaptQ {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    exprQCount fig8OpIsQ (fig8AdaptQ ℓ Pt C Dh encPt encT lam) = 0 := by
  dsimp only [fig8AdaptQ, exprQCount]

private theorem exprQCount_fig8AdaptR {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    exprQCount fig8OpIsQ (fig8AdaptR ℓ Pt C Dh encPt encT lam) = 0 := by
  dsimp only [fig8AdaptR, exprQCount]

private theorem exprQCount_fig8AdaptQDF {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    exprQCount fig8OpIsQ (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) = 0 := by
  dsimp only [fig8AdaptQDF, exprQCount]

private theorem exprQCount_fig8AdaptRDF {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    exprQCount fig8OpIsQ (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) = 0 := by
  dsimp only [fig8AdaptRDF, exprQCount]

private theorem exprQCount_fig8SplitInExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    exprQCount dynFig8OpIsQ (fig8SplitInExt ℓ Pt C Dh encPt encT lam) = 0 := by
  dsimp only [fig8SplitInExt, Computational.Proofs.WordRAM.Session.DynIdBase.dynPartyIdKeyE,
    Computational.Proofs.WordRAM.Session.DynIdBase.dynIdKeyE, exprQCount, dynFig8OpIsQ]

private theorem dynFig8OpIsQ_inl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    (fun o => dynFig8OpIsQ (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam) (.inl o)) =
      fig8OpIsQ (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam) := by
  funext o; rcases o with (p | o') | o' <;> rfl

private theorem exprQCount_wkClosed {S : Sig} {O : Ops S} (opQ : O.Op → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O [] t) :
    exprQCount opQ (Expr.wkClosed (Γ := Γ) e) = exprQCount opQ e :=
  exprQCount_renameM opQ _ e

/-! ### §6.2 Single-Session Compiler Transfers (`dynFig8SingleRed`, `compile{Sm,Cka,Prng,Fs}{,DF}Atomic`) -/

theorem compQCount_dynPureAuxInit_le {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (opQ : O.Op → ℕ) (sQ : I.smp.Samp → ℕ) (qQ : I.Tag → ℕ)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O I [.unit] t) :
    compQCount opQ sQ qQ (dynPureAuxInit c) ≤ compQCount opQ sQ qQ c := by
  cases c with
  | bind c₁ tail =>
      cases c₁ with
      | ret e₁ =>
          dsimp only [dynPureAuxInit]
          unfold dynPureAuxBind
          split <;> (simp only [compQCount, exprQCount, compQCount_renameM, Expr.v0]; omega)
      | _ =>
          simp only [dynPureAuxInit, compQCount, exprQCount, compQCount_renameM, Expr.v0]; omega
  | _ =>
      simp only [dynPureAuxInit, compQCount, exprQCount, compQCount_renameM, Expr.v0]; omega

theorem fig8RedQCount_dynFig8SingleRed_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit aIn aOut out) :
    fig8RedQCount (I := I) (dynFig8SingleRed R) ≤ fig8RedQCount (I := I) R := by
  dsimp only [fig8RedQCount, dynFig8SingleRed, mkInitOnlyDynRed]
  exact Nat.add_le_add_right
    (Nat.add_le_add_right
      (compQCount_dynPureAuxInit_le (I := withAtomicSmp I)
        (fig8OpIsQ (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
          (lam := lam))
        atomicSampIsQ (fun _ => 1) R.init) _) _

theorem fig8RedQCount_guardRed_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (P : Prop) [Decidable P]
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    (defAIn : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] aIn)
    (defR : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] Cd.R)
    (defOut : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] out)
    (h1 : exprQCount fig8OpIsQ defAIn = 0)
    (h2 : exprQCount fig8OpIsQ defR = 0)
    (h3 : exprQCount fig8OpIsQ defOut = 0) :
    fig8RedQCount (I := I) (guardRed P R defAIn defR defOut) ≤ fig8RedQCount (I := I) R := by
  dsimp only [guardRed]; split_ifs
  · exact le_rfl
  · dsimp only [Computational.Proofs.ReductionDsl.MacroLift.dummyRed, Expr.wkClosed,
      fig8RedQCount, compQCount, exprQCount]
    rw [exprQCount_renameM, exprQCount_renameM, exprQCount_renameM, h1, h2, h3]
    exact Nat.zero_le _

private theorem fig8RedQCount_compilePureAuxRed_le {S₁ : Sig} {O₁ : Ops S₁}
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {ι κ : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T}
    {I₂ : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {C₁ : GameCodec S₁ G}
    {C₂ : GameCodec (atomicSig ℓ Pt) G} {auxT rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂ : _}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I₂) auxT)
    (A : PureAuxAdapters M.fSort (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂ auxT
      rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (hSplit : exprQCount fig8OpIsQ A.splitIn = 0)
    (hAIn : exprQCount fig8OpIsQ A.adaptAIn = 0)
    (hQ : exprQCount fig8OpIsQ A.adaptQ = 0)
    (hR : exprQCount fig8OpIsQ A.adaptR = 0)
    (hAOut : exprQCount fig8OpIsQ A.adaptAOut = 0)
    (hOut : exprQCount fig8OpIsQ A.adaptOut = 0)
    (opQ₁ : O₁.Op → ℕ) (sQ₁ : I₁.smp.Samp → ℕ) (qQ₁ : I₁.Tag → ℕ)
    (hOp : ∀ o, exprQCount fig8OpIsQ (M.opMacro o) ≤ opQ₁ o)
    (hSamp : ∀ s, compQCount (I := withAtomicSmp I₂) fig8OpIsQ atomicSampIsQ (fun _ => 1)
      (M.sampMacro s) ≤ sQ₁ s)
    (hTag : ∀ g, compQCount (I := withAtomicSmp I₂) fig8OpIsQ atomicSampIsQ (fun _ => 1)
      (M.queryMacro g) ≤ qQ₁ g)
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁) :
    fig8RedQCount (I := I₂) (compilePureAuxRed M A R) ≤
      compQCount opQ₁ sQ₁ qQ₁ R.init + compQCount opQ₁ sQ₁ qQ₁ R.handle +
        compQCount opQ₁ sQ₁ qQ₁ R.finish := by
  dsimp only [fig8RedQCount, compilePureAuxRed, callAdaptR, compQCount, exprQCount]
  simp only [compQCount_renameM, exprQCount_renameM, compQCount_compilePureAuxComp,
    hSplit, hAIn, hQ, hR, hAOut, hOut, Nat.add_zero, Nat.zero_add]
  exact Nat.add_le_add
    (Nat.add_le_add (compQCount_mono hOp hSamp hTag R.init)
      (compQCount_mono hOp hSamp hTag R.handle))
    (compQCount_mono hOp hSamp hTag R.finish)

theorem fig8RedQCount_compileSmAtomic_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (idOf : Party → IdentityKey)
    (R : CostedReduction (fig8SmOpsShallow ℓ Pt) _ _ _ .unit .unit .bool .bool) :
    fig8RedQCount (I := fig8SmIface ℓ Pt)
      (compileSmAtomic ℓ Pt C Dh encPt encT idOf lam R) ≤
      compQCount smOpQ (fun _ => 0) (fun _ => 1) R.init +
        compQCount smOpQ (fun _ => 0) (fun _ => 1) R.handle +
        compQCount smOpQ (fun _ => 0) (fun _ => 1) R.finish := by
  refine (fig8RedQCount_guardRed_le (I := fig8SmIface ℓ Pt) _ _ _ _ _ rfl rfl rfl).trans ?_
  refine fig8RedQCount_compilePureAuxRed_le (I₂ := fig8SmIface ℓ Pt)
    (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
    (smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    (exprQCount_fig8SplitIn idOf) rfl exprQCount_fig8AdaptQ exprQCount_fig8AdaptR rfl rfl
    smOpQ (fun _ => 0) (fun _ => 1)
    (fun o => (smOpMacro_qCount o).le)
    (fun s => by cases s <;> rfl)
    (fun g => by cases g <;> rfl) R

theorem fig8RedQCount_compileSmDFAtomic_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (idOf : Party → IdentityKey)
    (R : CostedReduction (fig8SmOpsShallow ℓ Pt) _ _ _ .unit .unit .bool .bool) :
    fig8RedQCount (I := fig8SmIfaceDF ℓ Pt)
      (compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R) ≤
      compQCount smOpQ (fun _ => 0) (fun _ => 1) R.init +
        compQCount smOpQ (fun _ => 0) (fun _ => 1) R.handle +
        compQCount smOpQ (fun _ => 0) (fun _ => 1) R.finish := by
  refine (fig8RedQCount_guardRed_le (I := fig8SmIfaceDF ℓ Pt) _ _ _ _ _ rfl rfl rfl).trans ?_
  refine fig8RedQCount_compilePureAuxRed_le (I₂ := fig8SmIfaceDF ℓ Pt)
    (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
    (smDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    (exprQCount_fig8SplitIn idOf) rfl exprQCount_fig8AdaptQDF exprQCount_fig8AdaptRDF rfl rfl
    smOpQ (fun _ => 0) (fun _ => 1)
    (fun o => (smOpMacro_qCount o).le)
    (fun s => by cases s <;> rfl)
    (fun g => by cases g <;> rfl) R

theorem fig8RedQCount_compileCkaAtomic_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (idOf : Party → IdentityKey) (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _ _
      .unit .unit .bool .bool) :
    fig8RedQCount (I := ckaTargetIface ℓ Pt)
      (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) ≤
      compQCount ckaOpQ ckaSampQ (fun _ => 1) R.init +
        compQCount ckaOpQ ckaSampQ (fun _ => 1) R.handle +
        compQCount ckaOpQ ckaSampQ (fun _ => 1) R.finish := by
  refine (fig8RedQCount_guardRed_le (I := ckaTargetIface ℓ Pt) _ _ _ _ _ rfl rfl rfl).trans ?_
  refine fig8RedQCount_compilePureAuxRed_le (I₂ := ckaTargetIface ℓ Pt)
    (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    (exprQCount_fig8SplitIn idOf) rfl exprQCount_fig8AdaptQ exprQCount_fig8AdaptR rfl rfl
    ckaOpQ ckaSampQ (fun _ => 1)
    (fun o => (ckaOpMacro_qCount idOf B0 o).le)
    (fun s => by cases s <;> rfl)
    (fun g => by cases g <;> rfl) R

theorem fig8RedQCount_compileCkaDFAtomic_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (idOf : Party → IdentityKey) (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _ _
      .unit .unit .bool .bool) :
    fig8RedQCount (I := ckaTargetIface ℓ Pt)
      (compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) ≤
      compQCount ckaOpQ ckaSampQ (fun _ => 1) R.init +
        compQCount ckaOpQ ckaSampQ (fun _ => 1) R.handle +
        compQCount ckaOpQ ckaSampQ (fun _ => 1) R.finish := by
  refine (fig8RedQCount_guardRed_le (I := ckaTargetIface ℓ Pt) _ _ _ _ _ rfl rfl rfl).trans ?_
  refine fig8RedQCount_compilePureAuxRed_le (I₂ := ckaTargetIface ℓ Pt)
    (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    (exprQCount_fig8SplitIn idOf) rfl exprQCount_fig8AdaptQDF exprQCount_fig8AdaptRDF rfl rfl
    ckaOpQ ckaSampQ (fun _ => 1)
    (fun o => (ckaOpMacro_qCount idOf B0 o).le)
    (fun s => by cases s <;> rfl)
    (fun g => by cases g <;> rfl) R

theorem fig8RedQCount_compilePrngAtomic_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (idOf : Party → IdentityKey) (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _ _
      .unit .unit .bool .bool) :
    fig8RedQCount (I := prngTargetIface ℓ Pt)
      (compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) ≤
      compQCount ckaOpQ ckaSampQ (fun _ => 1) R.init +
        compQCount ckaOpQ ckaSampQ (fun _ => 1) R.handle +
        compQCount ckaOpQ ckaSampQ (fun _ => 1) R.finish := by
  refine (fig8RedQCount_guardRed_le (I := prngTargetIface ℓ Pt) _ _ _ _ _ rfl rfl rfl).trans ?_
  refine fig8RedQCount_compilePureAuxRed_le (I₂ := prngTargetIface ℓ Pt)
    (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    (exprQCount_fig8SplitIn idOf) rfl exprQCount_fig8AdaptQ exprQCount_fig8AdaptR rfl rfl
    ckaOpQ ckaSampQ (fun _ => 1)
    (fun o => (ckaOpMacro_qCount idOf B0 o).le)
    (fun s => by cases s <;> rfl)
    (fun g => by cases g <;> rfl) R

theorem fig8RedQCount_compilePrngDFAtomic_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (idOf : Party → IdentityKey) (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _ _
      .unit .unit .bool .bool) :
    fig8RedQCount (I := prngTargetIface ℓ Pt)
      (compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) ≤
      compQCount ckaOpQ ckaSampQ (fun _ => 1) R.init +
        compQCount ckaOpQ ckaSampQ (fun _ => 1) R.handle +
        compQCount ckaOpQ ckaSampQ (fun _ => 1) R.finish := by
  refine (fig8RedQCount_guardRed_le (I := prngTargetIface ℓ Pt) _ _ _ _ _ rfl rfl rfl).trans ?_
  refine fig8RedQCount_compilePureAuxRed_le (I₂ := prngTargetIface ℓ Pt)
    (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    (exprQCount_fig8SplitIn idOf) rfl exprQCount_fig8AdaptQDF exprQCount_fig8AdaptRDF rfl rfl
    ckaOpQ ckaSampQ (fun _ => 1)
    (fun o => (ckaOpMacro_qCount idOf B0 o).le)
    (fun s => by cases s <;> rfl)
    (fun g => by cases g <;> rfl) R

theorem fig8RedQCount_compileFsAtomic_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (idOf : Party → IdentityKey) (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _ _
      .unit .unit .bool .bool) :
    fig8RedQCount (I := fsaeadHeaderIface ℓ Pt)
      (compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) ≤
      compQCount ckaOpQ ckaSampQ (fun _ => 1) R.init +
        compQCount ckaOpQ ckaSampQ (fun _ => 1) R.handle +
        compQCount ckaOpQ ckaSampQ (fun _ => 1) R.finish := by
  refine (fig8RedQCount_guardRed_le (I := fsaeadHeaderIface ℓ Pt) _ _ _ _ _ rfl rfl rfl).trans ?_
  refine fig8RedQCount_compilePureAuxRed_le (I₂ := fsaeadHeaderIface ℓ Pt)
    (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    (exprQCount_fig8SplitIn idOf) rfl exprQCount_fig8AdaptQ exprQCount_fig8AdaptR rfl rfl
    ckaOpQ ckaSampQ (fun _ => 1)
    (fun o => (ckaOpMacro_qCount idOf B0 o).le)
    (fun s => by cases s <;> rfl)
    (fun g => by cases g <;> rfl) R

theorem fig8RedQCount_compileFsDFAtomic_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (idOf : Party → IdentityKey) (B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ _ _
      .unit .unit .bool .bool) :
    fig8RedQCount (I := fsaeadHeaderIface ℓ Pt)
      (compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) ≤
      compQCount ckaOpQ ckaSampQ (fun _ => 1) R.init +
        compQCount ckaOpQ ckaSampQ (fun _ => 1) R.handle +
        compQCount ckaOpQ ckaSampQ (fun _ => 1) R.finish := by
  refine (fig8RedQCount_guardRed_le (I := fsaeadHeaderIface ℓ Pt) _ _ _ _ _ rfl rfl rfl).trans ?_
  refine fig8RedQCount_compilePureAuxRed_le (I₂ := fsaeadHeaderIface ℓ Pt)
    (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    (exprQCount_fig8SplitIn idOf) rfl exprQCount_fig8AdaptQDF exprQCount_fig8AdaptRDF rfl rfl
    ckaOpQ ckaSampQ (fun _ => 1)
    (fun o => (ckaOpMacro_qCount idOf B0 o).le)
    (fun s => by cases s <;> rfl)
    (fun g => by cases g <;> rfl) R

theorem fig8RedQCount_dummyFig8SmRed_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T) :
    fig8RedQCount (I := I)
      (dummyFig8SmRed (Pt := Pt) ℓ C Dh encPt encT lam (withAtomicSmp I)) = 0 := rfl

theorem fig8RedQCount_dummyFig8SmDFRed_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T) :
    fig8RedQCount (I := I)
      (dummyFig8SmDFRed (Pt := Pt) ℓ C Dh encPt encT lam (withAtomicSmp I)) = 0 := rfl

/-! ### §6.3 Multi-FS Router Query Counts & Compiler Transfers -/

private def fsOpIsQ {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl _ => 0
  | .inr _ => 1

private theorem exprQCount_liftStaticE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (opQ : (dynExtOps O).Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      exprQCount opQ (liftStaticE e) = exprQCount (fun o => opQ (.inl o)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by dsimp only [liftStaticE, exprQCount]; congr 1; exact exprQCount_liftStaticE opQ a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprQCount_liftStaticE opQ a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftStaticE, exprQCount]
      rw [exprQCount_liftStaticE opQ a, exprQCount_liftStaticE opQ b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftStaticE, exprQCount]
      rw [exprQCount_liftStaticE opQ a, exprQCount_liftStaticE opQ b, exprQCount_liftStaticE opQ c]

private theorem compQCount_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (opQ : (dynExtOps O).Op → ℕ) (sQ : I.smp.Samp → ℕ) (qQ : I.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      compQCount opQ sQ qQ (liftStaticC c) = compQCount (fun o => opQ (.inl o)) sQ qQ c
  | _, _, .ret e => exprQCount_liftStaticE opQ e
  | _, _, .bind c k => by
      dsimp only [liftStaticC, compQCount]
      rw [compQCount_liftStaticC, compQCount_liftStaticC]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftStaticC, compQCount]
      rw [exprQCount_liftStaticE, compQCount_liftStaticC, compQCount_liftStaticC]
  | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [liftStaticC, compQCount]; rw [exprQCount_liftStaticE]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftStaticC, compQCount]; rw [exprQCount_liftStaticE, compQCount_liftStaticC]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftStaticC, compQCount]
      rw [exprQCount_liftStaticE, compQCount_liftStaticC, exprQCount_liftStaticE]
  | _, _, .foldM _ l z f => by
      dsimp only [liftStaticC, compQCount]
      rw [exprQCount_liftStaticE, exprQCount_liftStaticE, compQCount_liftStaticC]

private theorem exprQCount_liftFsExprExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t),
      exprQCount (dynFig8OpIsQ (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (lam := lam))
        (liftFsExprExt ℓ Pt C Dh encPt encT lam e) = exprQCount dynFsOpIsQ e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      have ha := exprQCount_liftFsExprExt (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) a
      rcases o with (p | o') | (isB | odd)
      · exact congrArg (0 + ·) ha
      · exact congrArg (1 + ·) ha
      · exact congrArg (0 + ·) ha
      · exact congrArg (0 + ·) ha
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprQCount_liftFsExprExt a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftFsExprExt, exprQCount]
      rw [exprQCount_liftFsExprExt a, exprQCount_liftFsExprExt b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftFsExprExt, exprQCount]
      rw [exprQCount_liftFsExprExt a, exprQCount_liftFsExprExt b, exprQCount_liftFsExprExt c]

private theorem compQCount_liftBaseSampExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} (s : UniformSamplerTag ReductionDsl.AtomicBaseUnif)
    (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ _) :
    compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
        (liftBaseSampExt ℓ Pt C Dh encPt encT lam s e) = exprQCount dynFig8OpIsQ e := by
  rcases s with _ | _ | (_ | _ | _) <;>
    (dsimp only [liftBaseSampExt, compQCount, atomicSampIsQ]; omega)

private theorem compQCount_liftFsCoinCompExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (ReductionDsl.coinOnlyBaseIface ℓ Pt) Γ t),
      compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
        (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam c) =
        compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 0) c
  | _, _, .ret e => exprQCount_liftFsExprExt e
  | _, _, .bind c k => by
      dsimp only [liftFsCoinCompExt, compQCount]
      rw [compQCount_liftFsCoinCompExt, compQCount_liftFsCoinCompExt]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftFsCoinCompExt, compQCount]
      rw [exprQCount_liftFsExprExt, compQCount_liftFsCoinCompExt, compQCount_liftFsCoinCompExt]
  | _, _, .sample s e => by
      dsimp only [liftFsCoinCompExt, compQCount]
      rw [compQCount_liftBaseSampExt, exprQCount_liftFsExprExt]; omega
  | _, _, .query g _ => nomatch g
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftFsCoinCompExt, compQCount]
      rw [exprQCount_liftFsExprExt, compQCount_liftFsCoinCompExt]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftFsCoinCompExt, compQCount]
      rw [exprQCount_liftFsExprExt, compQCount_liftFsCoinCompExt, exprQCount_liftFsExprExt]
  | _, _, .foldM _ l z f => by
      dsimp only [liftFsCoinCompExt, compQCount]
      rw [exprQCount_liftFsExprExt, exprQCount_liftFsExprExt, compQCount_liftFsCoinCompExt]

private theorem compQCount_liftFsSlotCompExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (qQ : (ReductionDsl.slotOtccaTargetIface ℓ Pt).Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (ReductionDsl.slotOtccaTargetIface ℓ Pt) Γ t),
      compQCount dynFig8OpIsQ (fun _ => 0) qQ (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) =
        compQCount dynFsOpIsQ (fun _ => 0) qQ c
  | _, _, .ret e => exprQCount_liftFsExprExt e
  | _, _, .bind c k => by
      dsimp only [liftFsSlotCompExt, compQCount]
      rw [compQCount_liftFsSlotCompExt, compQCount_liftFsSlotCompExt]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftFsSlotCompExt, compQCount]
      rw [exprQCount_liftFsExprExt, compQCount_liftFsSlotCompExt, compQCount_liftFsSlotCompExt]
  | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [liftFsSlotCompExt, compQCount]; rw [exprQCount_liftFsExprExt]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftFsSlotCompExt, compQCount]
      rw [exprQCount_liftFsExprExt, compQCount_liftFsSlotCompExt]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftFsSlotCompExt, compQCount]
      rw [exprQCount_liftFsExprExt, compQCount_liftFsSlotCompExt, exprQCount_liftFsExprExt]
  | _, _, .foldM _ l z f => by
      dsimp only [liftFsSlotCompExt, compQCount]
      rw [exprQCount_liftFsExprExt, exprQCount_liftFsExprExt, compQCount_liftFsSlotCompExt]

private theorem compQCount_liftNoQuerySlotCompExt_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (ReductionDsl.slotOtccaTargetIface ℓ Pt) Γ t),
      compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
        (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none c) ≤
        compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 0) c
  | _, _, .ret e => (exprQCount_liftFsExprExt e).le
  | _, _, .bind c k => Nat.add_le_add (compQCount_liftNoQuerySlotCompExt_le c)
      (compQCount_liftNoQuerySlotCompExt_le k)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftNoQuerySlotCompExt, compQCount]
      rw [exprQCount_liftFsExprExt]
      exact Nat.add_le_add
        (Nat.add_le_add le_rfl
          (compQCount_liftNoQuerySlotCompExt_le (Dh := Dh) (encPt := encPt) (lam := lam) c))
        (compQCount_liftNoQuerySlotCompExt_le (Dh := Dh) (encPt := encPt) (lam := lam) d)
  | _, _, .sample s e => by
      dsimp only [liftNoQuerySlotCompExt, compQCount]
      rw [compQCount_liftBaseSampExt, exprQCount_liftFsExprExt]; omega
  | _, _, .query g e => by
      cases g <;> (dsimp only [liftNoQuerySlotCompExt, compQCount]; rw [exprQCount_renameM]; simp only [exprQCount]; omega)
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftNoQuerySlotCompExt, compQCount]
      rw [exprQCount_liftFsExprExt]
      exact Nat.add_le_add_left
        (compQCount_liftNoQuerySlotCompExt_le (Dh := Dh) (encPt := encPt) (lam := lam) b) _
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftNoQuerySlotCompExt, compQCount]
      rw [exprQCount_liftFsExprExt, exprQCount_liftFsExprExt]
      exact Nat.add_le_add_right
        (Nat.add_le_add_left
          (compQCount_liftNoQuerySlotCompExt_le (Dh := Dh) (encPt := encPt) (lam := lam) p) _) _
  | _, _, .foldM _ l z f => by
      dsimp only [liftNoQuerySlotCompExt, compQCount]
      rw [exprQCount_liftFsExprExt, exprQCount_liftFsExprExt]
      exact Nat.add_le_add_left
        (compQCount_liftNoQuerySlotCompExt_le (Dh := Dh) (encPt := encPt) (lam := lam) f) _

private theorem exprQCount_aeadKEncExprExt {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    exprQCount dynFsOpIsQ (aeadKEncExprExt ℓ (Pt := Pt) C encT) = 3 := by
  dsimp only [aeadKEncExprExt, exprQCount]
  simp only [exprQCount_liftStaticE]
  simp only [exprQCount,
    Computational.Proofs.ReductionDsl.FsAtomicOps.saltOfSlotAdExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.pkLitExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk,
    Computational.Proofs.WordRAM.Session.DynIdBase.dynPartyIdKeyE,
    Computational.Proofs.WordRAM.Session.DynIdBase.dynIdKeyE, dynFsOpIsQ]

private theorem exprQCount_aeadKDecExprExt {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    exprQCount dynFsOpIsQ (aeadKDecExprExt ℓ (Pt := Pt) C encT) = 3 := by
  dsimp only [aeadKDecExprExt, exprQCount]
  simp only [exprQCount_liftStaticE]
  simp only [exprQCount,
    Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSignalHdrExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.lHeaderExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.pkLitExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk,
    Computational.Proofs.WordRAM.Session.DynIdBase.dynPartyIdKeyE,
    Computational.Proofs.WordRAM.Session.DynIdBase.dynIdKeyE,
    exprQCount_renameM, dynFsOpIsQ]

private theorem exprQCount_aeadREncExprExt {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    exprQCount dynFsOpIsQ (aeadREncExprExt ℓ (Pt := Pt) C encT) = 4 := by
  dsimp only [aeadREncExprExt, exprQCount]
  rw [exprQCount_liftStaticE, exprQCount_renameM, exprQCount_aeadKEncExprExt]
  rfl

private theorem exprQCount_aeadRDecExprExt {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    exprQCount dynFsOpIsQ (aeadRDecExprExt ℓ (Pt := Pt) C encT) = 4 := by
  dsimp only [aeadRDecExprExt, exprQCount]
  rw [exprQCount_liftStaticE, exprQCount_liftStaticE, exprQCount_renameM, exprQCount_aeadKDecExprExt]
  rfl

private def hybOpQ : Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp → ℕ
  | .inl () => 2
  | .inr .enc => 4
  | .inr .dec => 4
  | .inr .eqAD => 2
  | _ => 0

private def swOpQ :
    Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp) → ℕ
  | .inl .enc | .inl .dec => 3
  | .inr (.inl .enc) | .inr (.inl .dec) => 4
  | .inl .eqAD | .inr (.inl .eqAD) => 2
  | .inr (.inr .hdrOf) => 1
  | _ => 0

private theorem exprQCount_hybOpMacroExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey} :
    ∀ (o : Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp),
      exprQCount dynFsOpIsQ (hybOpMacroExt ℓ (Pt := Pt) C encT o) = hybOpQ o
  | .inl () => by
      change exprQCount dynFsOpIsQ (liftStaticE (Computational.Proofs.ReductionDsl.FsAtomicOps.chainGenExpr
        ℓ Pt C encT (Γ := [.prod .nat ReductionDsl.BV256]) (.snd (.var .zero)))) = 2
      rw [exprQCount_liftStaticE]; rfl
  | .inr .enc => exprQCount_aeadREncExprExt
  | .inr .dec => exprQCount_aeadRDecExprExt
  | .inr .saltOf | .inr .eqSalt => rfl
  | .inr .eqAD => by
      change exprQCount dynFsOpIsQ (liftStaticE (Computational.Proofs.ReductionDsl.FsAtomicOps.eqFig8PubAdExpr
        ℓ Pt C encT (Γ := [.prod ReductionDsl.fig8PubAdT ReductionDsl.fig8PubAdT])
        (.fst (.var .zero)) (.snd (.var .zero)))) = 2
      rw [exprQCount_liftStaticE]
      simp only [Computational.Proofs.ReductionDsl.FsAtomicOps.eqFig8PubAdExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.optPtEqExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.eqLpubExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
        Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk,
        exprQCount, exprQCount_renameM, dynFsOpIsQ]
  | .inr .eqM => by
      change exprQCount dynFsOpIsQ (liftStaticE (Computational.Proofs.ReductionDsl.FsAtomicOps.eqPlainExpr
        ℓ Pt C encT (Γ := [.prod ReductionDsl.PlainT ReductionDsl.PlainT])
        (.fst (.var .zero)) (.snd (.var .zero)))) = 0
      rw [exprQCount_liftStaticE]; rfl
  | .inr .eqC => by
      change exprQCount dynFsOpIsQ (liftStaticE (Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr
        ℓ Pt C encT (Γ := [.prod ReductionDsl.wireSaltCtT ReductionDsl.wireSaltCtT])
        (.fst (.var .zero)) (.snd (.var .zero)))) = 0
      rw [exprQCount_liftStaticE]; rfl

private theorem exprQCount_swOpMacroExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey} :
    ∀ (o : Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)),
      exprQCount dynFsOpIsQ (swOpMacroExt ℓ (Pt := Pt) C encT o) = swOpQ o
  | .inl .enc => exprQCount_aeadKEncExprExt
  | .inl .dec => exprQCount_aeadKDecExprExt
  | .inr (.inl .enc) => exprQCount_aeadREncExprExt
  | .inr (.inl .dec) => exprQCount_aeadRDecExprExt
  | .inl .saltOf | .inr (.inl .saltOf) => by
      change exprQCount dynFsOpIsQ (liftStaticE (Computational.Proofs.ReductionDsl.FsAtomicOps.saltOfSlotAdExpr
        ℓ Pt C encT (Γ := [ReductionDsl.slotAdT]) (.var .zero))) = 0
      rw [exprQCount_liftStaticE]; rfl
  | .inl .eqM | .inr (.inl .eqM) => by
      change exprQCount dynFsOpIsQ (liftStaticE (Computational.Proofs.ReductionDsl.FsAtomicOps.eqPlainExpr
        ℓ Pt C encT (Γ := [.prod ReductionDsl.PlainT ReductionDsl.PlainT])
        (.fst (.var .zero)) (.snd (.var .zero)))) = 0
      rw [exprQCount_liftStaticE]; rfl
  | .inl .eqC | .inr (.inl .eqC) => by
      change exprQCount dynFsOpIsQ (liftStaticE (Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr
        ℓ Pt C encT (Γ := [.prod ReductionDsl.wireSaltCtT ReductionDsl.wireSaltCtT])
        (.fst (.var .zero)) (.snd (.var .zero)))) = 0
      rw [exprQCount_liftStaticE]; rfl
  | .inl .eqSalt | .inr (.inl .eqSalt) => by
      change exprQCount dynFsOpIsQ (liftStaticE (Computational.Proofs.ReductionDsl.FsAtomicOps.eqSaltExpr
        ℓ Pt C encT (Γ := [.prod ReductionDsl.BV256 ReductionDsl.BV256])
        (.fst (.var .zero)) (.snd (.var .zero)))) = 0
      rw [exprQCount_liftStaticE]; rfl
  | .inl .eqAD | .inr (.inl .eqAD) => by
      change exprQCount dynFsOpIsQ (liftStaticE (Computational.Proofs.ReductionDsl.FsAtomicOps.eqSlotAdExpr
        ℓ Pt C encT (Γ := [.prod ReductionDsl.slotAdT ReductionDsl.slotAdT])
        (.fst (.var .zero)) (.snd (.var .zero)))) = 2
      rw [exprQCount_liftStaticE]
      simp only [Computational.Proofs.ReductionDsl.FsAtomicOps.eqSlotAdExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.eqFig8PubAdExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.optPtEqExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.eqLpubExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
        Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk,
        exprQCount, exprQCount_renameM, dynFsOpIsQ]
  | .inr (.inr .idsOf) => rfl
  | .inr (.inr .hdrOf) => by
      change exprQCount dynFsOpIsQ (liftStaticE (Computational.Proofs.ReductionDsl.FsAtomicOps.lHeaderExpr
        ℓ Pt C encT (Γ := [ReductionDsl.slotAdT]) (.var .zero))) = 1
      rw [exprQCount_liftStaticE]
      simp only [Computational.Proofs.ReductionDsl.FsAtomicOps.lHeaderExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.pkLitExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
        Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk, exprQCount, dynFsOpIsQ]
  | .inr (.inr .eqHdr) => by
      change exprQCount dynFsOpIsQ (liftStaticE (Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSignalHdrExpr
        ℓ Pt C encT (Γ := [.prod ReductionDsl.wireSignalHdrT ReductionDsl.wireSignalHdrT])
        (.fst (.var .zero)) (.snd (.var .zero)))) = 0
      rw [exprQCount_liftStaticE]
      simp only [Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSignalHdrExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, exprQCount, exprQCount_renameM,
        dynFsOpIsQ]
  | .inr (.inr .fitPlainOp) => by
      change exprQCount dynFsOpIsQ (liftStaticE (Computational.Proofs.ReductionDsl.FsAtomicOps.fitPlainExpr
        ℓ Pt C encT (Γ := [ReductionDsl.B 32]) (.var .zero))) = 0
      rw [exprQCount_liftStaticE]; rfl

private theorem compQCount_sampleIdealComp_le {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : ReductionDsl.AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ} (b : ReductionDsl.AtomicBaseUnif),
      compQCount fsOpIsQ (fun _ => 0) (fun _ => 0) (sampU (Γ := Γ) b) = 0) :
    compQCount fsOpIsQ (fun _ => 0) (fun _ => 0)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp ℓ Pt C encT sampU) ≤ 2 := by
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp,
    Computational.Proofs.ReductionDsl.FsAtomicOps.sampleU64Comp, compQCount]
  rw [hU]
  simp only [Computational.Proofs.ReductionDsl.FsAtomicOps.exprWkTop1,
    Computational.Proofs.ReductionDsl.FsAtomicOps.lHeaderExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.signalEncodeSerOnlyExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.saltOfSlotAdExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.pkLitExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.idKeyLitExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk,
    exprQCount, exprQCount_renameM, fsOpIsQ]
  omega

private theorem dynFsOpIsQ_inl {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (fun o => dynFsOpIsQ (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (.inl o)) =
      fsOpIsQ (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) := by
  funext o; cases o <;> rfl

private theorem compQCount_slotSwMacroBundleExt_samp_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {encT : Pt → PublicKey}
    (s : (CryptoGames.AEAD.Costed.slotOtccaIface C
      Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT 1).smp.Samp) :
    compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 0)
      ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ 2 := by
  rcases s with ⟨⟩ | (_ | _ | b)
  · change compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 0)
      (liftStaticC (Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp ℓ Pt C encT
        (I := ReductionDsl.slotOtccaTargetIface ℓ Pt)
        (fun b => Comp.sample (I := ReductionDsl.slotOtccaTargetIface ℓ Pt) (.base b) .unit))) ≤ 2
    rw [compQCount_liftStaticC, dynFsOpIsQ_inl]
    exact compQCount_sampleIdealComp_le
      (I := ReductionDsl.slotOtccaTargetIface ℓ Pt)
      (fun b => Comp.sample (I := ReductionDsl.slotOtccaTargetIface ℓ Pt) (.base b) .unit)
      (fun _ => rfl)
  · change compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 0)
      (liftStaticC (Comp.sample (I := ReductionDsl.slotOtccaTargetIface ℓ Pt)
        .bool .unit)) ≤ 2
    rw [compQCount_liftStaticC]; exact Nat.zero_le _
  · change compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 0)
      (liftStaticC (Comp.sample (I := ReductionDsl.slotOtccaTargetIface ℓ Pt)
        (.index _) .unit)) ≤ 2
    rw [compQCount_liftStaticC]; exact Nat.zero_le _
  · cases b
    · change compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 0)
        (liftStaticC (Computational.Proofs.ReductionDsl.FsAtomicOps.sampleMsgKeyComp ℓ Pt C encT
          (I := ReductionDsl.slotOtccaTargetIface ℓ Pt)
          (fun b => Comp.sample (I := ReductionDsl.slotOtccaTargetIface ℓ Pt) (.base b) .unit))) ≤ 2
      rw [compQCount_liftStaticC, dynFsOpIsQ_inl]
      simp only [Computational.Proofs.ReductionDsl.FsAtomicOps.sampleMsgKeyComp,
        compQCount, exprQCount]
      omega
    · change compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 0)
        (liftStaticC (Comp.sample (I := ReductionDsl.slotOtccaTargetIface ℓ Pt)
          (.base .bv256) .unit)) ≤ 2
      rw [compQCount_liftStaticC]; exact Nat.zero_le _

private theorem compQCount_slotSaltEncC_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {encT : Pt → PublicKey}
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (b : Bool) (qSim : ℕ) :
    compQCount swOpQ (fun _ => 2) (fun _ => 0)
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Pt := Pt) (Γ := [])
        C codec ℓ encT Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf 1 1 b qSim) ≤ 25 := by
  dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC,
    CryptoGames.Ratchet.LibsignalInst.Costed.slotKeyOfC,
    CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotIdealC,
    CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotSeedC,
    CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotMsgKeyC,
    CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE,
    CryptoGames.Ratchet.LibsignalInst.Costed.encKE,
    CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, compQCount, exprQCount, swOpQ]
  omega

private theorem compQCount_slotSaltDecC_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {encT : Pt → PublicKey}
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (nf b : Bool) (qSim : ℕ) :
    compQCount swOpQ (fun _ => 2) (fun _ => 0)
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Pt := Pt) (Γ := [])
        C codec ℓ encT Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf 1 1 nf b qSim) ≤ 25 := by
  cases nf <;>
    (simp only [CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC,
      CryptoGames.Ratchet.LibsignalInst.Costed.slotKeyOfC,
      CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotMsgKeyC,
      CryptoGames.Ratchet.LibsignalInst.Costed.orE,
      CryptoGames.Ratchet.LibsignalInst.Costed.isSlotChalSaltE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqChalSomeE,
      CryptoGames.Ratchet.LibsignalInst.Costed.decKE,
      CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqADE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqCE,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, compQCount, exprQCount, swOpQ,
      Bool.false_eq_true, ↓reduceIte]
     omega)

private theorem compQCount_bind_ret_renameM_ret {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {a b c : Ty S}
    {opQ : O.Op → ℕ} {sQ : I.smp.Samp → ℕ} {qQ : I.Tag → ℕ}
    (e1 : Expr O Γ a) (ξ : ∀ ⦃u⦄, ReductionDsl.Var Δ u → ReductionDsl.Var (a :: Γ) u)
    (step : Comp O I Δ b) (e2 : Expr O (b :: a :: Γ) c)
    (h1 : exprQCount opQ e1 = 0) (h2 : exprQCount opQ e2 = 0)
    (hs : compQCount opQ sQ qQ step ≤ 25) :
    compQCount opQ sQ qQ (Comp.bind (.ret e1) (Comp.bind (step.renameM ξ) (.ret e2))) ≤ 25 := by
  dsimp only [compQCount]
  rw [compQCount_renameM, h1, h2]
  omega

private theorem compQCount_liftNoQuery_compilePure_slotSw_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    {Γ t} (src : Comp
      (Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf (Pt := Pt) ℓ C encT
        Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf)
      (CryptoGames.AEAD.Costed.slotOtccaIface C
        Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT 1) Γ t) :
    compQCount (I := fsaeadHeaderIface ℓ Pt) dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
        (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤
      compQCount swOpQ (fun _ => 2) (fun _ => 0) src := by
  have hQ : ∀ g, compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 0)
      ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) ≤ 0 := by
    intro g; cases g <;> exact le_rfl
  refine (compQCount_liftNoQuerySlotCompExt_le
    (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) src)).trans ?_
  refine (compQCount_compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    dynFsOpIsQ (fun _ => 0) (fun _ => 0) src).le.trans ?_
  refine compQCount_mono ?_
    (compQCount_slotSwMacroBundleExt_samp_le (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
    hQ src
  intro o
  exact (exprQCount_swOpMacroExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) o).le

private theorem compQCount_slotOtccaImplExt_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} (nf : Bool) (qSim : ℕ) :
    ∀ g : ReductionDsl.OTCCATag,
      compQCount (I := fsaeadHeaderIface ℓ Pt) dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
        (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim g) ≤ 25
  | .enc => by
      dsimp only [slotOtccaImplExt]
      exact compQCount_bind_ret_renameM_ret _ _ _ _ rfl rfl
        ((compQCount_liftNoQuery_compilePure_slotSw_le _).trans
          (compQCount_slotSaltEncC_le
            Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec false qSim))
  | .dec => by
      dsimp only [slotOtccaImplExt]
      exact compQCount_bind_ret_renameM_ret _ _ _ _ rfl rfl
        ((compQCount_liftNoQuery_compilePure_slotSw_le _).trans
          (compQCount_slotSaltDecC_le
            Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec nf false qSim))

/-- Sharp per-tag AST query-count cap for `routerQueryMacroExt` (satisfies `1000 * routerQCap g ≤ routerQLenCap g`). -/
@[expose] def routerQCap : FSHdrTag → ℕ
  | .tr => 110
  | .ch => 115
  | .cs => 20
  | .cr => 5
  | .dl => 150
  | .ij => 145

theorem routerQCap_mul_le_routerQLenCap (g : FSHdrTag) :
    1000 * routerQCap g ≤ routerQLenCap g := by
  cases g <;> decide

private theorem compQCount_genUpToBody_le {CK MK AD M C : Type}
    [SampleableType CK] [SampleableType MK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C) (G : ℕ → _root_.PRGScheme CK (CK × MK))
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface _ T} {Γ : List (Ty _)}
    (sQ : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1))).smp.Samp → ℕ)
    (qQ : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1))).Tag → ℕ)
    (hs0 : ∀ s, sQ (.inr s) = 0) (maxSkip jPos : ℕ) :
    compQCount hybOpQ sQ qQ
      (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos) ≤ 4 := by
  have h1 := hs0 (.base false); have h2 := hs0 (.base true)
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.genUpToBody,
    CryptoGames.FSAEAD.Thm5.Costed.genStepKcBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
    CryptoGames.FSAEAD.Thm5.Costed.hsB, CryptoGames.FSAEAD.Thm5.Costed.hsLastSent,
    CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt, CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx,
    CryptoGames.FSAEAD.Thm5.Costed.hsEnded, CryptoGames.FSAEAD.Thm5.Costed.hsWin,
    CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsInTransit,
    CryptoGames.FSAEAD.Thm5.Costed.hsChalls, CryptoGames.FSAEAD.Thm5.Costed.hsNKeys,
    CryptoGames.FSAEAD.Thm5.Costed.hsKeysT, CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey,
    CryptoGames.FSAEAD.Thm5.Costed.hsSkipped,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    compQCount, exprQCount, hybOpQ] at *
  omega

private theorem compQCount_encIdxBody_le {CK MK AD M C : Type}
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C) (G : ℕ → _root_.PRGScheme CK (CK × MK))
    {ι : Type} {T : OracleSpec ι} {I : Iface _ T} {Γ : List (Ty _)}
    (sQ : I.smp.Samp → ℕ) (qQ : I.Tag → ℕ) (mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ I Δ _)
    (hId : ∀ {Δ} (e : Expr _ Δ _), compQCount hybOpQ sQ qQ (sampleIdeal e) ≤ exprQCount hybOpQ e + 2)
    (specialEnc : Option (∀ {Δ}, Expr _ Δ _ → Comp _ I Δ _))
    (hSpec : ∀ sE, specialEnc = some sE →
      ∀ {Δ} (e : Expr _ Δ _), compQCount hybOpQ sQ qQ (sE e) ≤ 2 * exprQCount hybOpQ e + 27) :
    compQCount hybOpQ sQ qQ
      (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Γ) ae G 1 1 mSlot sampleIdeal specialEnc) ≤ 35 := by
  let eTy : Ty (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) :=
    .prod (.prod .nat (.prod (.base .ad) (.base .msg))) CryptoGames.FSAEAD.Thm5.Costed.hsTy
  have h1 := hId (Δ := eTy :: Γ) (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))
  dsimp only [Expr.v0, exprQCount] at h1
  cases hsp : specialEnc with
  | none =>
      dsimp only [CryptoGames.FSAEAD.Thm5.Costed.encIdxBody,
        CryptoGames.FSAEAD.Thm5.Costed.isCompromisedE, CryptoGames.FSAEAD.Thm5.Costed.isCompromisedBody,
        CryptoGames.FSAEAD.Thm5.Costed.callE, CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt,
        CryptoGames.FSAEAD.Thm5.Costed.hsKeysT, CryptoGames.FSAEAD.Thm5.Costed.aeadEncE,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
        compQCount, exprQCount, hybOpQ]
      omega
  | some sE =>
      have h2 := hSpec sE hsp (Δ := eTy :: Γ)
        (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))
      dsimp only [Expr.v0, exprQCount] at h2
      dsimp only [CryptoGames.FSAEAD.Thm5.Costed.encIdxBody,
        CryptoGames.FSAEAD.Thm5.Costed.isCompromisedE, CryptoGames.FSAEAD.Thm5.Costed.isCompromisedBody,
        CryptoGames.FSAEAD.Thm5.Costed.callE, CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt,
        CryptoGames.FSAEAD.Thm5.Costed.hsKeysT, CryptoGames.FSAEAD.Thm5.Costed.aeadEncE,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
        compQCount, exprQCount, hybOpQ]
      omega

private theorem compQCount_decIdxBody_le {CK MK AD M C : Type}
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C) (G : ℕ → _root_.PRGScheme CK (CK × MK))
    {ι : Type} {T : OracleSpec ι} {I : Iface _ T} {Γ : List (Ty _)}
    (sQ : I.smp.Samp → ℕ) (qQ : I.Tag → ℕ) (mSlot : ℕ)
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ I Δ _))
    (hSpec : ∀ sD, specialDec = some sD →
      ∀ {Δ} (e : Expr _ Δ _), compQCount hybOpQ sQ qQ (sD e) ≤ exprQCount hybOpQ e + 25) :
    compQCount hybOpQ sQ qQ
      (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I) (Γ := Γ) ae G 1 1 mSlot specialDec) ≤ 31 := by
  cases hsp : specialDec with
  | none =>
      dsimp only [CryptoGames.FSAEAD.Thm5.Costed.decIdxBody,
        CryptoGames.FSAEAD.Thm5.Costed.isCompromisedE, CryptoGames.FSAEAD.Thm5.Costed.isCompromisedBody,
        CryptoGames.FSAEAD.Thm5.Costed.callE, CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt,
        CryptoGames.FSAEAD.Thm5.Costed.hsKeysT, CryptoGames.FSAEAD.Thm5.Costed.aeadDecE,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
        compQCount, exprQCount, hybOpQ]; omega
  | some sD =>
      let dTy : Ty (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) :=
        .prod (.prod (.opt (.base .msg)) (.prod .nat (.prod (.base .ad) (.base .ct))))
          CryptoGames.FSAEAD.Thm5.Costed.hsTy
      have h1 := hSpec sD hsp (Δ := dTy :: Γ)
        (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
          (.snd (.snd (.snd (.fst .v0)))))
      dsimp only [Expr.v0, exprQCount] at h1
      dsimp only [CryptoGames.FSAEAD.Thm5.Costed.decIdxBody,
        CryptoGames.FSAEAD.Thm5.Costed.isCompromisedE, CryptoGames.FSAEAD.Thm5.Costed.isCompromisedBody,
        CryptoGames.FSAEAD.Thm5.Costed.callE, CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt,
        CryptoGames.FSAEAD.Thm5.Costed.hsKeysT, CryptoGames.FSAEAD.Thm5.Costed.aeadDecE,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
        compQCount, exprQCount, hybOpQ]
      omega

private theorem compQCount_senderKeyBody_le {CK MK AD M C : Type}
    [SampleableType CK] [SampleableType MK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C) (G : ℕ → _root_.PRGScheme CK (CK × MK))
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface _ T} {Γ : List (Ty _)}
    (sQ : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1))).smp.Samp → ℕ)
    (qQ : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1))).Tag → ℕ)
    (hs0 : ∀ s, sQ (.inr s) = 0) (q : ℕ) :
    compQCount hybOpQ sQ qQ
      (CryptoGames.FSAEAD.Thm5.Costed.senderKeyBody (I₀ := I₀) (Γ := Γ) ae G 1 1 q) ≤ 2 := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.senderKeyBody,
    CryptoGames.FSAEAD.Thm5.Costed.revealBody,
    CryptoGames.FSAEAD.Thm5.Costed.chainFromC,
    CryptoGames.FSAEAD.Thm5.Costed.chainFromBody,
    CryptoGames.FSAEAD.Thm5.Costed.prgGenE,
    CryptoGames.FSAEAD.Thm5.Costed.callC,
    CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt,
    CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey,
    CryptoGames.FSAEAD.Thm5.Costed.hsLastSent,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, compQCount, exprQCount, hybOpQ]
  have h1 := hs0 (.base true)
  omega

private theorem compQCount_corruptSenderBody_le {CK MK AD M C : Type}
    [SampleableType CK] [SampleableType MK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C) (G : ℕ → _root_.PRGScheme CK (CK × MK))
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface _ T} {Γ : List (Ty _)}
    (sQ : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1))).smp.Samp → ℕ)
    (qQ : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1))).Tag → ℕ)
    (hs0 : ∀ s, sQ (.inr s) = 0) (q : ℕ) (la : Bool) :
    compQCount hybOpQ sQ qQ
      (CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody (I₀ := I₀) (Γ := Γ) ae G 1 1 q la) ≤ 8 := by
  have hsk := compQCount_senderKeyBody_le ae G (I₀ := I₀) (Γ := Γ) sQ qQ hs0 q
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody,
    CryptoGames.FSAEAD.Thm5.Costed.mkHS, CryptoGames.FSAEAD.Thm5.Costed.hsB,
    CryptoGames.FSAEAD.Thm5.Costed.hsLastSent, CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt,
    CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx, CryptoGames.FSAEAD.Thm5.Costed.hsEnded,
    CryptoGames.FSAEAD.Thm5.Costed.hsWin, CryptoGames.FSAEAD.Thm5.Costed.hsLf,
    CryptoGames.FSAEAD.Thm5.Costed.hsInTransit, CryptoGames.FSAEAD.Thm5.Costed.hsChalls,
    CryptoGames.FSAEAD.Thm5.Costed.hsNKeys, CryptoGames.FSAEAD.Thm5.Costed.hsKeysT,
    CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey, CryptoGames.FSAEAD.Thm5.Costed.hsSkipped,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, compQCount, exprQCount, hybOpQ]
  omega

private theorem compQCount_receiveBody_le {CK MK AD M C : Type}
    [SampleableType CK] [SampleableType MK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C) (G : ℕ → _root_.PRGScheme CK (CK × MK))
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface _ T} {Γ : List (Ty _)}
    (sQ : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1))).smp.Samp → ℕ)
    (qQ : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1))).Tag → ℕ)
    (hs0 : ∀ s, sQ (.inr s) = 0) (maxSkip jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp _) Δ _))
    (hSpec : ∀ sD, specialDec = some sD →
      ∀ {Δ} (e : Expr _ Δ _), compQCount hybOpQ sQ qQ (sD e) ≤ exprQCount hybOpQ e + 25) :
    compQCount hybOpQ sQ qQ
      (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot la
        specialDec) ≤ 70 := by
  let rTy : Ty (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) :=
    .prod (.prod (.opt (.base .msg)) (.prod (.base .ad) (.prod .nat (.base .ct))))
      CryptoGames.FSAEAD.Thm5.Costed.stTy
  have hg := compQCount_genUpToBody_le ae G (I₀ := I₀) (Γ := rTy :: Γ) sQ qQ hs0 maxSkip jPos
  have hd1 := compQCount_decIdxBody_le ae G (I := I₀.withSamp _) (Γ := rTy :: Γ) sQ qQ mSlot
    specialDec hSpec
  have hd2 := compQCount_decIdxBody_le ae G (I := I₀.withSamp _)
    (Γ := CryptoGames.FSAEAD.Thm5.Costed.stTy :: rTy :: Γ) sQ qQ mSlot specialDec hSpec
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.receiveBody,
    CryptoGames.FSAEAD.Thm5.Costed.prependNewSkippedBody, CryptoGames.FSAEAD.Thm5.Costed.skippedContainsE,
    CryptoGames.FSAEAD.Thm5.Costed.skippedRemoveE, CryptoGames.FSAEAD.Thm5.Costed.skippedRemoveBody,
    CryptoGames.FSAEAD.Thm5.Costed.withSkippedE,
    CryptoGames.FSAEAD.Thm5.Costed.isCompromisedE, CryptoGames.FSAEAD.Thm5.Costed.isCompromisedBody,
    CryptoGames.FSAEAD.Thm5.Costed.genUpToC, CryptoGames.FSAEAD.Thm5.Costed.callC,
    CryptoGames.FSAEAD.Thm5.Costed.callE, CryptoGames.FSAEAD.Thm5.Costed.orE,
    CryptoGames.FSAEAD.Thm5.Costed.isSomeE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
    CryptoGames.FSAEAD.Thm5.Costed.hsB, CryptoGames.FSAEAD.Thm5.Costed.hsLastSent,
    CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt, CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx,
    CryptoGames.FSAEAD.Thm5.Costed.hsEnded, CryptoGames.FSAEAD.Thm5.Costed.hsWin,
    CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsInTransit,
    CryptoGames.FSAEAD.Thm5.Costed.hsChalls, CryptoGames.FSAEAD.Thm5.Costed.hsNKeys,
    CryptoGames.FSAEAD.Thm5.Costed.hsKeysT, CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey,
    CryptoGames.FSAEAD.Thm5.Costed.hsSkipped,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, compQCount, exprQCount, hybOpQ]
  omega

private theorem compQCount_transmitBody_le {CK MK AD M C : Type}
    [SampleableType CK] [SampleableType MK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C) (G : ℕ → _root_.PRGScheme CK (CK × MK))
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface _ T} {Γ : List (Ty _)}
    (sQ : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1))).smp.Samp → ℕ)
    (qQ : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1))).Tag → ℕ)
    (hs0 : ∀ s, sQ (.inr s) = 0) (maxSkip jPos mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp _) Δ _)
    (hId : ∀ {Δ} (e : Expr _ Δ _), compQCount hybOpQ sQ qQ (sampleIdeal e) ≤ exprQCount hybOpQ e + 2)
    (specialEnc : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp _) Δ _))
    (hSpec : ∀ sE, specialEnc = some sE →
      ∀ {Δ} (e : Expr _ Δ _), compQCount hybOpQ sQ qQ (sE e) ≤ 2 * exprQCount hybOpQ e + 27) :
    compQCount hybOpQ sQ qQ
      (CryptoGames.FSAEAD.Thm5.Costed.transmitBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot
        sampleIdeal specialEnc) ≤ 42 := by
  let tTy : Ty (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) :=
    .prod (.prod (.base .ad) (.base .msg)) CryptoGames.FSAEAD.Thm5.Costed.stTy
  have hg := compQCount_genUpToBody_le ae G (I₀ := I₀) (Γ := tTy :: Γ) sQ qQ hs0 maxSkip jPos
  have he := compQCount_encIdxBody_le ae G (I := I₀.withSamp _)
    (Γ := CryptoGames.FSAEAD.Thm5.Costed.stTy :: tTy :: Γ) sQ qQ mSlot
    sampleIdeal hId specialEnc hSpec
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.transmitBody,
    CryptoGames.FSAEAD.Thm5.Costed.genUpToC, CryptoGames.FSAEAD.Thm5.Costed.callC,
    CryptoGames.FSAEAD.Thm5.Costed.mkHS, CryptoGames.FSAEAD.Thm5.Costed.hsB,
    CryptoGames.FSAEAD.Thm5.Costed.hsLastSent, CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt,
    CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx, CryptoGames.FSAEAD.Thm5.Costed.hsEnded,
    CryptoGames.FSAEAD.Thm5.Costed.hsWin, CryptoGames.FSAEAD.Thm5.Costed.hsLf,
    CryptoGames.FSAEAD.Thm5.Costed.hsInTransit, CryptoGames.FSAEAD.Thm5.Costed.hsChalls,
    CryptoGames.FSAEAD.Thm5.Costed.hsNKeys, CryptoGames.FSAEAD.Thm5.Costed.hsKeysT,
    CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey, CryptoGames.FSAEAD.Thm5.Costed.hsSkipped,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, compQCount, exprQCount, hybOpQ]
  omega

private theorem compQCount_challengeBody_le {CK MK AD M C : Type}
    [SampleableType CK] [SampleableType MK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C) (G : ℕ → _root_.PRGScheme CK (CK × MK))
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface _ T} {Γ : List (Ty _)}
    (sQ : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1))).smp.Samp → ℕ)
    (qQ : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1))).Tag → ℕ)
    (hs0 : ∀ s, sQ (.inr s) = 0) (maxSkip jPos mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp _) Δ _)
    (hId : ∀ {Δ} (e : Expr _ Δ _), compQCount hybOpQ sQ qQ (sampleIdeal e) ≤ exprQCount hybOpQ e + 2)
    (specialEnc : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp _) Δ _))
    (hSpec : ∀ sE, specialEnc = some sE →
      ∀ {Δ} (e : Expr _ Δ _), compQCount hybOpQ sQ qQ (sE e) ≤ 2 * exprQCount hybOpQ e + 27) :
    compQCount hybOpQ sQ qQ
      (CryptoGames.FSAEAD.Thm5.Costed.challengeBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot
        sampleIdeal specialEnc) ≤ 42 := by
  let cTy : Ty (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) :=
    .prod (.prod (.base .ad) (.prod (.base .msg) (.base .msg))) CryptoGames.FSAEAD.Thm5.Costed.stTy
  have hg := compQCount_genUpToBody_le ae G (I₀ := I₀) (Γ := cTy :: Γ) sQ qQ hs0 maxSkip jPos
  have he := compQCount_encIdxBody_le ae G (I := I₀.withSamp _)
    (Γ := CryptoGames.FSAEAD.Thm5.Costed.stTy :: cTy :: Γ) sQ qQ mSlot
    sampleIdeal hId specialEnc hSpec
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.challengeBody,
    CryptoGames.FSAEAD.Thm5.Costed.genUpToC, CryptoGames.FSAEAD.Thm5.Costed.callC,
    CryptoGames.FSAEAD.Thm5.Costed.orE, CryptoGames.FSAEAD.Thm5.Costed.isSomeE,
    CryptoGames.FSAEAD.Thm5.Costed.mkHS, CryptoGames.FSAEAD.Thm5.Costed.hsB,
    CryptoGames.FSAEAD.Thm5.Costed.hsLastSent, CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt,
    CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx, CryptoGames.FSAEAD.Thm5.Costed.hsEnded,
    CryptoGames.FSAEAD.Thm5.Costed.hsWin, CryptoGames.FSAEAD.Thm5.Costed.hsLf,
    CryptoGames.FSAEAD.Thm5.Costed.hsInTransit, CryptoGames.FSAEAD.Thm5.Costed.hsChalls,
    CryptoGames.FSAEAD.Thm5.Costed.hsNKeys, CryptoGames.FSAEAD.Thm5.Costed.hsKeysT,
    CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey, CryptoGames.FSAEAD.Thm5.Costed.hsSkipped,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, compQCount, exprQCount, hybOpQ]
  omega

private theorem compQCount_deliverBody_le {CK MK AD M C : Type}
    [SampleableType CK] [SampleableType MK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C) (G : ℕ → _root_.PRGScheme CK (CK × MK))
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface _ T} {Γ : List (Ty _)}
    (sQ : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1))).smp.Samp → ℕ)
    (qQ : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1))).Tag → ℕ)
    (hs0 : ∀ s, sQ (.inr s) = 0) (maxSkip q jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp _) Δ _))
    (hSpec : ∀ sD, specialDec = some sD →
      ∀ {Δ} (e : Expr _ Δ _), compQCount hybOpQ sQ qQ (sD e) ≤ exprQCount hybOpQ e + 25) :
    compQCount hybOpQ sQ qQ
      (CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip q jPos mSlot la
        specialDec) ≤ 72 := by
  let dTy : Ty (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) :=
    .prod (.prod (.base .ad) (.prod .nat (.base .ct))) CryptoGames.FSAEAD.Thm5.Costed.stTy
  have hr := compQCount_receiveBody_le ae G (I₀ := I₀)
    (Γ := CryptoGames.FSAEAD.Thm5.Costed.recTy :: dTy :: Γ) sQ qQ hs0 maxSkip jPos mSlot la
    specialDec hSpec
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.deliverBody,
    CryptoGames.FSAEAD.Thm5.Costed.findInTransitE, CryptoGames.FSAEAD.Thm5.Costed.findInTransitBody,
    CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitE, CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitBody,
    CryptoGames.FSAEAD.Thm5.Costed.challsContainsBody,
    CryptoGames.FSAEAD.Thm5.Costed.isCompromisedE, CryptoGames.FSAEAD.Thm5.Costed.isCompromisedBody,
    CryptoGames.FSAEAD.Thm5.Costed.recMatchesE,
    CryptoGames.FSAEAD.Thm5.Costed.eqAdE, CryptoGames.FSAEAD.Thm5.Costed.eqCE,
    CryptoGames.FSAEAD.Thm5.Costed.eqME, CryptoGames.FSAEAD.Thm5.Costed.maxNatE,
    CryptoGames.FSAEAD.Thm5.Costed.recIdx, CryptoGames.FSAEAD.Thm5.Costed.recMsg,
    CryptoGames.FSAEAD.Thm5.Costed.recAd, CryptoGames.FSAEAD.Thm5.Costed.recCt,
    CryptoGames.FSAEAD.Thm5.Costed.callC, CryptoGames.FSAEAD.Thm5.Costed.callE,
    CryptoGames.FSAEAD.Thm5.Costed.orE,
    CryptoGames.FSAEAD.Thm5.Costed.mkHS, CryptoGames.FSAEAD.Thm5.Costed.hsB,
    CryptoGames.FSAEAD.Thm5.Costed.hsLastSent, CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt,
    CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx, CryptoGames.FSAEAD.Thm5.Costed.hsEnded,
    CryptoGames.FSAEAD.Thm5.Costed.hsWin, CryptoGames.FSAEAD.Thm5.Costed.hsLf,
    CryptoGames.FSAEAD.Thm5.Costed.hsInTransit, CryptoGames.FSAEAD.Thm5.Costed.hsChalls,
    CryptoGames.FSAEAD.Thm5.Costed.hsNKeys, CryptoGames.FSAEAD.Thm5.Costed.hsKeysT,
    CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey, CryptoGames.FSAEAD.Thm5.Costed.hsSkipped,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, compQCount, exprQCount, hybOpQ]
  omega

private theorem compQCount_injectBody_le {CK MK AD M C : Type}
    [SampleableType CK] [SampleableType MK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C) (G : ℕ → _root_.PRGScheme CK (CK × MK))
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface _ T} {Γ : List (Ty _)}
    (sQ : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1))).smp.Samp → ℕ)
    (qQ : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1))).Tag → ℕ)
    (hs0 : ∀ s, sQ (.inr s) = 0) (maxSkip q jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp _) Δ _))
    (hSpec : ∀ sD, specialDec = some sD →
      ∀ {Δ} (e : Expr _ Δ _), compQCount hybOpQ sQ qQ (sD e) ≤ exprQCount hybOpQ e + 25) :
    compQCount hybOpQ sQ qQ
      (CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip q jPos mSlot la
        specialDec) ≤ 72 := by
  let dTy : Ty (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) :=
    .prod (.prod (.base .ad) (.prod .nat (.base .ct))) CryptoGames.FSAEAD.Thm5.Costed.stTy
  have hr := compQCount_receiveBody_le ae G (I₀ := I₀) (Γ := dTy :: Γ) sQ qQ hs0 maxSkip jPos mSlot la
    specialDec hSpec
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.injectBody,
    CryptoGames.FSAEAD.Thm5.Costed.anyInTransitE, CryptoGames.FSAEAD.Thm5.Costed.anyInTransitBody,
    CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitE, CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitBody,
    CryptoGames.FSAEAD.Thm5.Costed.isCompromisedE, CryptoGames.FSAEAD.Thm5.Costed.isCompromisedBody,
    CryptoGames.FSAEAD.Thm5.Costed.recMatchesE,
    CryptoGames.FSAEAD.Thm5.Costed.eqAdE, CryptoGames.FSAEAD.Thm5.Costed.eqCE,
    CryptoGames.FSAEAD.Thm5.Costed.maxNatE,
    CryptoGames.FSAEAD.Thm5.Costed.recIdx, CryptoGames.FSAEAD.Thm5.Costed.recAd,
    CryptoGames.FSAEAD.Thm5.Costed.recCt,
    CryptoGames.FSAEAD.Thm5.Costed.callC, CryptoGames.FSAEAD.Thm5.Costed.callE,
    CryptoGames.FSAEAD.Thm5.Costed.orE,
    CryptoGames.FSAEAD.Thm5.Costed.mkHS, CryptoGames.FSAEAD.Thm5.Costed.hsB,
    CryptoGames.FSAEAD.Thm5.Costed.hsLastSent, CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt,
    CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx, CryptoGames.FSAEAD.Thm5.Costed.hsEnded,
    CryptoGames.FSAEAD.Thm5.Costed.hsWin, CryptoGames.FSAEAD.Thm5.Costed.hsLf,
    CryptoGames.FSAEAD.Thm5.Costed.hsInTransit, CryptoGames.FSAEAD.Thm5.Costed.hsChalls,
    CryptoGames.FSAEAD.Thm5.Costed.hsNKeys, CryptoGames.FSAEAD.Thm5.Costed.hsKeysT,
    CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey, CryptoGames.FSAEAD.Thm5.Costed.hsSkipped,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, compQCount, exprQCount, hybOpQ]
  omega

private theorem compQCount_runLazyPubSessExt_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    {sTy : Ty (atomicSig ℓ Pt)}
    (mkInit : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadHeaderIface ℓ Pt) [] sTy)
    (trS chS csS crS dlS ijS : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (fsaeadHeaderIface ℓ Pt) _ _)
    (hInit : compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1) mkInit = 0) :
    ∀ g : ReductionDsl.FSAEADTag,
      compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
        (runLazyPubSessExt ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g) ≤
        match g with
        | .tr => compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1) trS
        | .ch => compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1) chS
        | .cs => compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1) csS
        | .cr => compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1) crS
        | .dl => compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1) dlS
        | .ij => compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1) ijS := by
  have hEns : compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (Computational.Proofs.WordRAM.Session.DynIdsFsSim.ensureSessInitExt
        ℓ Pt C Dh encPt encT lam mkInit) = 0 := by
    dsimp only [Computational.Proofs.WordRAM.Session.DynIdsFsSim.ensureSessInitExt,
      compQCount, exprQCount]
    rw [compQCount_renameM, hInit]
  have hLiftFs : ∀ {Γ' t'} (e : Expr (atomicFsOps ℓ Pt C encT) Γ' t'),
      exprQCount (fig8OpIsQ (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam))
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftFsExpr
          (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) e) =
      exprQCount fsOpIsQ e := by
    intro Γ' t' e
    induction e with
    | var _ | unit | bool _ | nat _ | none | nil => rfl
    | op o a iha =>
        rcases o with p | o'
        · exact congrArg (0 + ·) iha
        · exact congrArg (1 + ·) iha
    | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
    | inl a iha | inr a iha | some a iha | len a iha | tconst a iha => exact iha
    | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
    | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
    | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb | tget a b iha ihb
    | letE a b iha ihb =>
        dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftFsExpr, exprQCount]
        rw [iha, ihb]
    | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
    | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
        dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftFsExpr, exprQCount]
        rw [iha, ihb, ihc]
  have hPub : ∀ {Γ'} (e : Expr (atomicFsOps ℓ Pt C encT) Γ' _),
      exprQCount (dynFig8OpIsQ (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (liftStaticE
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftFsExpr
            (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
            (Computational.Proofs.ReductionDsl.FsAtomicOps.lPubOfExpr ℓ Pt C encT e))) =
      exprQCount fsOpIsQ e := by
    intro Γ' e
    rw [exprQCount_liftStaticE, dynFig8OpIsQ_inl]
    dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.lPubOfExpr,
      Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
      Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftFsExpr,
      exprQCount, fig8OpIsQ]
    rw [hLiftFs e]; omega
  have hMap : ∀ {Γ'} (a : Expr _ Γ' _) (b : Expr _ Γ' _),
      exprQCount dynFig8OpIsQ (liftStaticE
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.mapRrWithPubExpr
          ℓ Pt C Dh encPt encT lam a b)) =
      exprQCount fig8OpIsQ a + exprQCount fig8OpIsQ b := by
    intro Γ' a b
    rw [exprQCount_liftStaticE, dynFig8OpIsQ_inl]
    dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.mapRrWithPubExpr,
      exprQCount, exprWk1]
    rw [exprQCount_renameM, exprQCount_renameM, exprQCount_renameM]; omega
  intro g
  cases g with
  | tr | ch | cs | cr =>
      dsimp only [runLazyPubSessExt, compQCount, exprQCount]
      rw [compQCount_renameM, compQCount_renameM, hEns]; omega
  | dl | ij =>
      dsimp only [runLazyPubSessExt, compQCount, exprQCount]
      rw [compQCount_renameM, compQCount_renameM, hEns, hPub, hMap]
      dsimp only [exprQCount]; omega

private theorem compQCount_slotEncSpec_le {CK MK AD M C : Type}
    [SampleableType CK] [SampleableType MK]
    {O : Ops (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C)} (opQ : O.Op → ℕ)
    (ideal : ℕ × AD → ProbComp C)
    (sQ : ((CryptoGames.OTCCA.Costed.otccaIface
      (S := CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C)
      (.prod .nat (.base .ad)) (.base .msg) (.base .ct) ideal 1).withSamp
      (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ)
    (qQ : ((CryptoGames.OTCCA.Costed.otccaIface
      (S := CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C)
      (.prod .nat (.base .ad)) (.base .msg) (.base .ct) ideal 1).withSamp
      (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).Tag → ℕ)
    (hq : qQ CryptoGames.OTCCA.Costed.OtccaTag.enc ≤ 25)
    (hs : sQ (Sum.inl ()) ≤ 2)
    {Δ : List (Ty _)} (e : Expr O Δ (.prod (.prod .nat (.base .ad)) (.base .msg))) :
    compQCount opQ sQ qQ
      (.bind (Comp.query (I := (CryptoGames.OTCCA.Costed.otccaIface
          (S := CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C)
          (.prod .nat (.base .ad)) (.base .msg) (.base .ct) ideal 1).withSamp _)
          CryptoGames.OTCCA.Costed.OtccaTag.enc e)
        (.caseOpt (.var .zero)
          (Comp.sample (I := (CryptoGames.OTCCA.Costed.otccaIface
            (S := CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C)
            (.prod .nat (.base .ad)) (.base .msg) (.base .ct) ideal 1).withSamp _)
            (Sum.inl ()) (.fst (exprWk1 e)))
          (.ret (.var .zero)))) ≤
      2 * exprQCount opQ e + 27 := by
  have hrm := exprQCount_renameM opQ (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ)
    (fun _ v => v.succ) e
  change qQ CryptoGames.OTCCA.Costed.OtccaTag.enc + exprQCount opQ e +
    (0 + (sQ (Sum.inl ()) + exprQCount opQ
      (Expr.renameM (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ)
        (fun _ v => v.succ) e)) + 0) ≤
    2 * exprQCount opQ e + 27
  omega

private theorem compQCount_routerQueryMacroExt_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (stage la : Bool) (j qR : ℕ) (g : FSHdrTag) :
    compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) ≤ routerQCap g := by
  have hPrgSmp : ∀ s, compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 0)
      ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤
      (match s with | .inl (.inr ()) => 2 | _ => 0) := by
    intro s; rcases s with (e | ⟨⟩) | (_ | _ | b)
    · exact nomatch e
    · change compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 0)
        (liftStaticC (Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp ℓ Pt C encT
          (I := ReductionDsl.coinOnlyBaseIface ℓ Pt)
          (fun b => Comp.sample (I := ReductionDsl.coinOnlyBaseIface ℓ Pt) (.base b) .unit))) ≤ 2
      rw [compQCount_liftStaticC, dynFsOpIsQ_inl]
      exact compQCount_sampleIdealComp_le
        (I := ReductionDsl.coinOnlyBaseIface ℓ Pt)
        (fun b => Comp.sample (I := ReductionDsl.coinOnlyBaseIface ℓ Pt) (.base b) .unit)
        (fun _ => rfl)
    · change compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 0)
        (liftStaticC (Comp.sample (I := ReductionDsl.coinOnlyBaseIface ℓ Pt) .bool .unit)) ≤ 0
      rw [compQCount_liftStaticC]; exact le_rfl
    · change compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 0)
        (liftStaticC (Comp.sample (I := ReductionDsl.coinOnlyBaseIface ℓ Pt) (.index _) .unit)) ≤ 0
      rw [compQCount_liftStaticC]; exact le_rfl
    · cases b <;>
        (change compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 0)
          (liftStaticC (Comp.sample (I := ReductionDsl.coinOnlyBaseIface ℓ Pt)
            (.base .bv256) .unit)) ≤ 0
         rw [compQCount_liftStaticC]; exact le_rfl)
  have hPrgQ : ∀ g', compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 0)
      ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g') ≤ 0 := fun g' => nomatch g'
  have hMulSmp : ∀ s, compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 25)
      ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤
      (match s with | .inl () => 2 | _ => 0) := by
    intro s; rcases s with ⟨⟩ | (_ | _ | b)
    · change compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 25)
        (liftStaticC (Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp ℓ Pt C encT
          (I := ReductionDsl.slotOtccaTargetIface ℓ Pt)
          (fun b => Comp.sample (I := ReductionDsl.slotOtccaTargetIface ℓ Pt) (.base b) .unit))) ≤ 2
      rw [compQCount_liftStaticC, dynFsOpIsQ_inl]
      have h0 := compQCount_sampleIdealComp_le (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
        (I := ReductionDsl.slotOtccaTargetIface ℓ Pt)
        (fun b => Comp.sample (O := atomicFsOps ℓ Pt C encT)
          (I := ReductionDsl.slotOtccaTargetIface ℓ Pt) (.base b) .unit)
        (fun _ => rfl)
      have h1 : compQCount fsOpIsQ (fun _ => 0) (fun _ => 25)
          (Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp ℓ Pt C encT
            (I := ReductionDsl.slotOtccaTargetIface ℓ Pt)
            (fun b => Comp.sample (I := ReductionDsl.slotOtccaTargetIface ℓ Pt) (.base b) .unit)) =
          compQCount fsOpIsQ (fun _ => 0) (fun _ => 0)
            (Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp ℓ Pt C encT
              (I := ReductionDsl.slotOtccaTargetIface ℓ Pt)
              (fun b => Comp.sample (I := ReductionDsl.slotOtccaTargetIface ℓ Pt) (.base b) .unit)) := by
        dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp,
          Computational.Proofs.ReductionDsl.FsAtomicOps.sampleU64Comp, compQCount]
      omega
    · change compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 25)
        (liftStaticC (Comp.sample (I := ReductionDsl.slotOtccaTargetIface ℓ Pt) .bool .unit)) ≤ 0
      rw [compQCount_liftStaticC]; exact le_rfl
    · change compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 25)
        (liftStaticC (Comp.sample (I := ReductionDsl.slotOtccaTargetIface ℓ Pt) (.index _) .unit)) ≤ 0
      rw [compQCount_liftStaticC]; exact le_rfl
    · cases b <;>
        (change compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 25)
          (liftStaticC (Comp.sample (I := ReductionDsl.slotOtccaTargetIface ℓ Pt)
            (.base .bv256) .unit)) ≤ 0
         rw [compQCount_liftStaticC]; exact le_rfl)
  have hMulQ : ∀ g', compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 25)
      ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g') ≤ 25 := by
    intro g'; cases g' <;> exact le_rfl
  let ae0 := CryptoGames.Ratchet.LibsignalInst.lAeadR C
    Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT
    Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf
  let G0 := CryptoGames.Ratchet.LibsignalInst.lChainPRG C.F
  let Iprg₀ := Iface.withSamp
    (CryptoGames.PRG.Costed.prgIface
      (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
        Unit (CryptoGames.CBC.Plain ℓ) CryptoVerification.LibsignalSession.LCt))
    (CryptoGames.OTCCA.Costed.idealSamplers
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .ct)
      (CryptoGames.Ratchet.LibsignalInst.lIdeal C
        Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT) 1)
  let Iprg := Iface.withSamp Iprg₀
    (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  let Imul₀ := CryptoGames.OTCCA.Costed.otccaIface
    (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
      Unit (CryptoGames.CBC.Plain ℓ) CryptoVerification.LibsignalSession.LCt)
    (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
    (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .ct)
    (CryptoGames.Ratchet.LibsignalInst.lIdeal C
      Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT) 1
  let Imul := Iface.withSamp Imul₀
    (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have hLiftPrg : ∀ {Γ t} (src : Comp _ Iprg Γ t),
      compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
        (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
          (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤
        compQCount hybOpQ (fun (s : Iprg.smp.Samp) => match s with | .inl (.inr ()) => 2 | _ => 0)
          (fun _ => 0) src := by
    intro Γ t src
    rw [compQCount_liftFsCoinCompExt, compQCount_compilePureComp]
    exact compQCount_mono (fun o => (exprQCount_hybOpMacroExt (ℓ := ℓ) (Pt := Pt) (C := C)
      (encT := encT) o).le) hPrgSmp hPrgQ src
  have hLiftSlot : ∀ {qTy rTy} (nf : Bool) (qSim : ℕ)
      (c : Comp _ (ReductionDsl.slotOtccaTargetIface ℓ Pt) [qTy, _] (.prod rTy _)),
      compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
        (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam nf qSim c) ≤
        compQCount dynFsOpIsQ (fun _ => 0) (fun _ => 25) c := by
    intro qTy rTy nf qSim c
    dsimp only [liftSlotHybStepExt, compQCount, exprQCount]
    have hSub := compQCount_substQueryComp_le
      (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
      (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim)
      dynFig8OpIsQ atomicSampIsQ (fun _ => 1) (fun _ => 0)
      (fun s {_} e => by rw [compQCount_liftBaseSampExt]; omega)
      Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envSwapFst2
      (.snd (.var (.succ .zero)))
      (fun _ v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v)
      rfl (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c)
    have hMo := compQCount_mono (op₁ := dynFig8OpIsQ) (op₂ := dynFig8OpIsQ)
      (s₁ := fun _ => 0) (s₂ := fun _ => 0)
      (fun _ => le_rfl) (fun _ => le_rfl)
      (fun g' => compQCount_slotOtccaImplExt_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) nf qSim g')
      (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c)
    have hLift := compQCount_liftFsSlotCompExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) (fun _ => 25) c
    simpa only [Nat.add_zero] using hSub.trans (hMo.trans hLift.le)
  have hLiftSlotSrc : ∀ {qTy rTy} (nf : Bool) (qSim : ℕ)
      (src : Comp _ Imul [qTy, CryptoGames.FSAEAD.Thm5.Costed.stTy]
        (.prod rTy CryptoGames.FSAEAD.Thm5.Costed.stTy)),
      compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
        (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam nf qSim
          (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤
        compQCount hybOpQ (fun (s : Imul.smp.Samp) => match s with | .inl () => 2 | _ => 0)
          (fun _ => 25) src := by
    intro qTy rTy nf qSim src
    refine (hLiftSlot nf qSim _).trans ?_
    exact (compQCount_compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT)
      dynFsOpIsQ (fun _ => 0) (fun _ => 25) src).le.trans
      (compQCount_mono (fun o => (exprQCount_hybOpMacroExt o).le) hMulSmp hMulQ src)
  have hInitE : exprQCount dynFig8OpIsQ
      (Computational.Proofs.WordRAM.Session.DynIdsFsSim.initHybSessStExprExt
        ℓ Pt C Dh encPt encT lam) = 0 :=
    (exprQCount_liftFsExprExt _).trans ((exprQCount_compilePureExpr _ _ _).trans (by
      dsimp only [CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
        exprQCount]))
  have hInitR : compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (initRealSessCompExt ℓ Pt C Dh encPt encT lam) = 0 := by
    dsimp only [initRealSessCompExt, compQCount, exprQCount, atomicSampIsQ]; exact hInitE
  have hInitS : compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (initSlotSessCompExt ℓ Pt C Dh encPt encT lam) = 0 := by
    dsimp only [initSlotSessCompExt, compQCount, exprQCount, atomicSampIsQ]
    rw [hInitE, exprQCount_liftStaticE]
    dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.emptySaltSlotAtomExpr,
      exprQCount]
  let sQPrg : Iprg.smp.Samp → ℕ := fun s => match s with | .inl (.inr ()) => 2 | _ => 0
  let sQMul : Imul.smp.Samp → ℕ := fun s => match s with | .inl () => 2 | _ => 0
  have hRealTr : ∀ jP mS, compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (realTrStepExt ℓ Pt C Dh encPt encT lam jP mS) ≤ 42 := by
    intro jP mS
    dsimp only [realTrStepExt]
    refine (hLiftPrg _).trans ?_
    dsimp only [compQCount, exprQCount, CryptoGames.FSAEAD.Thm5.Costed.callC]
    exact (Nat.add_le_add_left (compQCount_transmitBody_le ae0 G0 (I₀ := Iprg₀) sQPrg (fun _ => 0) (fun _ => rfl)
      CryptoGames.LibsignalSession.maxForwardJumps jP mS
      (fun a => Comp.sample (I := Iprg₀.withSamp _) (Sum.inl (Sum.inr ())) a)
      (fun e => by change 2 + exprQCount hybOpQ e ≤ exprQCount hybOpQ e + 2; omega)
      (some (fun x => Comp.sample (I := Iprg₀.withSamp _) (Sum.inl (Sum.inr ())) (.fst x)))
      (fun _ h _ e => by cases h; change 2 + exprQCount hybOpQ e ≤ 2 * exprQCount hybOpQ e + 27; omega)) _).trans
      (by omega)
  have hRealCh : ∀ jP mS, compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (realChStepExt ℓ Pt C Dh encPt encT lam jP mS) ≤ 42 := by
    intro jP mS
    dsimp only [realChStepExt]
    refine (hLiftPrg _).trans ?_
    dsimp only [compQCount, exprQCount, CryptoGames.FSAEAD.Thm5.Costed.callC]
    exact (Nat.add_le_add_left (compQCount_challengeBody_le ae0 G0 (I₀ := Iprg₀) sQPrg (fun _ => 0) (fun _ => rfl)
      CryptoGames.LibsignalSession.maxForwardJumps jP mS
      (fun a => Comp.sample (I := Iprg₀.withSamp _) (Sum.inl (Sum.inr ())) a)
      (fun e => by change 2 + exprQCount hybOpQ e ≤ exprQCount hybOpQ e + 2; omega)
      (some (fun x => Comp.sample (I := Iprg₀.withSamp _) (Sum.inl (Sum.inr ())) (.fst x)))
      (fun _ h _ e => by cases h; change 2 + exprQCount hybOpQ e ≤ 2 * exprQCount hybOpQ e + 27; omega)) _).trans
      (by omega)
  have hRealCs : ∀ qS la', compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (realCsStepExt ℓ Pt C Dh encPt encT lam qS la') ≤ 8 := by
    intro qS la'
    dsimp only [realCsStepExt]
    refine (hLiftPrg _).trans ?_
    dsimp only [compQCount, exprQCount]
    exact (Nat.add_le_add_left (compQCount_corruptSenderBody_le ae0 G0 (I₀ := Iprg₀)
      sQPrg (fun _ => 0) (fun _ => rfl) qS la') _).trans (by omega)
  have hRealDl : ∀ qS jP mS la', compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (realDlStepExt ℓ Pt C Dh encPt encT lam qS jP mS la') ≤ 72 := by
    intro qS jP mS la'
    dsimp only [realDlStepExt]
    refine (hLiftPrg _).trans ?_
    dsimp only [compQCount, exprQCount, CryptoGames.FSAEAD.Thm5.Costed.callC]
    exact (Nat.add_le_add_left (compQCount_deliverBody_le ae0 G0 (I₀ := Iprg₀) sQPrg (fun _ => 0) (fun _ => rfl)
      CryptoGames.LibsignalSession.maxForwardJumps qS jP mS la' (some (fun _ => .ret .none))
      (fun _ h _ _ => by cases h; dsimp only [compQCount, exprQCount]; omega)) _).trans (by omega)
  have hRealIj : ∀ qS jP mS la', compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (realIjStepExt ℓ Pt C Dh encPt encT lam qS jP mS la') ≤ 72 := by
    intro qS jP mS la'
    dsimp only [realIjStepExt]
    refine (hLiftPrg _).trans ?_
    dsimp only [compQCount, exprQCount, CryptoGames.FSAEAD.Thm5.Costed.callC]
    exact (Nat.add_le_add_left (compQCount_injectBody_le ae0 G0 (I₀ := Iprg₀) sQPrg (fun _ => 0) (fun _ => rfl)
      CryptoGames.LibsignalSession.maxForwardJumps qS jP mS la' (some (fun _ => .ret .none))
      (fun _ h _ _ => by cases h; dsimp only [compQCount, exprQCount]; omega)) _).trans (by omega)
  have hSlotTr : ∀ nf qS N, compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (slotTrStepExt ℓ Pt C Dh encPt encT lam nf qS N) ≤ 42 := by
    intro nf qS N
    dsimp only [slotTrStepExt]
    refine (hLiftSlotSrc nf qS _).trans ?_
    dsimp only [compQCount, exprQCount, CryptoGames.FSAEAD.Thm5.Costed.callC]
    exact (Nat.add_le_add_left (compQCount_transmitBody_le ae0 G0 (I₀ := Imul₀) sQMul (fun _ => 25) (fun _ => rfl)
      CryptoGames.LibsignalSession.maxForwardJumps N N
      (fun a => Comp.sample (I := Imul₀.withSamp _) (Sum.inl ()) a)
      (fun e => by change 2 + exprQCount hybOpQ e ≤ exprQCount hybOpQ e + 2; omega)
      (some (fun iam => .bind (Comp.query (I := Imul₀.withSamp _) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
        (.caseOpt (.var .zero) (Comp.sample (I := Imul₀.withSamp _) (Sum.inl ()) (.fst (exprWk1 iam)))
          (.ret (.var .zero)))))
      (fun _ h _ e => by
        cases h
        exact compQCount_slotEncSpec_le hybOpQ _ sQMul (fun _ => 25) le_rfl (by dsimp only [sQMul]; omega) e)) _).trans
      (by omega)
  have hSlotCh : ∀ nf qS N, compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (slotChStepExt ℓ Pt C Dh encPt encT lam nf qS N) ≤ 42 := by
    intro nf qS N
    dsimp only [slotChStepExt]
    refine (hLiftSlotSrc nf qS _).trans ?_
    dsimp only [compQCount, exprQCount, CryptoGames.FSAEAD.Thm5.Costed.callC]
    exact (Nat.add_le_add_left (compQCount_challengeBody_le ae0 G0 (I₀ := Imul₀) sQMul (fun _ => 25) (fun _ => rfl)
      CryptoGames.LibsignalSession.maxForwardJumps N N
      (fun a => Comp.sample (I := Imul₀.withSamp _) (Sum.inl ()) a)
      (fun e => by change 2 + exprQCount hybOpQ e ≤ exprQCount hybOpQ e + 2; omega)
      (some (fun iam => .bind (Comp.query (I := Imul₀.withSamp _) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
        (.caseOpt (.var .zero) (Comp.sample (I := Imul₀.withSamp _) (Sum.inl ()) (.fst (exprWk1 iam)))
          (.ret (.var .zero)))))
      (fun _ h _ e => by
        cases h
        exact compQCount_slotEncSpec_le hybOpQ _ sQMul (fun _ => 25) le_rfl (by dsimp only [sQMul]; omega) e)) _).trans
      (by omega)
  have hSlotCs : ∀ qS la', compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (slotCsStepExt ℓ Pt C Dh encPt encT lam qS la') ≤ 8 := by
    intro qS la'
    dsimp only [slotCsStepExt, compQCount, exprQCount]
    rw [compQCount_renameM]
    simpa only [Nat.add_zero, Nat.zero_add] using hRealCs qS la'
  have hSlotDl : ∀ nf qS N la', compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (slotDlStepExt ℓ Pt C Dh encPt encT lam nf qS N la') ≤ 72 := by
    intro nf qS N la'
    dsimp only [slotDlStepExt]
    refine (hLiftSlotSrc nf qS _).trans ?_
    dsimp only [compQCount, exprQCount, CryptoGames.FSAEAD.Thm5.Costed.callC]
    exact (Nat.add_le_add_left (compQCount_deliverBody_le ae0 G0 (I₀ := Imul₀) sQMul (fun _ => 25) (fun _ => rfl)
      CryptoGames.LibsignalSession.maxForwardJumps qS N N la'
      (some (fun iae => Comp.query (I := Imul₀.withSamp _) CryptoGames.OTCCA.Costed.OtccaTag.dec iae))
      (fun _ h _ e => by cases h; change 25 + exprQCount hybOpQ e ≤ exprQCount hybOpQ e + 25; omega)) _).trans
      (by omega)
  have hSlotIj : ∀ nf qS N la', compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (slotIjStepExt ℓ Pt C Dh encPt encT lam nf qS N la') ≤ 72 := by
    intro nf qS N la'
    dsimp only [slotIjStepExt]
    refine (hLiftSlotSrc nf qS _).trans ?_
    dsimp only [compQCount, exprQCount, CryptoGames.FSAEAD.Thm5.Costed.callC]
    exact (Nat.add_le_add_left (compQCount_injectBody_le ae0 G0 (I₀ := Imul₀) sQMul (fun _ => 25) (fun _ => rfl)
      CryptoGames.LibsignalSession.maxForwardJumps qS N N la'
      (some (fun iae => Comp.query (I := Imul₀.withSamp _) CryptoGames.OTCCA.Costed.OtccaTag.dec iae))
      (fun _ h _ e => by cases h; change 25 + exprQCount hybOpQ e ≤ exprQCount hybOpQ e + 25; omega)) _).trans
      (by omega)
  have hRealCr : compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (liftStaticC (realCrStep ℓ Pt C Dh encPt encT lam)) = 0 := by
    rw [compQCount_liftStaticC]; rfl
  have hSlotCr : compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (liftStaticC (slotCrStep ℓ Pt C Dh encPt encT lam)) = 0 := by
    rw [compQCount_liftStaticC]; rfl
  let N := Computational.Proofs.E2E.SessionAuthBridge.authHopCutoff
    CryptoGames.LibsignalSession.maxForwardJumps qR la
  let qSim := 2 * qR + 4
  cases stage <;>
    (dsimp only [routerQueryMacroExt]
     simp only [Bool.false_eq_true, ↓reduceIte]
     dsimp only [compQCount, exprQCount]
     rw [compQCount_renameM, compQCount_renameM])
  · have hS := compQCount_runLazyPubSessExt_le
      (initSlotSessCompExt ℓ Pt C Dh encPt encT lam)
      (slotTrStepExt ℓ Pt C Dh encPt encT lam false qSim N)
      (slotChStepExt ℓ Pt C Dh encPt encT lam false qSim N)
      (slotCsStepExt ℓ Pt C Dh encPt encT lam qSim la)
      (liftStaticC (slotCrStep ℓ Pt C Dh encPt encT lam))
      (slotDlStepExt ℓ Pt C Dh encPt encT lam false qSim N la)
      (slotIjStepExt ℓ Pt C Dh encPt encT lam false qSim N la)
      hInitS (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag g)
    have hR0 := compQCount_runLazyPubSessExt_le
      (initRealSessCompExt ℓ Pt C Dh encPt encT lam)
      (realTrStepExt ℓ Pt C Dh encPt encT lam 0 0)
      (realChStepExt ℓ Pt C Dh encPt encT lam 0 0)
      (realCsStepExt ℓ Pt C Dh encPt encT lam qSim la)
      (liftStaticC (realCrStep ℓ Pt C Dh encPt encT lam))
      (realDlStepExt ℓ Pt C Dh encPt encT lam qSim 0 0 la)
      (realIjStepExt ℓ Pt C Dh encPt encT lam qSim 0 0 la)
      hInitR (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag g)
    dsimp only [N, qSim] at hR0 hS
    cases g with
    | tr =>
        dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag, routerQCap] at hR0 hS ⊢
        have h1 := hR0.trans (hRealTr 0 0)
        have h2 := hS.trans (hSlotTr false _ _); omega
    | ch =>
        dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag, routerQCap] at hR0 hS ⊢
        have h1 := hR0.trans (hRealCh 0 0)
        have h2 := hS.trans (hSlotCh false _ _); omega
    | cs =>
        dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag, routerQCap] at hR0 hS ⊢
        have h1 := hR0.trans (hRealCs _ la)
        have h2 := hS.trans (hSlotCs _ la); omega
    | cr =>
        dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag, routerQCap] at hR0 hS ⊢
        have h1 := hR0.trans hRealCr.le
        have h2 := hS.trans hSlotCr.le; omega
    | dl =>
        dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag, routerQCap] at hR0 hS ⊢
        have h1 := hR0.trans (hRealDl _ 0 0 la)
        have h2 := hS.trans (hSlotDl false _ _ la); omega
    | ij =>
        dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag, routerQCap] at hR0 hS ⊢
        have h1 := hR0.trans (hRealIj _ 0 0 la)
        have h2 := hS.trans (hSlotIj false _ _ la); omega
  · have hS := compQCount_runLazyPubSessExt_le
      (initSlotSessCompExt ℓ Pt C Dh encPt encT lam)
      (slotTrStepExt ℓ Pt C Dh encPt encT lam true qSim N)
      (slotChStepExt ℓ Pt C Dh encPt encT lam true qSim N)
      (slotCsStepExt ℓ Pt C Dh encPt encT lam qSim la)
      (liftStaticC (slotCrStep ℓ Pt C Dh encPt encT lam))
      (slotDlStepExt ℓ Pt C Dh encPt encT lam true qSim N la)
      (slotIjStepExt ℓ Pt C Dh encPt encT lam true qSim N la)
      hInitS (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag g)
    have hR1 := compQCount_runLazyPubSessExt_le
      (initRealSessCompExt ℓ Pt C Dh encPt encT lam)
      (realTrStepExt ℓ Pt C Dh encPt encT lam N N)
      (realChStepExt ℓ Pt C Dh encPt encT lam N N)
      (realCsStepExt ℓ Pt C Dh encPt encT lam qSim la)
      (liftStaticC (realCrStep ℓ Pt C Dh encPt encT lam))
      (realDlStepExt ℓ Pt C Dh encPt encT lam qSim N N la)
      (realIjStepExt ℓ Pt C Dh encPt encT lam qSim N N la)
      hInitR (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag g)
    dsimp only [N, qSim] at hR1 hS
    cases g with
    | tr =>
        dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag, routerQCap] at hR1 hS ⊢
        have h1 := hR1.trans (hRealTr _ _)
        have h2 := hS.trans (hSlotTr true _ _); omega
    | ch =>
        dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag, routerQCap] at hR1 hS ⊢
        have h1 := hR1.trans (hRealCh _ _)
        have h2 := hS.trans (hSlotCh true _ _); omega
    | cs =>
        dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag, routerQCap] at hR1 hS ⊢
        have h1 := hR1.trans (hRealCs _ la)
        have h2 := hS.trans (hSlotCs _ la); omega
    | cr =>
        dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag, routerQCap] at hR1 hS ⊢
        have h1 := hR1.trans hRealCr.le
        have h2 := hS.trans hSlotCr.le; omega
    | dl =>
        dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag, routerQCap] at hR1 hS ⊢
        have h1 := hR1.trans (hRealDl _ _ _ la)
        have h2 := hS.trans (hSlotDl true _ _ la); omega
    | ij =>
        dsimp only [Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.toFsTag, routerQCap] at hR1 hS ⊢
        have h1 := hR1.trans (hRealIj _ _ _ la)
        have h2 := hS.trans (hSlotIj true _ _ la); omega

theorem fig8RedQCount_elimDynRed_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I)
      G Cd rIn aIn aOut out) :
    fig8RedQCount (I := I) (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R) ≤
      compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1) R.init +
        compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1) R.handle +
        compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1) R.finish := by
  dsimp only [fig8RedQCount, elimDynRed, compQCount, exprQCount, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  simp only [compQCount_renameM, Nat.add_zero, Nat.zero_add]
  exact Nat.add_le_add
    (Nat.add_le_add
      (compQCount_elimDynComp_fig8_le (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        atomicSampIsQ (fun _ => 1) R.init)
      (compQCount_elimDynComp_fig8_le (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        atomicSampIsQ (fun _ => 1) R.handle))
    (compQCount_elimDynComp_fig8_le (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      atomicSampIsQ (fun _ => 1) R.finish)

theorem fig8RedQCount_elimDynRed_liftStaticRed_dummyFig8SmRed_eq {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    fig8RedQCount (I := fsaeadHeaderIface ℓ Pt) (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (liftStaticRed (dummyFig8SmRed (Pt := Pt) ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)))) = 0 := by
  have h := fig8RedQCount_elimDynRed_le (I := fsaeadHeaderIface ℓ Pt)
    (liftStaticRed (dummyFig8SmRed (Pt := Pt) ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)))
  have hz1 : compQCount (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (liftStaticRed (dummyFig8SmRed (Pt := Pt) ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))).init = 0 := by
    dsimp only [liftStaticRed]; rw [compQCount_liftStaticC]; rfl
  have hz2 : compQCount (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (liftStaticRed (dummyFig8SmRed (Pt := Pt) ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))).handle = 0 := by
    dsimp only [liftStaticRed]; rw [compQCount_liftStaticC]; rfl
  have hz3 : compQCount (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (liftStaticRed (dummyFig8SmRed (Pt := Pt) ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))).finish = 0 := by
    dsimp only [liftStaticRed]; rw [compQCount_liftStaticC]; rfl
  omega

theorem fig8RedQCount_elimDynRed_liftStaticRed_dummyFig8SmDFRed_eq {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    fig8RedQCount (I := fsaeadHeaderIface ℓ Pt) (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (liftStaticRed (dummyFig8SmDFRed (Pt := Pt) ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)))) = 0 := by
  have h := fig8RedQCount_elimDynRed_le (I := fsaeadHeaderIface ℓ Pt)
    (liftStaticRed (dummyFig8SmDFRed (Pt := Pt) ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)))
  have hz1 : compQCount (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (liftStaticRed (dummyFig8SmDFRed (Pt := Pt) ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))).init = 0 := by
    dsimp only [liftStaticRed]; rw [compQCount_liftStaticC]; rfl
  have hz2 : compQCount (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (liftStaticRed (dummyFig8SmDFRed (Pt := Pt) ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))).handle = 0 := by
    dsimp only [liftStaticRed]; rw [compQCount_liftStaticC]; rfl
  have hz3 : compQCount (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (liftStaticRed (dummyFig8SmDFRed (Pt := Pt) ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))).finish = 0 := by
    dsimp only [liftStaticRed]; rw [compQCount_liftStaticC]; rfl
  omega

private theorem compQCount_compilePureAuxRedLift_eq {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {ι₂ κ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface (atomicSig ℓ Pt) T₂}
    {G : OracleSpec κ}
    {C₁ : GameCodec
      (CryptoGames.CKA.ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)) G}
    {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (fSort : _ → Ty (atomicSig ℓ Pt))
    (A : PureAuxAdapters fSort
      (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) C₁ C₂
      (.prod ReductionDsl.IdKey ReductionDsl.IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
    (hSplit : exprQCount dynFig8OpIsQ A.splitIn = 0)
    (hAIn : exprQCount dynFig8OpIsQ A.adaptAIn = 0)
    (hQ : exprQCount dynFig8OpIsQ A.adaptQ = 0)
    (hR : exprQCount dynFig8OpIsQ A.adaptR = 0)
    (hAOut : exprQCount dynFig8OpIsQ A.adaptAOut = 0)
    (hOut : exprQCount dynFig8OpIsQ A.adaptOut = 0)
    (sQ : I₂.smp.Samp → ℕ) (qQ : I₂.Tag → ℕ)
    (σ₀ : Ty _) (cI cH cF) :
    let R := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam fSort A σ₀ cI cH cF
    compQCount (I := I₂) dynFig8OpIsQ sQ qQ R.init = compQCount (I := I₂) fig8OpIsQ sQ qQ cI ∧
    compQCount (I := I₂) dynFig8OpIsQ sQ qQ R.handle = compQCount (I := I₂) fig8OpIsQ sQ qQ cH ∧
    compQCount (I := I₂) dynFig8OpIsQ sQ qQ R.finish = compQCount (I := I₂) fig8OpIsQ sQ qQ cF := by
  dsimp only [compilePureAuxRedLift, callAdaptR, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1,
    compQCount, exprQCount]
  rw [compQCount_renameM, compQCount_renameM, compQCount_renameM,
    compQCount_liftStaticC, compQCount_liftStaticC, compQCount_liftStaticC,
    dynFig8OpIsQ_inl, exprQCount_renameM, exprQCount_renameM, exprQCount_renameM,
    exprQCount_renameM, exprQCount_renameM, hSplit, hAIn, hQ, hR, hAOut, hOut]
  exact ⟨by omega, by omega, by omega⟩

theorem fig8RedQCount_elimDynRed_dummyFsStage2AtomicProgExt_eq {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    fig8RedQCount (I := fsaeadHeaderIface ℓ Pt) (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (dummyFsStage2AtomicProgExt (Pt := Pt) ℓ C Dh encPt encT lam)) = 0 := by
  dsimp only [dummyFsStage2AtomicProgExt, guardRed]
  split_ifs
  · refine Nat.eq_zero_of_le_zero ((fig8RedQCount_elimDynRed_le (I := fsaeadHeaderIface ℓ Pt) _).trans ?_)
    have ⟨hI, hH, hF⟩ := compQCount_compilePureAuxRedLift_eq
      (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (C₁ := CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
        (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))
      (C₂ := fig8SmCodecDF ℓ Pt)
      (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt)
      { splitIn := Computational.Proofs.WordRAM.Session.DynIdsFsSim.fig8SplitInExt ℓ Pt C Dh encPt encT lam
        adaptAIn := .unit
        adaptQ := liftStaticE (Computational.Proofs.SessionCostedFig8.Bundles.fig8AdaptQDF ℓ Pt C Dh encPt encT lam)
        adaptR := liftStaticE (Computational.Proofs.SessionCostedFig8.Bundles.fig8AdaptRDF ℓ Pt C Dh encPt encT lam)
        adaptAOut := .var .zero
        adaptOut := .var .zero }
      exprQCount_fig8SplitInExt rfl
      (by rw [exprQCount_liftStaticE, dynFig8OpIsQ_inl]; exact exprQCount_fig8AdaptQDF)
      (by rw [exprQCount_liftStaticE, dynFig8OpIsQ_inl]; exact exprQCount_fig8AdaptRDF)
      rfl rfl atomicSampIsQ (fun _ => 1) .unit
      (.ret (.pair .unit .unit))
      (.caseSum (.var (.succ .zero))
        (.caseSum (.var .zero)
          (.caseSum (.var .zero)
            (.caseSum (.var .zero)
              (.caseSum (.var .zero)
                (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) .unit))
                (.ret (.pair (.inl (.inl (.inl (.inl (.inr .none))))) .unit)))
              (.ret (.pair (.inl (.inl (.inl (.inr .none)))) .unit)))
            (.ret (.pair (.inl (.inl (.inr .none))) .unit)))
          (.ret (.pair (.inl (.inr .none)) .unit)))
        (.ret (.pair (.inr .none) .unit)))
      (.ret (.bool false))
    rw [hI, hH, hF]
    exact le_rfl
  · refine Nat.eq_zero_of_le_zero ((fig8RedQCount_elimDynRed_le (I := fsaeadHeaderIface ℓ Pt) _).trans ?_)
    dsimp only [Computational.Proofs.ReductionDsl.MacroLift.dummyRed, compQCount, exprQCount]
    rw [exprQCount_wkClosed, exprQCount_wkClosed, exprQCount_wkClosed]
    exact le_rfl

private theorem compQCount_substQueryRed_compilePureAuxRedLift_le {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {κ : Type} {G : OracleSpec κ}
    {C₁ : GameCodec
      (CryptoGames.CKA.ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)) G}
    {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (stage la : Bool) (j qep qR B0 : ℕ)
    (A : PureAuxAdapters (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt)
      (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) C₁ C₂
      (.prod ReductionDsl.IdKey ReductionDsl.IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
    (hSplit : exprQCount dynFig8OpIsQ A.splitIn = 0)
    (hAIn : exprQCount dynFig8OpIsQ A.adaptAIn = 0)
    (hQ : exprQCount dynFig8OpIsQ A.adaptQ = 0)
    (hR : exprQCount dynFig8OpIsQ A.adaptR = 0)
    (hAOut : exprQCount dynFig8OpIsQ A.adaptAOut = 0)
    (hOut : exprQCount dynFig8OpIsQ A.adaptOut = 0)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT
        Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf lam B0) _ G C₁
      .unit .unit .bool .bool) :
    let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT
      Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
    let R_ext := substQueryRed
      (I₁ := Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsaeadMultiAtomicIface ℓ Pt qep qR B0)
      (I₂ := fsaeadHeaderIface ℓ Pt)
      (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
      (fun s {_} e => Comp.sample (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
        (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
      (compilePureAuxRedLift ℓ Pt C Dh encPt encT lam M₀.fSort A R₀.σ
        (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle)
        (compilePureAuxComp M₀ R₀.finish))
    fig8RedQCount (I := fsaeadHeaderIface ℓ Pt)
      (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext) ≤
      compQCount ckaOpQ ckaSampQ routerQCap R₀.init +
        compQCount ckaOpQ ckaSampQ routerQCap R₀.handle +
        compQCount ckaOpQ ckaSampQ routerQCap R₀.finish := by
  intro M₀ R_ext
  let R_mid := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam M₀.fSort A R₀.σ
    (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle)
    (compilePureAuxComp M₀ R₀.finish)
  let qQ_mid : (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsaeadMultiAtomicIface ℓ Pt qep qR B0).Tag → ℕ :=
    fun g => compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g)
  have hElim := fig8RedQCount_elimDynRed_le (I := fsaeadHeaderIface ℓ Pt) R_ext
  have hSmp : ∀ s {Δ} (e : Expr _ Δ _),
      compQCount dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
        (Comp.sample (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
          (I := fsaeadHeaderIface ℓ Pt) s e) ≤
      atomicSampIsQ s + exprQCount dynFig8OpIsQ e :=
    fun _ _ _ => le_rfl
  have hRInit : exprQCount dynFig8OpIsQ
      (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]))) = 0 := by
    rw [exprQCount_liftStaticE]
    dsimp only [initRouterStExpr, exprQCount]
  have hSubI := compQCount_substQueryComp_le
    (I₁ := Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsaeadMultiAtomicIface ℓ Pt qep qR B0)
    (I₂ := fsaeadHeaderIface ℓ Pt)
    (fun s {_} e => Comp.sample (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
    dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
    atomicSampIsQ hSmp
    Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envId1
    (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])))
    (fun _ v => by cases v with | zero => rfl | succ v => nomatch v) hRInit R_mid.init
  have hSubH := compQCount_substQueryComp_le
    (I₁ := Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsaeadMultiAtomicIface ℓ Pt qep qR B0)
    (I₂ := fsaeadHeaderIface ℓ Pt)
    (fun s {_} e => Comp.sample (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
    dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
    atomicSampIsQ hSmp
    Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envFst2
    (.snd (.var .zero))
    (fun _ v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v) rfl R_mid.handle
  have hSubF := compQCount_substQueryComp_le
    (I₁ := Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsaeadMultiAtomicIface ℓ Pt qep qR B0)
    (I₂ := fsaeadHeaderIface ℓ Pt)
    (fun s {_} e => Comp.sample (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
    dynFig8OpIsQ atomicSampIsQ (fun _ => 1)
    atomicSampIsQ hSmp
    Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envFst2
    (.snd (.var .zero))
    (fun _ v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v) rfl R_mid.finish
  have ⟨hMidI, hMidH, hMidF⟩ := compQCount_compilePureAuxRedLift_eq
    (I₂ := Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsaeadMultiAtomicIface ℓ Pt qep qR B0)
    M₀.fSort A hSplit hAIn hQ hR hAOut hOut atomicSampIsQ qQ_mid R₀.σ
    (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle)
    (compilePureAuxComp M₀ R₀.finish)
  have hL : ∀ {Γ' t'} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT
        Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf lam B0) _ Γ' t'),
      compQCount (I := Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        fig8OpIsQ atomicSampIsQ qQ_mid (compilePureAuxComp M₀ c) ≤
      compQCount ckaOpQ ckaSampQ routerQCap c := by
    intro Γ' t' c
    refine (compQCount_compilePureAuxComp M₀ fig8OpIsQ atomicSampIsQ qQ_mid c).le.trans ?_
    refine compQCount_mono ?_ ?_ ?_ c
    · intro o; exact (ckaOpMacro_qCount _ B0 o).le
    · intro s; cases s <;> rfl
    · intro g
      cases g <;>
        (dsimp only [M₀, fsMultiPureAuxBundle, compQCount, exprQCount, qQ_mid]
         exact (compQCount_routerQueryMacroExt_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
           (encPt := encPt) (encT := encT) (lam := lam) stage la j qR _))
  have hI : compQCount (I := fsaeadHeaderIface ℓ Pt) dynFig8OpIsQ atomicSampIsQ (fun _ => 1) R_ext.init ≤
      compQCount ckaOpQ ckaSampQ routerQCap R₀.init := by
    dsimp only [R_ext, substQueryRed, compQCount, exprQCount]
    simpa only [Nat.add_zero] using hSubI.trans (hMidI.le.trans (hL R₀.init))
  have hH : compQCount (I := fsaeadHeaderIface ℓ Pt) dynFig8OpIsQ atomicSampIsQ (fun _ => 1) R_ext.handle ≤
      compQCount ckaOpQ ckaSampQ routerQCap R₀.handle := by
    dsimp only [R_ext, substQueryRed, compQCount, exprQCount]
    simpa only [Nat.add_zero] using hSubH.trans (hMidH.le.trans (hL R₀.handle))
  have hF : compQCount (I := fsaeadHeaderIface ℓ Pt) dynFig8OpIsQ atomicSampIsQ (fun _ => 1) R_ext.finish ≤
      compQCount ckaOpQ ckaSampQ routerQCap R₀.finish := by
    dsimp only [R_ext, substQueryRed, compQCount, exprQCount]
    simpa only [Nat.add_zero] using hSubF.trans (hMidF.le.trans (hL R₀.finish))
  exact hElim.trans (Nat.add_le_add (Nat.add_le_add hI hH) hF)

theorem fig8RedQCount_elimDynRed_compileFsMultiAtomicExt_le {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (stage la : Bool) (j qep qR B0 : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT
        Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf lam B0) _ _ _
      .unit .unit .bool .bool) :
    fig8RedQCount (I := fsaeadHeaderIface ℓ Pt)
      (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
        (compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)) ≤
      compQCount ckaOpQ ckaSampQ routerQCap R₀.init +
        compQCount ckaOpQ ckaSampQ routerQCap R₀.handle +
        compQCount ckaOpQ ckaSampQ routerQCap R₀.finish := by
  dsimp only [compileFsMultiAtomicExt]
  split_ifs
  · exact compQCount_substQueryRed_compilePureAuxRedLift_le stage la j qep qR B0
      (ckaToFig8AdaptersExt ℓ Pt C Dh encPt encT lam)
      exprQCount_fig8SplitInExt rfl
      (by rw [exprQCount_liftStaticE, dynFig8OpIsQ_inl]; exact exprQCount_fig8AdaptQ)
      (by rw [exprQCount_liftStaticE, dynFig8OpIsQ_inl]; exact exprQCount_fig8AdaptR)
      rfl rfl R₀
  · exact (fig8RedQCount_elimDynRed_le (I := fsaeadHeaderIface ℓ Pt) _).trans
      (by dsimp only [compQCount, exprQCount]; exact Nat.zero_le _)

theorem fig8RedQCount_elimDynRed_compileFsMultiDFAtomicExt_le {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (stage la : Bool) (j qep qR B0 : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT
        Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf lam B0) _ _ _
      .unit .unit .bool .bool) :
    fig8RedQCount (I := fsaeadHeaderIface ℓ Pt)
      (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
        (compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)) ≤
      compQCount ckaOpQ ckaSampQ routerQCap R₀.init +
        compQCount ckaOpQ ckaSampQ routerQCap R₀.handle +
        compQCount ckaOpQ ckaSampQ routerQCap R₀.finish := by
  dsimp only [compileFsMultiDFAtomicExt]
  split_ifs
  · exact compQCount_substQueryRed_compilePureAuxRedLift_le stage la j qep qR B0
      (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam)
      exprQCount_fig8SplitInExt rfl
      (by rw [exprQCount_liftStaticE, dynFig8OpIsQ_inl]; exact exprQCount_fig8AdaptQDF)
      (by rw [exprQCount_liftStaticE, dynFig8OpIsQ_inl]; exact exprQCount_fig8AdaptRDF)
      rfl rfl R₀
  · exact (fig8RedQCount_elimDynRed_le (I := fsaeadHeaderIface ℓ Pt) _).trans
      (by dsimp only [compQCount, exprQCount]; exact Nat.zero_le _)

/-! ### §6.4 Universal Dominance Lemmas (`qfCompLen`, `cWeight`, `MultiFsSrcBounds`) -/

private theorem exprQCount_eq_zero_of_exprQFree {S : Sig} {O : Ops S}
    (qOp : O.Op → Bool) (opQ : O.Op → ℕ) (hFree : ∀ o, qOp o = true → opQ o = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprQFree qOp e = true → exprQCount opQ e = 0
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op o a, h => by
      simp only [exprQFree, Bool.and_eq_true] at h
      dsimp only [exprQCount]
      rw [hFree o h.1, exprQCount_eq_zero_of_exprQFree qOp opQ hFree a h.2]
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      exprQCount_eq_zero_of_exprQFree qOp opQ hFree a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [exprQFree, Bool.and_eq_true] at h
      dsimp only [exprQCount]
      rw [exprQCount_eq_zero_of_exprQFree qOp opQ hFree a h.1,
        exprQCount_eq_zero_of_exprQFree qOp opQ hFree b h.2]
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      simp only [exprQFree, Bool.and_eq_true] at h
      dsimp only [exprQCount]
      rw [exprQCount_eq_zero_of_exprQFree qOp opQ hFree a h.1.1,
        exprQCount_eq_zero_of_exprQFree qOp opQ hFree b h.1.2,
        exprQCount_eq_zero_of_exprQFree qOp opQ hFree c h.2]

theorem exprQCount_le_qfExprLen {S : Sig} {O : Ops S}
    (qOp : O.Op → Bool) (tOpL mOpL opQ : O.Op → ℕ) (k : ℕ)
    (hFree : ∀ o, qOp o = true → opQ o = 0)
    (hOp : ∀ o, k * opQ o ≤ mOpL o + 6) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      k * exprQCount opQ e ≤ qfExprLen qOp tOpL mOpL e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      dsimp only [exprQCount]; simp
  | op o a iha =>
      unfold qfExprLen; split_ifs with hf
      · rw [exprQCount_eq_zero_of_exprQFree qOp opQ hFree (.op o a) hf]; simp
      · dsimp only [exprQCount]; rw [Nat.mul_add]; have := hOp o; omega
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
      unfold qfExprLen; split_ifs with hf
      · rw [exprQCount_eq_zero_of_exprQFree qOp opQ hFree _ hf]; simp
      · dsimp only [exprQCount]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb | tget a b iha ihb
  | letE a b iha ihb =>
      unfold qfExprLen; split_ifs with hf
      · rw [exprQCount_eq_zero_of_exprQFree qOp opQ hFree _ hf]; simp
      · dsimp only [exprQCount]; rw [Nat.mul_add]; omega
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
      unfold qfExprLen; split_ifs with hf
      · rw [exprQCount_eq_zero_of_exprQFree qOp opQ hFree _ hf]; simp
      · dsimp only [exprQCount]; rw [Nat.mul_add, Nat.mul_add]; omega

theorem compQCount_le_qfCompLen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qOp : O.Op → Bool) (tOpL mOpL opQ : O.Op → ℕ)
    (sW sQ : I.smp.Samp → ℕ) (qW qQ : I.Tag → ℕ) (k : ℕ)
    (hFree : ∀ o, qOp o = true → opQ o = 0)
    (hOp : ∀ o, k * opQ o ≤ mOpL o + 6)
    (hS : ∀ s, k * sQ s ≤ sW s + 6)
    (hQ : ∀ g, k * qQ g ≤ qW g + 6) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      k * compQCount opQ sQ qQ c ≤ qfCompLen qOp tOpL mOpL sW qW c
  | _, _, .ret e => exprQCount_le_qfExprLen qOp tOpL mOpL opQ k hFree hOp e
  | _, _, .bind c d => by
      have hc := compQCount_le_qfCompLen qOp tOpL mOpL opQ sW sQ qW qQ k hFree hOp hS hQ c
      have hd := compQCount_le_qfCompLen qOp tOpL mOpL opQ sW sQ qW qQ k hFree hOp hS hQ d
      dsimp only [compQCount, qfCompLen]; rw [Nat.mul_add]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hb := exprQCount_le_qfExprLen qOp tOpL mOpL opQ k hFree hOp b
      have hc := compQCount_le_qfCompLen qOp tOpL mOpL opQ sW sQ qW qQ k hFree hOp hS hQ c
      have hd := compQCount_le_qfCompLen qOp tOpL mOpL opQ sW sQ qW qQ k hFree hOp hS hQ d
      dsimp only [compQCount, qfCompLen]; rw [Nat.mul_add, Nat.mul_add]; omega
  | _, _, .sample s e => by
      have he := exprQCount_le_qfExprLen qOp tOpL mOpL opQ k hFree hOp e
      have hs := hS s
      dsimp only [compQCount, qfCompLen]; rw [Nat.mul_add]; omega
  | _, _, .query g e => by
      have he := exprQCount_le_qfExprLen qOp tOpL mOpL opQ k hFree hOp e
      have hq := hQ g
      dsimp only [compQCount, qfCompLen]; rw [Nat.mul_add]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have he := exprQCount_le_qfExprLen qOp tOpL mOpL opQ k hFree hOp e
      have hb := compQCount_le_qfCompLen qOp tOpL mOpL opQ sW sQ qW qQ k hFree hOp hS hQ b
      dsimp only [compQCount, qfCompLen]; rw [Nat.mul_add]; omega
  | _, _, .consumeFirstM _ l p mk => by
      have hl := exprQCount_le_qfExprLen qOp tOpL mOpL opQ k hFree hOp l
      have hp := compQCount_le_qfCompLen qOp tOpL mOpL opQ sW sQ qW qQ k hFree hOp hS hQ p
      have hmk := exprQCount_le_qfExprLen qOp tOpL mOpL opQ k hFree hOp mk
      dsimp only [compQCount, qfCompLen]; rw [Nat.mul_add, Nat.mul_add]; omega
  | _, _, .foldM _ l z f => by
      have hl := exprQCount_le_qfExprLen qOp tOpL mOpL opQ k hFree hOp l
      have hz := exprQCount_le_qfExprLen qOp tOpL mOpL opQ k hFree hOp z
      have hf := compQCount_le_qfCompLen qOp tOpL mOpL opQ sW sQ qW qQ k hFree hOp hS hQ f
      dsimp only [compQCount, qfCompLen]; rw [Nat.mul_add, Nat.mul_add]; omega

/-- Universal `SMOp` query-count dominance by `qfCompLen`: `1115 * Q ≤ qfCompLen`. -/
theorem smQCount_le_qfCompLen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (hOpEq : O.Op = SMOp) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    (hqW : ∀ g, 1115 ≤ qW g) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    1115 * compQCount (fun o => smOpQ (hOpEq ▸ o)) (fun _ => 0) (fun _ => 1) c ≤
      qfCompLen (fun o => smQOp (hOpEq ▸ o)) (fun o => smTOpL (hOpEq ▸ o))
        (fun o => smMOpL (hOpEq ▸ o)) sW qW c :=
  compQCount_le_qfCompLen _ _ _ _ sW (fun _ => 0) qW (fun _ => 1) 1115
    (fun o h => by generalize hOpEq ▸ o = o' at h ⊢; cases o' <;> simp_all [smQOp, smOpQ])
    (fun o => by generalize hOpEq ▸ o = o'; cases o' <;> (dsimp only [smOpQ, smMOpL]; omega))
    (fun _ => by omega)
    (fun g => by have := hqW g; omega) c

/-- Universal multi-FS `CKAOp`+`CKASamp` query-count dominance by `qfCompLen`: `216 * Q ≤ qfCompLen`. -/
theorem ckaMultiQCount_le_qfCompLen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (hOpEq : O.Op = CKAOp) (hSmp : I.smp.Samp = CKASamp)
    (sW : I.smp.Samp → ℕ) (hsW : ∀ s, 210 ≤ sW s) (qW : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    216 * compQCount (fun o => ckaOpQ (hOpEq ▸ o)) (fun s => ckaSampQ (hSmp ▸ s)) (fun _ => 0) c ≤
      qfCompLen (fun o => ckaQOp (hOpEq ▸ o)) (fun o => ckaTOpL (hOpEq ▸ o))
        (fun o => ckaOpL (hOpEq ▸ o)) sW qW c :=
  compQCount_le_qfCompLen _ _ _ _ sW (fun s => ckaSampQ (hSmp ▸ s))
    qW (fun _ => 0) 216
    (fun o h => by generalize hOpEq ▸ o = o' at h ⊢; cases o' <;> simp_all [ckaQOp, ckaOpQ])
    (fun o => by generalize hOpEq ▸ o = o'; cases o' <;> (dsimp only [ckaOpQ, ckaOpL]; omega))
    (fun s => by
      have h1 := hsW s
      have h2 : ckaSampQ (hSmp ▸ s) ≤ 1 := by generalize hSmp ▸ s = s'; cases s' <;> decide
      omega)
    (fun _ => by omega) c

theorem exprQCount_le_eWeight {S : Sig} {O : Ops S}
    (opM opW opQ : O.Op → ℕ) (k : ℕ)
    (hOp : ∀ o, k * opQ o ≤ 434 * opM o + opW o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      k * exprQCount opQ e ≤ eWeight opM opW e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => by
      dsimp only [exprQCount]; simp
  | _, _, .op o a => by
      have iha := exprQCount_le_eWeight opM opW opQ k hOp a
      have ho := hOp o
      dsimp only [eWeight, macroExprLen, exprOpW, exprQCount] at iha ⊢
      rw [Nat.mul_add]; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      have iha := exprQCount_le_eWeight opM opW opQ k hOp a
      dsimp only [eWeight, macroExprLen, exprOpW, exprQCount] at iha ⊢; omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      have iha := exprQCount_le_eWeight opM opW opQ k hOp a
      have ihb := exprQCount_le_eWeight opM opW opQ k hOp b
      dsimp only [eWeight, macroExprLen, exprOpW, exprQCount] at iha ihb ⊢
      rw [Nat.mul_add]; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      have iha := exprQCount_le_eWeight opM opW opQ k hOp a
      have ihb := exprQCount_le_eWeight opM opW opQ k hOp b
      have ihc := exprQCount_le_eWeight opM opW opQ k hOp c
      dsimp only [eWeight, macroExprLen, exprOpW, exprQCount] at iha ihb ihc ⊢
      rw [Nat.mul_add, Nat.mul_add]; omega

theorem compQCount_le_cWeight {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opM opW opQ : O.Op → ℕ) (sW sQ : I.smp.Samp → ℕ) (qW qQ : I.Tag → ℕ) (k : ℕ)
    (hOp : ∀ o, k * opQ o ≤ 434 * opM o + opW o)
    (hS : ∀ s, k * sQ s ≤ 434 * sW s)
    (hQ : ∀ g, k * qQ g ≤ 434 * qW g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      k * compQCount opQ sQ qQ c ≤ cWeight opM opW sW qW c
  | _, _, .ret e => exprQCount_le_eWeight opM opW opQ k hOp e
  | _, _, .bind c d => by
      have hc := compQCount_le_cWeight opM opW opQ sW sQ qW qQ k hOp hS hQ c
      have hd := compQCount_le_cWeight opM opW opQ sW sQ qW qQ k hOp hS hQ d
      dsimp only [cWeight, macroCompLen, compOpW, compQCount] at hc hd ⊢
      rw [Nat.mul_add]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hb := exprQCount_le_eWeight opM opW opQ k hOp b
      have hc := compQCount_le_cWeight opM opW opQ sW sQ qW qQ k hOp hS hQ c
      have hd := compQCount_le_cWeight opM opW opQ sW sQ qW qQ k hOp hS hQ d
      dsimp only [cWeight, eWeight, macroCompLen, compOpW, compQCount] at hb hc hd ⊢
      rw [Nat.mul_add, Nat.mul_add]; omega
  | _, _, .sample s e => by
      have he := exprQCount_le_eWeight opM opW opQ k hOp e
      have hs := hS s
      dsimp only [cWeight, eWeight, macroCompLen, compOpW, compQCount] at he ⊢
      rw [Nat.mul_add]; omega
  | _, _, .query g e => by
      have he := exprQCount_le_eWeight opM opW opQ k hOp e
      have hq := hQ g
      dsimp only [cWeight, eWeight, macroCompLen, compOpW, compQCount] at he ⊢
      rw [Nat.mul_add]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have he := exprQCount_le_eWeight opM opW opQ k hOp e
      have hb := compQCount_le_cWeight opM opW opQ sW sQ qW qQ k hOp hS hQ b
      dsimp only [cWeight, eWeight, macroCompLen, compOpW, compQCount] at he hb ⊢
      rw [Nat.mul_add]; omega
  | _, _, .consumeFirstM _ l p mk => by
      have hl := exprQCount_le_eWeight opM opW opQ k hOp l
      have hp := compQCount_le_cWeight opM opW opQ sW sQ qW qQ k hOp hS hQ p
      have hmk := exprQCount_le_eWeight opM opW opQ k hOp mk
      dsimp only [cWeight, eWeight, macroCompLen, compOpW, compQCount] at hl hp hmk ⊢
      rw [Nat.mul_add, Nat.mul_add]; omega
  | _, _, .foldM _ l z f => by
      have hl := exprQCount_le_eWeight opM opW opQ k hOp l
      have hz := exprQCount_le_eWeight opM opW opQ k hOp z
      have hf := compQCount_le_cWeight opM opW opQ sW sQ qW qQ k hOp hS hQ f
      dsimp only [cWeight, eWeight, macroCompLen, compOpW, compQCount] at hl hz hf ⊢
      rw [Nat.mul_add, Nat.mul_add]; omega

/-- Universal `CKAOp`+`CKASamp`+queries dominance by `cWeight`: `99820 * Q ≤ cWeight`. -/
theorem ckaQCount_le_cWeight {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (hOpEq : O.Op = CKAOp) (hSmpEq : I.smp.Samp = CKASamp)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    99820 * compQCount (fun o => ckaOpQ (hOpEq ▸ o)) (fun s => ckaSampQ (hSmpEq ▸ s)) (fun _ => 1) c ≤
      cWeight (fun o => ckaOpL (hOpEq ▸ o)) (fun o => ckaOpW (hOpEq ▸ o))
        (fun s => ckaSampL (hSmpEq ▸ s)) (fun _ => 1150) c :=
  compQCount_le_cWeight _ _ _ _ _ _ _ 99820
    (fun o => by generalize hOpEq ▸ o = o'; cases o' <;> (dsimp only [ckaOpQ, ckaOpL, ckaOpW]; omega))
    (fun s => by generalize hSmpEq ▸ s = s'; cases s' <;> (dsimp only [ckaSampQ, ckaSampL]; omega))
    (fun _ => by omega) c

/-- Sharper `CKAOp`+queries dominance (excluding `CKASamp.i`): `188066 * Q_noSamp ≤ cWeight`. -/
theorem ckaQCount_noSampI_le_cWeight {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (hOpEq : O.Op = CKAOp) (hSmpEq : I.smp.Samp = CKASamp)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    188066 * compQCount (fun o => ckaOpQ (hOpEq ▸ o)) (fun _ => 0) (fun _ => 1) c ≤
      cWeight (fun o => ckaOpL (hOpEq ▸ o)) (fun o => ckaOpW (hOpEq ▸ o))
        (fun s => ckaSampL (hSmpEq ▸ s)) (fun _ => 1150) c :=
  compQCount_le_cWeight _ _ _ _ _ _ _ 188066
    (fun o => by generalize hOpEq ▸ o = o'; cases o' <;> (dsimp only [ckaOpQ, ckaOpL, ckaOpW]; omega))
    (fun _ => by omega)
    (fun _ => by omega) c

theorem compQWeight_mul_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (w₁ w₂ : I.Tag → ℕ) (k : ℕ) (h : ∀ g, k * w₁ g ≤ w₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      k * compQWeight w₁ c ≤ compQWeight w₂ c
  | _, _, .ret _ | _, _, .sample _ _ => by dsimp only [compQWeight]; simp
  | _, _, .query g _ => h g
  | _, _, .bind c d | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      have hc := compQWeight_mul_le w₁ w₂ k h c
      have hd := compQWeight_mul_le w₁ w₂ k h d
      dsimp only [compQWeight]; rw [Nat.mul_add]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      compQWeight_mul_le w₁ w₂ k h b

/-- **One-line multi-FS `fig8RedQCount` bound from `MultiFsSrcBounds`**:
`fig8RedQCount ≤ L / 216 + QL / 1000`. -/
theorem fig8RedQCount_elimDynRed_compileFsMultiAtomicExt_of_srcBounds {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (stage la : Bool) (j qep qR B0 L W QL QW V SC LC : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT
        Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf lam B0) _ _ _
      .unit .unit .bool .bool)
    (hSrc : MultiFsSrcBounds B0 L W QL QW V SC LC R₀) :
    fig8RedQCount (I := fsaeadHeaderIface ℓ Pt)
      (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
        (compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)) ≤
      L / 216 + QL / 1000 := by
  refine (fig8RedQCount_elimDynRed_compileFsMultiAtomicExt_le stage la j qep qR B0 R₀).trans ?_
  rw [compQCount_split_qWeight _ _ _ R₀.init, compQCount_split_qWeight _ _ _ R₀.handle,
    compQCount_split_qWeight _ _ _ R₀.finish]
  have h1 : 216 * compQCount ckaOpQ ckaSampQ (fun _ => 0) R₀.init ≤
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ => 210) (fun _ => 115) R₀.init :=
    ckaMultiQCount_le_qfCompLen rfl rfl (fun _ => 210) (fun _ => le_rfl) (fun _ => 115) R₀.init
  have h2 : 216 * compQCount ckaOpQ ckaSampQ (fun _ => 0) R₀.handle ≤
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ => 210) (fun _ => 115) R₀.handle :=
    ckaMultiQCount_le_qfCompLen rfl rfl (fun _ => 210) (fun _ => le_rfl) (fun _ => 115) R₀.handle
  have h3 : 216 * compQCount ckaOpQ ckaSampQ (fun _ => 0) R₀.finish ≤
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ => 210) (fun _ => 115) R₀.finish :=
    ckaMultiQCount_le_qfCompLen rfl rfl (fun _ => 210) (fun _ => le_rfl) (fun _ => 115) R₀.finish
  have hSumQ : 216 * (compQCount ckaOpQ ckaSampQ (fun _ => 0) R₀.init +
      compQCount ckaOpQ ckaSampQ (fun _ => 0) R₀.handle +
      compQCount ckaOpQ ckaSampQ (fun _ => 0) R₀.finish) ≤ L := by
    have h123 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    rw [← Nat.mul_add, ← Nat.mul_add] at h123
    exact h123.trans hSrc.qfLen
  have hq1 := compQWeight_mul_le routerQCap routerQLenCap 1000 routerQCap_mul_le_routerQLenCap R₀.init
  have hq2 := compQWeight_mul_le routerQCap routerQLenCap 1000 routerQCap_mul_le_routerQLenCap R₀.handle
  have hq3 := compQWeight_mul_le routerQCap routerQLenCap 1000 routerQCap_mul_le_routerQLenCap R₀.finish
  have hSumW : 1000 * (compQWeight routerQCap R₀.init +
      compQWeight routerQCap R₀.handle +
      compQWeight routerQCap R₀.finish) ≤ QL := by
    have h123 := Nat.add_le_add (Nat.add_le_add hq1 hq2) hq3
    rw [← Nat.mul_add, ← Nat.mul_add] at h123
    exact h123.trans hSrc.qLen
  omega

/-- **One-line multi-FS DF `fig8RedQCount` bound from `MultiFsSrcBounds`**:
`fig8RedQCount ≤ L / 216 + QL / 1000`. -/
theorem fig8RedQCount_elimDynRed_compileFsMultiDFAtomicExt_of_srcBounds {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (stage la : Bool) (j qep qR B0 L W QL QW V SC LC : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT
        Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf lam B0) _ _ _
      .unit .unit .bool .bool)
    (hSrc : MultiFsSrcBounds B0 L W QL QW V SC LC R₀) :
    fig8RedQCount (I := fsaeadHeaderIface ℓ Pt)
      (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
        (compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)) ≤
      L / 216 + QL / 1000 := by
  refine (fig8RedQCount_elimDynRed_compileFsMultiDFAtomicExt_le stage la j qep qR B0 R₀).trans ?_
  rw [compQCount_split_qWeight _ _ _ R₀.init, compQCount_split_qWeight _ _ _ R₀.handle,
    compQCount_split_qWeight _ _ _ R₀.finish]
  have h1 : 216 * compQCount ckaOpQ ckaSampQ (fun _ => 0) R₀.init ≤
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ => 210) (fun _ => 115) R₀.init :=
    ckaMultiQCount_le_qfCompLen rfl rfl (fun _ => 210) (fun _ => le_rfl) (fun _ => 115) R₀.init
  have h2 : 216 * compQCount ckaOpQ ckaSampQ (fun _ => 0) R₀.handle ≤
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ => 210) (fun _ => 115) R₀.handle :=
    ckaMultiQCount_le_qfCompLen rfl rfl (fun _ => 210) (fun _ => le_rfl) (fun _ => 115) R₀.handle
  have h3 : 216 * compQCount ckaOpQ ckaSampQ (fun _ => 0) R₀.finish ≤
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ => 210) (fun _ => 115) R₀.finish :=
    ckaMultiQCount_le_qfCompLen rfl rfl (fun _ => 210) (fun _ => le_rfl) (fun _ => 115) R₀.finish
  have hSumQ : 216 * (compQCount ckaOpQ ckaSampQ (fun _ => 0) R₀.init +
      compQCount ckaOpQ ckaSampQ (fun _ => 0) R₀.handle +
      compQCount ckaOpQ ckaSampQ (fun _ => 0) R₀.finish) ≤ L := by
    have h123 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    rw [← Nat.mul_add, ← Nat.mul_add] at h123
    exact h123.trans hSrc.qfLen
  have hq1 := compQWeight_mul_le routerQCap routerQLenCap 1000 routerQCap_mul_le_routerQLenCap R₀.init
  have hq2 := compQWeight_mul_le routerQCap routerQLenCap 1000 routerQCap_mul_le_routerQLenCap R₀.handle
  have hq3 := compQWeight_mul_le routerQCap routerQLenCap 1000 routerQCap_mul_le_routerQLenCap R₀.finish
  have hSumW : 1000 * (compQWeight routerQCap R₀.init +
      compQWeight routerQCap R₀.handle +
      compQWeight routerQCap R₀.finish) ≤ QL := by
    have h123 := Nat.add_le_add (Nat.add_le_add hq1 hq2) hq3
    rw [← Nat.mul_add, ← Nat.mul_add] at h123
    exact h123.trans hSrc.qLen
  omega

end CompilerTransfers

end Computational.Proofs.WordRAM.Session.TightAdviceSitesFig8Core
