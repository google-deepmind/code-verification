/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuerySess  -- proof-setup: allow-public-import sessTblL appears in exported transfer theorems
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift  -- proof-setup: allow-public-import PureAuxBundle / compilePureAux* appear in exported qf transfer theorems
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase  -- proof-setup: allow-public-import substQueryComp appears in exported sharp router length theorem
public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import compLitW appears in exported closer signatures
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import RedOps / compOpW / exprOpW appear in exported closer signatures
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported closer signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import dynExtOps / elimDynRed / instDynRed / pureOpLiftFig8 appear in exported transfer theorems
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynFig8SingleRed appears in exported transfer theorems
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import compileDynFig8Red / compileDynOuterDFRed appear in exported closer signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import fig8ToSessOps / liftSessBaseRed / ptStbl / sessBaseIface / sessReSampFn / withAtomicSmp appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets  -- proof-setup: allow-public-import Fig8BaseQCCaps appears in exported QC cap theorems
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import fig8SmallHmacOpB / clampQueryCode / sessSmallTag appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import ckaQC / prngQC / fsQC / fig8QC appear in exported QC cap theorems
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import *_opCap QueryCodes / sessOpAnsCap / ckaPrngAnsCap appear in exported QC cap theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget  -- proof-setup: allow-public-import Red1StaticCap appears in exported closer signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceCore  -- proof-setup: allow-public-import QueryLBy / liftCompLen / tightCompLen / tightExprLen / sessOpLenTight / sessOpWTight appear in exported signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceMacro  -- proof-setup: allow-public-import SmallEnvMap / compVarCount / compQWeight / compSQWeight appear in exported signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceSharp  -- proof-setup: allow-public-import fig8CW / fig8EW / fig8SharpOpMacroLDyn / fig8SharpOpWCap / sessBaseTagLenSharp / sharpSampM appear in exported signatures
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessCoinCapsLib
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.TightAdviceQC
import Computational.Proofs.WordRAM.Session.TightAdviceWeight

/-!
# Tight Static-Cap Core for `Fig8` and `OuterDF` Reductions (`Session/TightAdviceFig8Core`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Supplies the generic closers and algebraic transfers shared by all **17** `Fig8` (`10`) and
`OuterDF` (`7`) dynamic reductions:
* **§1 Node-to-length dominance & `sessPureExtCode` frame-requirement discharge** (`compNodes ≤
  2 * tightCompLen` under `1 ≤ opL`), eliminating separate `compNodes` bounds.
* **§2 Public codec / `hWidth` / `Fig8BaseQCCaps` helpers** for `fig8QC`, `ckaQC`,
  `ckaSessQueryCode_opCap`, `prngQC`, `fsQC`, and `dfSessQueryCode_opCap`.
* **§3 Generic tight closers** `compileDynFig8Red_tight` (`cP = 4300`) and
  `compileDynOuterDFRed_tight` (`cP = 5700`) parameterized by `(Lcap WopCap litCap capB capL)`
  plus `fig8CW` wrappers for single-session `M1` reductions.
* **§4 `compLitW` and `fig8CW` transfers** across `dynFig8SingleRed` and `elimDynRed`.
* **§5 `qFree`-aware macro length (`qfExprLen`/`qfCompLen`) and split-`ctrlNodes`
  `substQueryComp` bound** (`compSmallCtrlNodes × (90 + rCap) + compLoopCtrlNodes × (900 + rCap)`)
  for both the `3 XS` pure-op simulators (`challSim`, `privRedB`, `challSimDF`) and the `3`
  multi-session FS router reductions (`redFSAuth`, `B_fs`, `B_fs_u`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (GRedBounded ratchetCostBudget)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPureOp AtomicSpqrKemOp AtomicSymOp Comp
  CostedReduction Expr GameCodec Iface IdKey Ops SMTag SMTagDF Sig Ty Var atomicCurveCheckOps
  atomicFig8Ops atomicPtDecOps atomicPureOps atomicSessionOps atomicSig atomicSpqrKemOps bits
  ckaTargetIface fig8SmCodec fig8SmCodecDF fig8SmIface fig8SmIfaceDF fsaeadHeaderIface liftRen
  prngTargetIface reductionSizeBudget)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed guardQ liftC liftE
  liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.sum sessTbl sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (callBinaryComp exprWk1 liftEnv1
  liftEnv2 liftEnvFold liftEnvFst liftEnvMk3 liftEnvPred2 substExpr substNoQueryComp substQueryComp)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode asmExtWC concreteCompMapCfmCode
  concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT dynExtOps dynInTy elimDynComp elimDynExpr
  elimDynRed instDynComp instDynExpr instDynRed pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8SingleRed dynPureAuxBind
  dynPureAuxInit)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynFig8Red
  compileDynOuterDFRed dynFig8Dst dynFig8FB dynFig8HB dynFig8SmCodecCode dynFig8SmDFCodecCode
  dynFig8XF dynFig8XI mkDynFig8RedParams mkDynOuterDFRedParams)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sess_compReq_le_nodes)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (dfChalQC dfSessQueryCode fig8CapNat
  fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileFig8Adv compileRedB_reSampR
  compileSessAdv dropSamplePtC fig8ToSessOps inlOpsC inlOpsE isSamplePt liftSessBaseRed
  noSamp ptStbl reSampEC sessBaseIface sessPtIface sessReSampFn withAtomicSmp
  withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets (Fig8BaseQCCaps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ckaSessQueryCode mkSessRedParams
  prngSessQueryCode reSampEC_sessBaseExtCodeC_eq reSampQC sessBaseExtCodeC sessBaseSampCode_L
  sessBaseSampCode_W sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen ckaSessQueryCode_queryL
  ckaSessQueryCode_queryR ckaSessQueryCode_queryW clampQueryCode clampQueryCode_queryW
  compileComp_clampQueryCode_eq compileRedB_clampQueryCode_eq compReq_clampQueryCode_eq
  dfSessQueryCode_queryL dfSessQueryCode_queryW fig8SmCodecCode_small fig8SmDFCodecCode_small
  fig8SmDFDesLen_le fig8SmDFQDesCode fig8SmDFQDesLen fig8SmDesLen_le fig8SmQDesCode fig8SmQDesLen
  fig8SmSerLen_le fig8SmallHmacOpB nativeRC_pcCaps phaseDesLen prngSessQueryCode_queryL
  prngSessQueryCode_queryR prngSessQueryCode_queryW reSamp_liftFig8_queriesIn_small sLayPtDesLen_eq
  sLayPtPlainLen sessSmallTag sp_fig8SmDFQDesCode sp_fig8SmQDesCode sp_phaseDesCode)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes
  ratchetCostBudget_le_sessionRAMTimeMax_of_le)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8Delta fig8FB fig8HB fig8QC
  fig8TS fig8_hWidth fsQC prngQC)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (fig8StepTD fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (f8SessQueryCode_tight
  f8SessQueryCode_tight_queryL f8SessQueryCode_tight_queryR f8SessQueryCode_tight_queryW
  fsSessQueryCode_tight fsSessQueryCode_tight_queryL fsSessQueryCode_tight_queryR
  fsSessQueryCode_tight_queryW)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap fsAnsCap
  sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (nativeRC_reSampR)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (dfSessQueryCode_opCap_queryR outerDFDelta
  outerDFTD outerDFTS outerDFXF outerDFXI outerDFXS outerDF_hWidth outerDst outerFB outerHB
  outerPhaseCostCap)
open Computational.Proofs.WordRAM.Session.SessCoinCapsLib (compLitW_dropSamplePtC compLitW_le_four_size
  compLitW_liftC_le compLitW_renameM sessTbl_post_litW_zero)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap ckaSessQueryCode_opCap
  dfChalQC_tight dfSessQueryCode_opCap fsSessQueryCode_opCap prngSessQueryCode_opCap sessOpAnsCap
  sessOpAnsCap_le_primCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (ExtCodeCLBy ExtOpLen QueryLBy
  asmExtCodeC_extCodeCLBy compLen_le_tightCompLen compLitW_elimDynComp_eq' compOpW_liftC_le
  compOpW_mono compOpW_renameM compileRedB_tight_cap exprLitW_renameM exprOpW_renameM
  isCompMFTbl0Op liftCompLen liftExprLen liftExprLen_of_qFree pureOpLenTight pureOpLenTight_ge_48
  pureOpWTight reSampEC_extCodeCLBy sessOpLenTight sessOpWTight sessPureExtCode_extOpLen
  sessPureExtCode_extWOp_tight tightCompLen tightCompLen_liftC_le tightCompLen_renameM
  tightExprLen tightExprLen_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (SmallEnvMap compCtrlNodes compQWeight
  compQWeight_renameM compSQWeight compVarCount compVarCount_renameM exprVarCount
  liftCompLen_inlOpsC liftCompLen_renameM liftCompLen_substNoQueryComp_le liftExprLen_inlOpsE
  liftExprLen_renameM liftExprLen_substExpr_le macroCompLen macroExprLen qFree_inlOpsE
  qFree_renameM qFree_substExpr smallEnvMap_liftEnv1 smallEnvMap_liftEnv2 smallEnvMap_liftEnvFold
  smallEnvMap_liftEnvFst smallEnvMap_liftEnvMk3 smallEnvMap_liftEnvPred2)
open Computational.Proofs.WordRAM.Session.TightAdviceQC (sessTbl_postLen6 sessTbl_postOpW0)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (fig8CW fig8EW fig8SharpOpMacroLDyn
  fig8SharpOpWCap liftOpMacroL_sessBase_sharp_le liftSampMacroL_ptStbl_sharp_le
  sessBaseTagLenSharp sessGrpTagLenSharp sessOpWTight_le_sharp sessSpqrTagLenSharp
  sessSymTagLenSharp sharpOpMacroLDyn sharpOpWCap sharpSampM)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (cWeight eWeight
  liftExprLen_le_macroExprLen liftOpMacroL liftQueryMacroL liftSampMacroL
  tightExprLen_le_macroExprLen_of_qFree)

namespace Computational.Proofs.WordRAM.Session.TightAdviceFig8Core

/-! ## §1. Node-to-Length Dominance & Pure-Op Lift Invariant -/

section NodesLeTightLen

private theorem pureOpLenTight_pos (p : AtomicPureOp) : 1 ≤ pureOpLenTight p :=
  Nat.le_trans (by decide) (pureOpLenTight_ge_48 p)

private theorem exprNodes_pos {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), 1 ≤ exprNodes e := by
  intro Γ t e
  cases e <;> (dsimp only [exprNodes]; omega)

private theorem exprNodes_le_tightExprLen {S : Sig} {O : Ops S} {opL : O.Op → ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ExprOps (fun o => 1 ≤ opL o) e → exprNodes e ≤ tightExprLen opL e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => by dsimp only [exprNodes, tightExprLen]; omega
  | _, _, .op _ a, h => by
      have ih := exprNodes_le_tightExprLen a h.2
      have ho := h.1
      dsimp only [exprNodes, tightExprLen]; omega
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => by
      have ih := exprNodes_le_tightExprLen a h
      dsimp only [exprNodes, tightExprLen]; omega
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      have iha := exprNodes_le_tightExprLen a h.1
      have ihb := exprNodes_le_tightExprLen b h.2
      dsimp only [exprNodes, tightExprLen]; omega
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      have iha := exprNodes_le_tightExprLen a h.1
      have ihb := exprNodes_le_tightExprLen b h.2.1
      have ihc := exprNodes_le_tightExprLen c h.2.2
      dsimp only [exprNodes, tightExprLen]; omega

private theorem compNodes_le_two_tightCompLen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {opL : O.Op → ℕ} {sL : ℕ} {qL : I.Tag → ℕ} (hs : 1 ≤ sL) (hq : ∀ g, 1 ≤ qL g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompOps (fun o => 1 ≤ opL o) c → compNodes c ≤ 2 * tightCompLen opL sL qL c
  | _, _, .ret e, h => by
      have hp := exprNodes_pos e
      have he := exprNodes_le_tightExprLen e h
      dsimp only [compNodes, tightCompLen]; omega
  | _, _, .bind c k, h => by
      have ihc := compNodes_le_two_tightCompLen hs hq c h.1
      have ihk := compNodes_le_two_tightCompLen hs hq k h.2
      dsimp only [compNodes, tightCompLen]; omega
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h => by
      have hb := exprNodes_le_tightExprLen b h.1
      have ihc := compNodes_le_two_tightCompLen hs hq c h.2.1
      have ihd := compNodes_le_two_tightCompLen hs hq d h.2.2
      dsimp only [compNodes, tightCompLen]; omega
  | _, _, .sample _ e, h => by
      have he := exprNodes_le_tightExprLen e h
      dsimp only [compNodes, tightCompLen]; omega
  | _, _, .query g e, h => by
      have he := exprNodes_le_tightExprLen e h
      have hg := hq g
      dsimp only [compNodes, tightCompLen]; omega
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h => by
      have he := exprNodes_le_tightExprLen e h.1
      have ihb := compNodes_le_two_tightCompLen hs hq b h.2
      dsimp only [compNodes, tightCompLen]; omega
  | _, _, .consumeFirstM _ l p mk, h => by
      have hl := exprNodes_le_tightExprLen l h.1
      have ihp := compNodes_le_two_tightCompLen hs hq p h.2.1
      have hmk := exprNodes_le_tightExprLen mk h.2.2
      dsimp only [compNodes, tightCompLen]; omega
  | _, _, .foldM _ l z f, h => by
      have hl := exprNodes_le_tightExprLen l h.1
      have hz := exprNodes_le_tightExprLen z h.2.1
      have ihf := compNodes_le_two_tightCompLen hs hq f h.2.2
      dsimp only [compNodes, tightCompLen]; omega

private theorem sessTbl_isSome_eq_false_imp_pos {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (h : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = false) :
    1 ≤ sessOpLenTight o := by
  rcases o with ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o)
  · exact pureOpLenTight_pos p
  · cases h
  · cases o <;> cases h
  · cases o <;> cases h
  · cases h
  · cases o <;> cases h
  · cases o <;> cases h

private theorem exprOps_of_qFree_sessTbl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      qFree (sessTbl ℓ Pt emb C K Dh encPt encT decT lam) e = true →
      ExprOps (fun o => 1 ≤ sessOpLenTight o) e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; trivial
  | op o a iha =>
      intro h
      dsimp only [qFree] at h
      obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp h
      have hfalse : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = false := by
        cases hc : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome <;> simp_all
      exact ⟨sessTbl_isSome_eq_false_imp_pos emb C K Dh encPt encT decT lam o hfalse, iha ha⟩
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha | inl _ iha
  | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      intro h; exact iha h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb =>
      intro h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨iha ha, ihb hb⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      intro h
      obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      exact ⟨iha ha, ihb hb, ihc hc⟩

private theorem sessTbl_post_ops_pos {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (h : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = true) :
    ExprOps (fun o => 1 ≤ sessOpLenTight o)
      ((sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).get h).post := by
  rcases o with ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o)
  · cases h
  · trivial
  · cases o <;> trivial
  · cases o <;> trivial
  · trivial
  · cases o <;> trivial
  · cases o <;> trivial

private theorem compOps_liftE_sessTbl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T T') (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (stbl : SampQTbl I T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      CompOps (fun o => 1 ≤ sessOpLenTight o)
        (liftE I E (sessTbl ℓ Pt emb C K Dh encPt encT decT lam) stbl e) := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o a iha =>
      cases his : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome with
      | true =>
          dsimp only [liftE]
          simp only [his, ↓reduceDIte, CompOps, ExprOps]
          exact ⟨iha, trivial,
            (exprOps_renameM _ _).2 (sessTbl_post_ops_pos emb C K Dh encPt encT decT lam o his)⟩
      | false =>
          have hoPos := sessTbl_isSome_eq_false_imp_pos emb C K Dh encPt encT decT lam o his
          dsimp only [liftE, guardQ]
          simp only [his, Bool.false_eq_true, ↓reduceDIte]
          cases hq : qFree (sessTbl ℓ Pt emb C K Dh encPt encT decT lam) (.op o a) with
          | true =>
              simp only [↓reduceIte]
              exact exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam (.op o a) hq
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨iha, hoPos, trivial⟩
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha | inl _ iha
  | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      dsimp only [liftE, guardQ]
      split_ifs with hq
      · exact exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam _ hq
      · exact ⟨iha, trivial⟩
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
      dsimp only [liftE, guardQ]
      split_ifs with hq
      · exact exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam _ hq
      · exact ⟨iha, (compOps_renameM _ _).2 ihb, trivial, trivial⟩
  | letE _ _ iha ihb =>
      dsimp only [liftE, guardQ]
      split_ifs with hq
      · exact exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam _ hq
      · exact ⟨iha, ihb⟩
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      dsimp only [liftE, guardQ]
      split_ifs with hq
      · exact exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam _ hq
      · exact ⟨iha, trivial, (compOps_renameM _ _).2 ihb⟩
  | ite _ _ _ iha ihb ihc =>
      dsimp only [liftE, guardQ]
      split_ifs with hq
      · exact exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam _ hq
      · exact ⟨iha, trivial, (compOps_renameM _ _).2 ihb, (compOps_renameM _ _).2 ihc⟩
  | caseOpt _ _ _ iha ihb ihc =>
      dsimp only [liftE, guardQ]
      split_ifs with hq
      · exact exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam _ hq
      · exact ⟨iha, trivial, (compOps_renameM _ _).2 ihb, (compOps_renameM _ _).2 ihc⟩
  | caseSum _ _ _ iha ihb ihc =>
      dsimp only [liftE, guardQ]
      split_ifs with hq
      · exact exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam _ hq
      · exact ⟨iha, trivial, (compOps_renameM _ _).2 ihb, (compOps_renameM _ _).2 ihc⟩
  | foldrB _ _ _ _ iha ihb ihc =>
      dsimp only [liftE, guardQ]
      split_ifs with hq
      · exact exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam _ hq
      · exact ⟨iha, ⟨⟨trivial, trivial, ⟨trivial, trivial⟩⟩,
          ⟨(compOps_renameM _ _).2 ihb, ⟨trivial, trivial, (compOps_renameM _ _).2 ihc⟩⟩⟩⟩
  | tset _ _ _ iha ihb ihc =>
      dsimp only [liftE, guardQ]
      split_ifs with hq
      · exact exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam _ hq
      · exact ⟨iha, (compOps_renameM _ _).2 ihb, (compOps_renameM _ _).2 ihc,
          trivial, trivial, trivial⟩

private theorem compOps_liftC_sessTbl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T T') (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (stbl : SampQTbl I T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t),
      CompOps (fun o => 1 ≤ sessOpLenTight o)
        (liftC I E (sessTbl ℓ Pt emb C K Dh encPt encT decT lam) stbl c) := by
  intro Γ t c
  induction c with
  | ret e => exact compOps_liftE_sessTbl I E emb stbl C K Dh encPt encT decT lam e
  | bind _ _ ihc ihk => exact ⟨ihc, ihk⟩
  | ite b _ _ ihc ihd =>
      have ihb := compOps_liftE_sessTbl I E emb stbl C K Dh encPt encT decT lam b
      dsimp only [liftC]
      split_ifs with hq
      · exact ⟨exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam b hq, ihc, ihd⟩
      · exact ⟨ihb, trivial, (compOps_renameM _ _).2 ihc, (compOps_renameM _ _).2 ihd⟩
  | caseOpt b _ _ ihc ihd =>
      have ihb := compOps_liftE_sessTbl I E emb stbl C K Dh encPt encT decT lam b
      dsimp only [liftC]
      split_ifs with hq
      · exact ⟨exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam b hq, ihc, ihd⟩
      · exact ⟨ihb, trivial, (compOps_renameM _ _).2 ihc, (compOps_renameM _ _).2 ihd⟩
  | caseSum b _ _ ihc ihd =>
      have ihb := compOps_liftE_sessTbl I E emb stbl C K Dh encPt encT decT lam b
      dsimp only [liftC]
      split_ifs with hq
      · exact ⟨exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam b hq, ihc, ihd⟩
      · exact ⟨ihb, trivial, (compOps_renameM _ _).2 ihc, (compOps_renameM _ _).2 ihd⟩
  | sample s e =>
      have ihe := compOps_liftE_sessTbl I E emb stbl C K Dh encPt encT decT lam e
      dsimp only [liftC]
      by_cases hs : (stbl s).isSome = true
      · simp only [hs, ↓reduceDIte]
        cases hq : qFree (sessTbl ℓ Pt emb C K Dh encPt encT decT lam) e with
        | true =>
            simp only [↓reduceIte]
            exact exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam e hq
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨ihe, trivial⟩
      · simp only [hs]
        cases hq : qFree (sessTbl ℓ Pt emb C K Dh encPt encT decT lam) e with
        | true =>
            simp only [↓reduceIte]
            exact exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam e hq
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨ihe, trivial⟩
  | query g e =>
      have ihe := compOps_liftE_sessTbl I E emb stbl C K Dh encPt encT decT lam e
      dsimp only [liftC]
      cases hq : qFree (sessTbl ℓ Pt emb C K Dh encPt encT decT lam) e with
      | true =>
          simp only [↓reduceIte]
          exact exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam e hq
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨ihe, trivial⟩
  | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
      have ihe := compOps_liftE_sessTbl I E emb stbl C K Dh encPt encT decT lam e
      dsimp only [liftC]
      split_ifs with hq
      · exact ⟨exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam e hq, ihb⟩
      · exact ⟨ihe, trivial, (compOps_renameM _ _).2 ihb⟩
  | consumeFirstM _ l _ mk ihp =>
      have ihl := compOps_liftE_sessTbl I E emb stbl C K Dh encPt encT decT lam l
      have ihmk := compOps_liftE_sessTbl I E emb stbl C K Dh encPt encT decT lam mk
      dsimp only [liftC]
      split_ifs with hq
      · exact ⟨exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam l
            (Bool.and_eq_true_iff.mp hq).1,
          ihp,
          exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam mk
            (Bool.and_eq_true_iff.mp hq).2⟩
      · exact ⟨ihl, ⟨⟨trivial, ⟨(compOps_renameM _ _).2 ihmk, ⟨trivial, trivial⟩⟩⟩,
          ⟨⟨trivial, ⟨trivial, (compOps_renameM _ _).2 ihp⟩, ⟨trivial, trivial⟩⟩,
            ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩
  | foldM _ l z _ ihf =>
      have ihl := compOps_liftE_sessTbl I E emb stbl C K Dh encPt encT decT lam l
      have ihz := compOps_liftE_sessTbl I E emb stbl C K Dh encPt encT decT lam z
      dsimp only [liftC]
      split_ifs with hq
      · exact ⟨exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam l
            (Bool.and_eq_true_iff.mp hq).1,
          exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam z
            (Bool.and_eq_true_iff.mp hq).2,
          ihf⟩
      · exact ⟨ihl, (compOps_renameM _ _).2 ihz, trivial, trivial, (compOps_renameM _ _).2 ihf⟩

private theorem compOps_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {P : O.Op → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      CompOps P c → CompOps P (dropSamplePtC c h)
  | _, _, .ret _, _, hc => hc
  | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, h, hc => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · exact hc
      · exact hc
      · exact hc
      · exact hc
      · exact hc
      · exact nomatch h
  | _, _, .bind c k, h, hc =>
      ⟨compOps_dropSamplePtC c (Bool.and_eq_true_iff.mp h).1 hc.1,
       compOps_dropSamplePtC k (Bool.and_eq_true_iff.mp h).2 hc.2⟩
  | _, _, .ite _ c d, h, hc | _, _, .caseOpt _ c d, h, hc | _, _, .caseSum _ c d, h, hc =>
      ⟨hc.1,
       compOps_dropSamplePtC c (Bool.and_eq_true_iff.mp h).1 hc.2.1,
       compOps_dropSamplePtC d (Bool.and_eq_true_iff.mp h).2 hc.2.2⟩
  | _, _, .iter _ _ b, h, hc | _, _, .findM _ _ b, h, hc | _, _, .anyM _ _ b, h, hc
  | _, _, .mapM _ _ b, h, hc => ⟨hc.1, compOps_dropSamplePtC b h hc.2⟩
  | _, _, .consumeFirstM _ _ p _, h, hc => ⟨hc.1, compOps_dropSamplePtC p h hc.2.1, hc.2.2⟩
  | _, _, .foldM _ _ _ f, h, hc => ⟨hc.1, hc.2.1, compOps_dropSamplePtC f h hc.2.2⟩

private theorem compOps_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {P : O.Op → Prop} (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompOps P c → CompOps P (reSampC f c)
  | _, _, .ret _, hc | _, _, .sample _ _, hc | _, _, .query _ _, hc => hc
  | _, _, .bind c k, hc => ⟨compOps_reSampC f c hc.1, compOps_reSampC f k hc.2⟩
  | _, _, .ite _ c d, hc | _, _, .caseOpt _ c d, hc | _, _, .caseSum _ c d, hc =>
      ⟨hc.1, compOps_reSampC f c hc.2.1, compOps_reSampC f d hc.2.2⟩
  | _, _, .iter _ _ b, hc | _, _, .findM _ _ b, hc | _, _, .anyM _ _ b, hc
  | _, _, .mapM _ _ b, hc => ⟨hc.1, compOps_reSampC f b hc.2⟩
  | _, _, .consumeFirstM _ _ p _, hc => ⟨hc.1, compOps_reSampC f p hc.2.1, hc.2.2⟩
  | _, _, .foldM _ _ _ f', hc => ⟨hc.1, hc.2.1, compOps_reSampC f f' hc.2.2⟩

private theorem sessBaseTagLenSharp_pos {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (chalLen : I.Tag → ℕ)
    (hChal : ∀ g, 1 ≤ chalLen g)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) :
    1 ≤ sessBaseTagLenSharp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) chalLen g := by
  rcases g with ⟨((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o), hh⟩ | (⟨s, hh⟩ | g₀)
  · exact nomatch hh
  · dsimp only [sessBaseTagLenSharp]; omega
  · cases o <;> (dsimp only [sessBaseTagLenSharp, sessSymTagLenSharp]; (try split_ifs) <;> omega)
  · cases o <;> (dsimp only [sessBaseTagLenSharp, sessGrpTagLenSharp]; omega)
  · dsimp only [sessBaseTagLenSharp]; omega
  · cases o <;> (dsimp only [sessBaseTagLenSharp]; omega)
  · cases o <;> (dsimp only [sessBaseTagLenSharp, sessSpqrTagLenSharp]; omega)
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hh
    · exact nomatch hh
    · exact nomatch hh
    · exact nomatch hh
    · exact nomatch hh
    · dsimp only [sessBaseTagLenSharp]; omega
  · exact hChal g₀

end NodesLeTightLen

/-! ## §2. Public Codec, `hWidth`, and `Fig8BaseQCCaps` Helpers -/

section CodecAndQCCaps

private theorem dynFig8SmCodecCode_des_cases {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    (t = .unit ∧ cc.des t =
      Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode
        (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial ∧
      cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial) ∨
    (t = .bool ∧ cc.des t =
      Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode
        (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ∧
      cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial) ∨
    (t = dynInTy .unit ∧ cc.des t =
      Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode
        (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ ∧
      cc.desLen t =
        phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) ∨
    (cc.des t = fig8SmQDesCode (ℓ := ℓ) (Pt := Pt) w hw0 ∧
      cc.desLen t = fig8SmQDesLen (ℓ := ℓ) (Pt := Pt) w hw0) := by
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

private theorem dynFig8SmCodecCode_small' {ℓ w tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS) N := by
  refine ⟨fun t o ho => ?_,
    (fig8SmCodecCode_small (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN).2⟩
  rcases dynFig8SmCodecCode_des_cases (tD := tD) (tS := tS) hw0 t with
      ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨hd, hl⟩
  · rw [hd]; rw [hl] at ho; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
  · rw [hd]; rw [hl] at ho; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
  · rw [hd]; rw [hl] at ho
    exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
  · rw [hd]; rw [hl] at ho; exact sp_fig8SmQDesCode hw0 hwN h512 hPtN hℓN o ho

private theorem dynFig8SmCodecCode_desLen_le' {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS).desLen t ≤ 2200 := by
  rcases dynFig8SmCodecCode_des_cases (tD := tD) (tS := tS) hw0 t with
      ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, hl⟩
  · refine hl.le.trans
      ((congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .unit trivial)).le.trans ?_)
    dsimp only [sLayPtPlainLen]; omega
  · refine hl.le.trans
      ((congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .bool trivial)).le.trans ?_)
    dsimp only [sLayPtPlainLen]; omega
  · refine hl.le.trans
      ((congrArg (4 + ·)
        (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 (dynInTy .unit)
          ⟨⟨trivial, trivial⟩, trivial⟩)).le.trans ?_)
    dsimp only [dynInTy, IdsT, IdKey, sLayPtPlainLen, aSortDesLen]; omega
  · rw [hl]; exact fig8SmDesLen_le (ℓ := ℓ) (Pt := Pt) hw0 (.sum .unit .unit)

private theorem dynFig8SmDFCodecCode_des_cases {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    (t = .unit ∧ cc.des t =
      Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode
        (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial ∧
      cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial) ∨
    (t = .bool ∧ cc.des t =
      Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode
        (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ∧
      cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial) ∨
    (t = dynInTy .unit ∧ cc.des t =
      Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode
        (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ ∧
      cc.desLen t =
        phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) ∨
    (cc.des t = fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w hw0 ∧
      cc.desLen t = fig8SmDFQDesLen (ℓ := ℓ) (Pt := Pt) w hw0) := by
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

private theorem dynFig8SmDFCodecCode_small' {ℓ w tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS) N := by
  refine ⟨fun t o ho => ?_,
    (fig8SmDFCodecCode_small (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN).2⟩
  rcases dynFig8SmDFCodecCode_des_cases (tD := tD) (tS := tS) hw0 t with
      ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨hd, hl⟩
  · rw [hd]; rw [hl] at ho; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
  · rw [hd]; rw [hl] at ho; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
  · rw [hd]; rw [hl] at ho
    exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
  · rw [hd]; rw [hl] at ho; exact sp_fig8SmDFQDesCode hw0 hwN h512 hPtN hℓN o ho

private theorem dynFig8SmDFCodecCode_desLen_le' {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS).desLen t ≤ 3600 := by
  rcases dynFig8SmDFCodecCode_des_cases (tD := tD) (tS := tS) hw0 t with
      ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, hl⟩
  · refine hl.le.trans
      ((congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .unit trivial)).le.trans ?_)
    dsimp only [sLayPtPlainLen]; omega
  · refine hl.le.trans
      ((congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .bool trivial)).le.trans ?_)
    dsimp only [sLayPtPlainLen]; omega
  · refine hl.le.trans
      ((congrArg (4 + ·)
        (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 (dynInTy .unit)
          ⟨⟨trivial, trivial⟩, trivial⟩)).le.trans ?_)
    dsimp only [dynInTy, IdsT, IdKey, sLayPtPlainLen, aSortDesLen]; omega
  · rw [hl]; exact fig8SmDFDesLen_le (ℓ := ℓ) (Pt := Pt) hw0 (.sum .unit .unit)

private theorem sessOpAnsCap_le_192 {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (o : SessOp) :
    sessOpAnsCap ℓ o ≤ 2 ^ 192 := by
  have h := sessOpAnsCap_le_primCap ℓ o
  have h2 : 18 * 10 ^ 6 + 2 ^ 23 ≤ 2 ^ 192 := by norm_num
  omega

theorem fig8_hWidth_consequences_tight {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    dynFig8FB ℓ n ≤ 2 ^ 192 ∧
    dynFig8HB ℓ n ≤ 2 ^ 192 ∧
    (∀ g₀, fsAnsCap ℓ q n g₀ ≤ 2 ^ 192) ∧
    (∀ g₀, fig8AnsCap ℓ q n g₀ ≤ 2 ^ 192) := by
  have hfit : Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8TS ℓ w n q < 2 ^ w :=
    fig8_hWidth hWin hℓ hW
  have hw2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have htot : Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8TS ℓ w n q ≤ 2 ^ 192 :=
    (Nat.lt_of_lt_of_le hfit hw2).le
  have hHB_hmax : fig8HB ℓ n ≤ Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q := by
    unfold Hmax; exact Nat.le_add_right _ _
  have hHB : dynFig8HB ℓ n ≤ 2 ^ 192 := by
    change fig8HB ℓ n ≤ 2 ^ 192
    exact (hHB_hmax.trans (Nat.le_add_right _ _)).trans htot
  have hFB : dynFig8FB ℓ n ≤ 2 ^ 192 := by
    change fig8FB ℓ n ≤ 2 ^ 192
    exact (Nat.le_add_right (fig8FB ℓ n) (2 ^ 36)).trans hHB
  have hQM : sessQueryMaxF8 ℓ n ≤ fig8HB ℓ n := by
    dsimp only [fig8HB, fig8FB]
    exact (Nat.le_add_right _ 64).trans (Nat.le_add_right _ _)
  have hTS : 48 * ℓ + 2 ^ 28 * (q + 2) ≤ fig8TS ℓ w n q := by
    dsimp only [fig8TS, fig8StepTS]
    have hk : 0 < 2 * (9 * w + 160) :=
      Nat.mul_pos (by decide) (Nat.add_pos_right (9 * w) (by decide))
    exact (Nat.le_mul_of_pos_left (48 * ℓ + 2 ^ 28 * (q + 2)) hk).trans
      ((Nat.le_add_left _ (192 * n)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 2048)))
  have hBound : sessQueryMaxF8 ℓ n + (48 * ℓ + 2 ^ 28 * (q + 2)) ≤ 2 ^ 192 :=
    (Nat.add_le_add hQM hTS).trans ((Nat.add_le_add_right hHB_hmax _).trans htot)
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  refine ⟨hFB, hHB, fun g₀ => ?_, fun g₀ => ?_⟩
  · refine le_trans ?_ hBound
    clear hWin hW hfit hw2 htot hHB_hmax hHB hFB hQM hTS hBound
    cases g₀ <;> dsimp only [fsAnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega
  · refine le_trans ?_ hBound
    clear hWin hW hfit hw2 htot hHB_hmax hHB hFB hQM hTS hBound
    cases g₀ <;> dsimp only [fig8AnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega

theorem outerDF_hWidth_consequences_tight {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    outerFB ℓ n ≤ 2 ^ 192 ∧ outerHB ℓ n ≤ 2 ^ 192 ∧
    (∀ g₀, fig8DFAnsCap ℓ q n g₀ ≤ 2 ^ 192) := by
  have hfit := outerDF_hWidth (qep := qep) hWin hℓ hW
  have hw2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have htot : Hmax (outerHB ℓ n) (outerDFDelta ℓ n q) q + outerDFTS ℓ n q ≤ 2 ^ 192 :=
    (Nat.lt_of_lt_of_le hfit hw2).le
  have hD : outerDFDelta ℓ n q ≤ (q + 2) * outerDFDelta ℓ n q :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hHD : outerHB ℓ n + outerDFDelta ℓ n q ≤ 2 ^ 192 := by
    unfold Hmax at htot; omega
  have hDl : 4096 * ℓ + 35 * (2 ^ 40 * (q + 2)) ≤ outerDFDelta ℓ n q := by
    dsimp only [outerDFDelta, outerDFTD, outerPhaseCostCap]; omega
  have hHB : outerHB ℓ n ≤ 2 ^ 192 := le_trans (Nat.le_add_right _ _) hHD
  refine ⟨le_trans (by dsimp only [outerHB]; omega) hHB, hHB, fun g₀ => ?_⟩
  have hBound : sessQueryMaxF8 ℓ n + (4096 * ℓ + 35 * (2 ^ 40 * (q + 2))) ≤ 2 ^ 192 := by
    have h1 : sessQueryMaxF8 ℓ n ≤ outerHB ℓ n := by dsimp only [outerHB, outerFB]; omega
    exact (Nat.add_le_add h1 hDl).trans hHD
  refine le_trans ?_ hBound
  clear hWin hW hfit hw2 htot hD hHD hDl hHB hBound
  cases g₀ <;> dsimp only [fig8DFAnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega

theorem ckaQC_caps_tight {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  let capAt (g : (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt)).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  let capFor (g : (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt)).Tag) : ℕ :=
    match g with | .inr (.inr _) => ckaPrngAnsCap | _ => capAt g
  have hcapAt : ∀ g, capAt g ≤ 2 ^ 192 := by
    intro g; dsimp only [capAt]
    cases sessOpOfBaseTag g with | none => exact Nat.zero_le _ | some o => exact sessOpAnsCap_le_192 hℓ o
  have hcapFor : ∀ g, capFor g ≤ 2 ^ 192 := by
    intro g; rcases g with g₁ | (g₂ | _)
    · exact hcapAt (.inl g₁)
    · exact hcapAt (.inr (.inl g₂))
    · change 2048 ≤ 2 ^ 192; norm_num
  have hEq : ∀ g,
      (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0).gQ g =
        (ckaSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g)).gQ g ∧
      (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0).lQ g =
        (ckaSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g)).lQ g ∧
      (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0).rQ g =
        (ckaSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g)).rQ g := by
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
    · exact nomatch hh
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · cases o <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, ⟨fun g => ?_⟩⟩
  · obtain ⟨hg, hl, hr⟩ := hEq g
    have hBase := (ckaSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN (hcapFor g)).primW g
    dsimp only [reSampQC] at hBase ⊢; rw [hg, hl, hr]; exact hBase
  · obtain ⟨_, hl, _⟩ := hEq g
    have hBase := (ckaSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) hw0 le_rfl).len_le g
    dsimp only [reSampQC, clampQueryCode] at hBase ⊢; rw [hl]; exact hBase
  · obtain ⟨_, _, hr⟩ := hEq g
    have hBase := (ckaSessQueryCode_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) hw0 (by decide : 3 ≤ 32)).req_le g
    dsimp only [reSampQC] at hBase ⊢; rw [hr]; exact hBase

theorem ckaOpCapQC_caps_tight {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
        ckaPrngAnsCap) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  let capAt (g : (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt)).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  let capFor (g : (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt)).Tag) : ℕ :=
    match g with | .inr (.inr _) => ckaPrngAnsCap | _ => capAt g
  have hcapAt : ∀ g, capAt g ≤ 2 ^ 192 := by
    intro g; dsimp only [capAt]
    cases sessOpOfBaseTag g with | none => exact Nat.zero_le _ | some o => exact sessOpAnsCap_le_192 hℓ o
  have hcapFor : ∀ g, capFor g ≤ 2 ^ 192 := by
    intro g; rcases g with g₁ | (g₂ | _)
    · exact hcapAt (.inl g₁)
    · exact hcapAt (.inr (.inl g₂))
    · change 2048 ≤ 2 ^ 192; norm_num
  have hEq : ∀ g,
      (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap).gQ g =
        (ckaSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g)).gQ g ∧
      (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap).lQ g =
        (ckaSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g)).lQ g ∧
      (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap).rQ g =
        (ckaSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g)).rQ g := by
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
    · exact nomatch hh
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · cases o <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, ⟨fun g => ?_⟩⟩
  · obtain ⟨hg, hl, hr⟩ := hEq g
    have hBase := (ckaSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN (hcapFor g)).primW g
    dsimp only [reSampQC] at hBase ⊢; rw [hg, hl, hr]; exact hBase
  · obtain ⟨_, hl, _⟩ := hEq g
    have hBase := (ckaSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) hw0 le_rfl).len_le g
    dsimp only [reSampQC, clampQueryCode] at hBase ⊢; rw [hl]; exact hBase
  · obtain ⟨_, _, hr⟩ := hEq g
    have hBase := (ckaSessQueryCode_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) hw0 (by decide : 3 ≤ 32)).req_le g
    dsimp only [reSampQC] at hBase ⊢; rw [hr]; exact hBase

theorem prngQC_caps_tight {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  let capAt (g : (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt)).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  let capFor (g : (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt)).Tag) : ℕ :=
    match g with | .inr (.inr _) => ckaPrngAnsCap | _ => capAt g
  have hcapAt : ∀ g, capAt g ≤ 2 ^ 192 := by
    intro g; dsimp only [capAt]
    cases sessOpOfBaseTag g with | none => exact Nat.zero_le _ | some o => exact sessOpAnsCap_le_192 hℓ o
  have hcapFor : ∀ g, capFor g ≤ 2 ^ 192 := by
    intro g; rcases g with g₁ | (g₂ | _)
    · exact hcapAt (.inl g₁)
    · exact hcapAt (.inr (.inl g₂))
    · change 2048 ≤ 2 ^ 192; norm_num
  have hEq : ∀ g,
      (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0).gQ g =
        (prngSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g)).gQ g ∧
      (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0).lQ g =
        (prngSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g)).lQ g ∧
      (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0).rQ g =
        (prngSessQueryCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capFor g)).rQ g := by
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
    · exact nomatch hh
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · cases o <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, ⟨fun g => ?_⟩⟩
  · obtain ⟨hg, hl, hr⟩ := hEq g
    have hBase := (prngSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN (hcapFor g)).primW g
    dsimp only [reSampQC] at hBase ⊢; rw [hg, hl, hr]; exact hBase
  · obtain ⟨_, hl, _⟩ := hEq g
    have hBase := (prngSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) hw0 le_rfl).len_le g
    dsimp only [reSampQC, clampQueryCode] at hBase ⊢; rw [hl]; exact hBase
  · obtain ⟨_, _, hr⟩ := hEq g
    have hBase := (prngSessQueryCode_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) hw0 (by decide : 3 ≤ 32)).req_le g
    dsimp only [reSampQC] at hBase ⊢; rw [hr]; exact hBase

theorem fsQC_caps_tight {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  have hfsCap : fsCapNat ≤ 2 ^ 192 := by dsimp only [fsCapNat]; norm_num
  obtain ⟨_, _, hfsAns, _⟩ := fig8_hWidth_consequences_tight hWin hℓ hW
  let capAt (g : (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  have hcapAt : ∀ g, capAt g ≤ 2 ^ 192 := by
    intro g; dsimp only [capAt]
    cases sessOpOfBaseTag g with | none => exact Nat.zero_le _ | some o => exact sessOpAnsCap_le_192 hℓ o
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, ⟨fun g => ?_⟩⟩
  · exact (fsSessQueryCode_tight_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN (hcapAt g) hfsAns hfsCap).primW g
  · exact (fsSessQueryCode_tight_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (capPrim := capAt g) (capTag := fsAnsCap ℓ q n)
      (capNat := fsCapNat) hw0 le_rfl).len_le g
  · exact (fsSessQueryCode_tight_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (capPrim := capAt g) (capTag := fsAnsCap ℓ q n)
      (capNat := fsCapNat) hw0 (by decide : 3 ≤ 32)).req_le g

theorem fig8QC_caps_tight {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  have hf8Cap : fig8CapNat ≤ 2 ^ 192 := by dsimp only [fig8CapNat]; norm_num
  obtain ⟨_, _, _, hf8Ans⟩ := fig8_hWidth_consequences_tight hWin hℓ hW
  let capAt (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt)).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  have hcapAt : ∀ g, capAt g ≤ 2 ^ 192 := by
    intro g; dsimp only [capAt]
    cases sessOpOfBaseTag g with | none => exact Nat.zero_le _ | some o => exact sessOpAnsCap_le_192 hℓ o
  have hEq : ∀ g,
      (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q).gQ g =
        (f8SessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capAt g) (fig8AnsCap ℓ q n) fig8CapNat).gQ g ∧
      (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q).lQ g =
        (f8SessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capAt g) (fig8AnsCap ℓ q n) fig8CapNat).lQ g ∧
      (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q).rQ g =
        (f8SessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (capAt g) (fig8AnsCap ℓ q n) fig8CapNat).rQ g := by
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
    · exact nomatch hh
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · cases o <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, ⟨fun g => ?_⟩⟩
  · obtain ⟨hg, hl, hr⟩ := hEq g
    have hBase := (f8SessQueryCode_tight_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN (hcapAt g) hf8Ans hf8Cap).primW g
    dsimp only [reSampQC] at hBase ⊢; rw [hg, hl, hr]; exact hBase
  · obtain ⟨_, hl, _⟩ := hEq g
    have hBase := (f8SessQueryCode_tight_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (capPrim := capAt g) (capTag := fig8AnsCap ℓ q n)
      (capNat := fig8CapNat) hw0 le_rfl).len_le g
    dsimp only [reSampQC, clampQueryCode] at hBase ⊢; rw [hl]; exact hBase
  · obtain ⟨_, _, hr⟩ := hEq g
    have hBase := (f8SessQueryCode_tight_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (capPrim := capAt g) (capTag := fig8AnsCap ℓ q n)
      (capNat := fig8CapNat) hw0 le_rfl).req_le g
    dsimp only [reSampQC] at hBase ⊢; rw [hr]; exact hBase

open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (dfChalQC) in
private theorem dfChalQC_tight_fields {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (capTag : ReductionDsl.SMTagDF → ℕ) (capNat : ℕ)
    (g₀ : ReductionDsl.SMTagDF) :
    (Computational.Proofs.WordRAM.Session.SessOpAnsCap.dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0
        capTag capNat).gQ g₀ =
        (dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 (capTag g₀) capNat).gQ g₀ ∧
      (Computational.Proofs.WordRAM.Session.SessOpAnsCap.dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0
        capTag capNat).lQ g₀ =
        (dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 (capTag g₀) capNat).lQ g₀ ∧
      (Computational.Proofs.WordRAM.Session.SessOpAnsCap.dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0
        capTag capNat).rQ g₀ =
        (dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 (capTag g₀) capNat).rQ g₀ := by
  cases g₀ <;> exact ⟨rfl, rfl, rfl⟩

open Computational.Proofs.WordRAM.Session.SessOpAnsCap (mkSessQueryCodeOfChal_opCap) in
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeOfChal_cap) in
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkSessQueryCodeOfChal) in
theorem dfQC_caps_tight {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
        (fig8DFAnsCap ℓ q n) fig8CapNat) := by
  let hw0 := pos_of_ramWordWindow hWin
  have hwN : w ≤ 2 ^ 192 := hWin.2.trans (by norm_num)
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 := hPt.trans h512
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  have hℓN : 8 * ℓ ≤ 2 ^ 192 := by omega
  have hf8Cap : fig8CapNat ≤ 2 ^ 192 := by dsimp only [fig8CapNat]; norm_num
  obtain ⟨_, _, hdfAns⟩ := outerDF_hWidth_consequences_tight (qep := qep) hWin hℓ hW
  let capAt (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  let capFor (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)).Tag) : ℕ :=
    match g with | .inr (.inr g₀) => fig8DFAnsCap ℓ q n g₀ | _ => capAt g
  have hcapAt : ∀ g, capAt g ≤ 2 ^ 192 := by
    intro g; dsimp only [capAt]
    cases sessOpOfBaseTag g with | none => exact Nat.zero_le _ | some o => exact sessOpAnsCap_le_192 hℓ o
  have hcapFor : ∀ g, capFor g ≤ 2 ^ 192 := by
    intro g; rcases g with g₁ | (g₂ | g₀)
    · exact hcapAt (.inl g₁)
    · exact hcapAt (.inr (.inl g₂))
    · exact hdfAns g₀
  have hEq : ∀ g,
      (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n)
          fig8CapNat).gQ g =
        (dfSessQueryCode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (capFor g) fig8CapNat).gQ g ∧
      (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n)
          fig8CapNat).lQ g =
        (dfSessQueryCode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (capFor g) fig8CapNat).lQ g ∧
      (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n)
          fig8CapNat).rQ g =
        (dfSessQueryCode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (capFor g) fig8CapNat).rQ g := by
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
    · exact nomatch hh
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · cases o <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact nomatch hh
      · exact ⟨rfl, rfl, rfl⟩
    · have hc := dfChalQC_tight_fields (ℓ := ℓ) (Pt := Pt) hw0 (fig8DFAnsCap ℓ q n)
        fig8CapNat g₀
      dsimp only [dfSessQueryCode_opCap, mkSessQueryCodeOfChal_opCap, mkSessQueryCodeOfChal_cap,
        dfSessQueryCode, mkSessQueryCodeOfChal]
      exact hc
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, dfSessQueryCode_opCap_queryR hw0 le_rfl _ _⟩
  · obtain ⟨hg, hl, hr⟩ := hEq g
    have hBase := (dfSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN (hcapFor g) hf8Cap).primW g
    dsimp only [reSampQC] at hBase ⊢; rw [hg, hl, hr]; exact hBase
  · obtain ⟨_, hl, _⟩ := hEq g
    have hBase := (dfSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (cap := capFor g) (capNat := fig8CapNat)
      hw0 le_rfl).len_le g
    dsimp only [reSampQC, clampQueryCode] at hBase ⊢; rw [hl]; exact hBase

end CodecAndQCCaps

/-! ## §3. Generic Tight Closers (`compileDynFig8Red_tight`, `compileDynOuterDFRed_tight`) -/

section GenericClosers

private theorem tightCompLen_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (opL : O.Op → ℕ) (sL : ℕ) (qL : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      tightCompLen (I := reSampI I f) opL sL qL (reSampC f c) =
        tightCompLen (I := I) opL sL qL c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [reSampC, tightCompLen]
      rw [tightCompLen_reSampC_eq f opL sL qL c, tightCompLen_reSampC_eq f opL sL qL k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [reSampC, tightCompLen]; rw [tightCompLen_reSampC_eq f opL sL qL b]

private theorem compOpW_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (opW : O.Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compOpW opW (reSampC f c) = compOpW opW c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [reSampC, compOpW]
      rw [compOpW_reSampC_eq f opW c, compOpW_reSampC_eq f opW k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [reSampC, compOpW]; rw [compOpW_reSampC_eq f opW b]

private theorem compLitW_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compLitW (reSampC f c) = compLitW c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [reSampC, compLitW]; rw [compLitW_reSampC_eq f c, compLitW_reSampC_eq f k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [reSampC, compLitW]; rw [compLitW_reSampC_eq f b]

private theorem tightCompLen_dropSamplePtC_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (opL : O.Op → ℕ) (sL : ℕ) (qL : J.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      tightCompLen opL sL (I := withBaseSmp J) qL (dropSamplePtC c h) =
        tightCompLen opL sL (I := withAtomicSmp J) qL c
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample s _, h => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      dsimp only [dropSamplePtC, tightCompLen]
      rw [tightCompLen_dropSamplePtC_eq opL sL qL c (Bool.and_eq_true_iff.mp h).1,
        tightCompLen_dropSamplePtC_eq opL sL qL k (Bool.and_eq_true_iff.mp h).2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      dsimp only [dropSamplePtC, tightCompLen]; rw [tightCompLen_dropSamplePtC_eq opL sL qL b h]

private theorem compOpW_dropSamplePtC_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (opW : O.Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      compOpW opW (dropSamplePtC c h) = compOpW opW c
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample s _, h => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      dsimp only [dropSamplePtC, compOpW]
      rw [compOpW_dropSamplePtC_eq opW c (Bool.and_eq_true_iff.mp h).1,
        compOpW_dropSamplePtC_eq opW k (Bool.and_eq_true_iff.mp h).2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      dsimp only [dropSamplePtC, compOpW]; rw [compOpW_dropSamplePtC_eq opW b h]

/-- **Generic tight static cap for `compileDynFig8Red`** (`cP = 4300`, separate `Lcap`, `WopCap`,
`litCap` budgets; discharges `compReq` automatically from `Lcap`). -/
theorem compileDynFig8Red_tight {ℓ w n_red qep q Lcap WopCap litCap capB capL : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (chalLen : I.Tag → ℕ) (hChalPos : ∀ g, 1 ≤ chalLen g)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (xS : ℕ)
    (hSmall : RedOps (fun o => fig8SmallHmacOpB o = true) R₀)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc)
    (hQLBy : QueryLBy
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
      (sessBaseTagLenSharp chalLen)
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        (clampQueryCode sessSmallTag qc)))
    (hL :
      let RS := fig8ToSessOps K decT R₀
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.init +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.handle +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.finish ≤ Lcap)
    (hWop :
      let RS := fig8ToSessOps K decT R₀
      compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
        compOpW (sessOpWTight ℓ) RS.finish ≤ WopCap)
    (hLit :
      let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
      compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ litCap)
    (hLN : Lcap ≤ 10 ^ 10)
    (hCapL : 3 * 4301 + Lcap ≤ capL)
    (hCapB : 1206 + 434 * (3 * 4301 + Lcap) + (litCap + WopCap) ≤ capB) :
    Red1StaticCap capB capL
      (compileDynFig8Red C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n_red q qc R₀
        xS) := by
  let hw0 := pos_of_ramWordWindow hWin
  let N : ℕ := 2 ^ 192
  have hw64 : 64 ≤ w := hWin.1
  have hwN : w ≤ N := hWin.2.trans (by dsimp only [N]; norm_num)
  have hN15 : 15 ≤ N := by dsimp only [N]; norm_num
  have hN193 : N ≤ 2 ^ 193 := by dsimp only [N]; norm_num
  have hN512 : 512 ≤ N := by dsimp only [N]; norm_num
  have hPtN : ptBitsOf Pt ≤ N := hPt.trans hN512
  have hℓN : 8 * ℓ ≤ N := by
    have : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
    dsimp only [N]; omega
  have hcap : wordCap w ≤ N := by
    dsimp only [wordCap, N]
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2
    omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let RS := fig8ToSessOps K decT R₀
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I RS
  let R_re := reSampR f RL
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let qcC := clampQueryCode sessSmallTag qc
  let EC_c := reSampEC f (sessBaseExtCodeC w hw0 qcC)
  let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0
    (fig8StepTD ℓ w n_red) (fig8StepTS ℓ w n_red q)
  let rc := nativeRC E_sess EC_re R_re cc
    (dynFig8FB ℓ n_red) (dynFig8HB ℓ n_red) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF
  have hSm := reSamp_liftFig8_queriesIn_small f hSmall
  have hTeq : compileDynFig8Red C K Dh encPt encT decT lam I w hw0 n_red q qc R₀ xS =
      compileRedB 35 w E_sess EC_c R_re rc := by
    dsimp only [compileDynFig8Red, compileFig8Adv, compileSessAdv, mkDynFig8RedParams,
      mkSessRedParams]
    rw [← nativeRC_reSampR f E_sess (sessBaseExtCodeC w hw0 qc) RL cc
      (dynFig8FB ℓ n_red) (dynFig8HB ℓ n_red) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF]
    rw [← compileRedB_reSampR f 35 w E_sess (sessBaseExtCodeC w hw0 qc) RL rc]
    exact compileRedB_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re rc hSm
  rw [hTeq]
  have hEopL := sessPureExtCode_extOpLen (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hw64
  have hEW := sessPureExtCode_extWOp_tight (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hw64
    hN15 hwN
  have hECW : ExtWC N EC_c := by
    dsimp only [EC_c]
    rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtWC _ _ concreteCompMapCfmCode (by omega)
      (sessBaseSampCode_W hw0 (by omega) hcap hN512)
      (clampQueryCode_queryW sessSmallTag _ hQC.qW)
      (concreteCompMapCfmCode_W (by omega))
  have hECLBy : ExtCodeCLBy (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      75 (sessBaseTagLenSharp chalLen) EC_c := by
    dsimp only [EC_c]
    rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtCodeC_extCodeCLBy _ _
      (sessBaseSampCode_L (by omega) (by decide : 75 ≤ 75)) hQLBy
  have hLenPhase : ∀ {Γ t} (c : Comp _ (withAtomicSmp I) Γ t) (hno : _),
      tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen)
          (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) hno)) ≤
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) c := by
    intro Γ t c hno
    refine le_of_eq_of_le
      ((tightCompLen_reSampC_eq f sessOpLenTight 75 (sessBaseTagLenSharp chalLen) _).trans
        (tightCompLen_dropSamplePtC_eq (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) _ hno))
      (tightCompLen_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) sessOpLenTight 75
        (sessBaseTagLenSharp chalLen) (sessTbl_postLen6 _ sessOpLenTight) c)
  have hTI : tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R_re.init ≤
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.init := hLenPhase RS.init _
  have hTH : tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R_re.handle ≤
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.handle := hLenPhase RS.handle _
  have hTF : tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R_re.finish ≤
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.finish := hLenPhase RS.finish _
  have hCL_I : compLen E_sess EC_c R_re.init ≤
      tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R_re.init :=
    compLen_le_tightCompLen hEopL hECLBy R_re.init
  have hCL_H : compLen E_sess EC_c R_re.handle ≤
      tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R_re.handle :=
    compLen_le_tightCompLen hEopL hECLBy R_re.handle
  have hCL_F : compLen E_sess EC_c R_re.finish ≤
      tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R_re.finish :=
    compLen_le_tightCompLen hEopL hECLBy R_re.finish
  have hLenI_eq : compLen E_sess EC_re R_re.init = compLen E_sess EC_c R_re.init :=
    (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.init hSm.init).1
  have hLenH_eq : compLen E_sess EC_re R_re.handle = compLen E_sess EC_c R_re.handle :=
    (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.handle hSm.handle).1
  have hLenF_eq : compLen E_sess EC_re R_re.finish = compLen E_sess EC_c R_re.finish :=
    (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.finish hSm.finish).1
  have hWopPhase : ∀ {Γ t} (c : Comp _ (withAtomicSmp I) Γ t) (hno : _),
      compOpW (sessOpWTight ℓ)
          (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) hno)) ≤
        compOpW (sessOpWTight ℓ) c := by
    intro Γ t c hno
    refine le_of_eq_of_le
      ((compOpW_reSampC_eq f (sessOpWTight ℓ) _).trans
        (compOpW_dropSamplePtC_eq (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessOpWTight ℓ) _ hno))
      (compOpW_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (sessOpWTight ℓ)
        (sessTbl_postOpW0 _ (sessOpWTight ℓ)) c)
  have hWI : compOpW (sessOpWTight ℓ) R_re.init ≤ compOpW (sessOpWTight ℓ) RS.init := hWopPhase RS.init _
  have hWH : compOpW (sessOpWTight ℓ) R_re.handle ≤ compOpW (sessOpWTight ℓ) RS.handle := hWopPhase RS.handle _
  have hWF : compOpW (sessOpWTight ℓ) R_re.finish ≤ compOpW (sessOpWTight ℓ) RS.finish := hWopPhase RS.finish _
  dsimp only [RS] at hTI hTH hTF hWI hWH hWF
  have hLitRe : compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ litCap := by
    dsimp only [R_re, reSampR]
    rw [compLitW_reSampC_eq, compLitW_reSampC_eq, compLitW_reSampC_eq]
    exact hLit
  have hTagPos := sessBaseTagLenSharp_pos (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) chalLen hChalPos
  have hNodesI : compNodes R_re.init ≤ 2 * Lcap := by
    have h1 := compNodes_le_two_tightCompLen
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (sL := 75) (qL := sessBaseTagLenSharp chalLen)
      (by omega) hTagPos R_re.init (compOps_reSampC f _ (compOps_dropSamplePtC _ _
        (compOps_liftC_sessTbl _ _ _ _ C K Dh encPt encT decT lam RS.init)))
    omega
  have hNodesH : compNodes R_re.handle ≤ 2 * Lcap := by
    have h1 := compNodes_le_two_tightCompLen
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (sL := 75) (qL := sessBaseTagLenSharp chalLen)
      (by omega) hTagPos R_re.handle (compOps_reSampC f _ (compOps_dropSamplePtC _ _
        (compOps_liftC_sessTbl _ _ _ _ C K Dh encPt encT decT lam RS.handle)))
    omega
  have hNodesF : compNodes R_re.finish ≤ 2 * Lcap := by
    have h1 := compNodes_le_two_tightCompLen
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (sL := 75) (qL := sessBaseTagLenSharp chalLen)
      (by omega) hTagPos R_re.finish (compOps_reSampC f _ (compOps_dropSamplePtC _ _
        (compOps_liftC_sessTbl _ _ _ _ C K Dh encPt encT decT lam RS.finish)))
    omega
  have hReqI : compReq E_sess EC_c R_re.init ≤ 32 * (2 * Lcap) := by
    rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.init]
    exact (sess_compReq_le_nodes hw64 (by decide : 7 ≤ 32) qc hQC.qR R_re.init).trans
      (Nat.mul_le_mul_left 32 hNodesI)
  have hReqH : compReq E_sess EC_c R_re.handle ≤ 32 * (2 * Lcap) := by
    rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.handle]
    exact (sess_compReq_le_nodes hw64 (by decide : 7 ≤ 32) qc hQC.qR R_re.handle).trans
      (Nat.mul_le_mul_left 32 hNodesH)
  have hReqF : compReq E_sess EC_c R_re.finish ≤ 32 * (2 * Lcap) := by
    rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.finish]
    exact (sess_compReq_le_nodes hw64 (by decide : 7 ≤ 32) qc hQC.qR R_re.finish).trans
      (Nat.mul_le_mul_left 32 hNodesF)
  obtain ⟨hFB, hHB, _, _⟩ := fig8_hWidth_consequences_tight hWin hℓ hW
  have hDesLe : ∀ t, cc.desLen t ≤ 2200 := fun t =>
    dynFig8SmCodecCode_desLen_le' (ℓ := ℓ) (Pt := Pt)
      (tD := fig8StepTD ℓ w n_red) (tS := fig8StepTS ℓ w n_red q) hw0 t
  have hSerLe : ∀ t, cc.serLen t ≤ 2000 := fun t =>
    fig8SmSerLen_le (ℓ := ℓ) (Pt := Pt) (w := w) t
  have hBigN : 1 + 2200 + 5 + 10 ^ 10 + 7 + 2 + 2000 ≤ N := by dsimp only [N]; norm_num
  have hReqN : 4 + 32 * (2 * 10 ^ 10) ≤ N := by dsimp only [N]; norm_num
  have hpcCaps := nativeRC_pcCaps (cP := 4300)
    (dst := dynFig8Dst) (xI := dynFig8XI ℓ q) (xS := xS) (xF := dynFig8XF)
    hN15 E_sess EC_re R_re cc
    (dynFig8SmCodecCode_small' hw0 hwN hN512 hPtN hℓN)
    hFB hHB (by change 4 ≤ 2 ^ 192; norm_num)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; linarith)
    (by have := hDesLe (fig8SmCodec ℓ Pt).Q; have := hSerLe (fig8SmCodec ℓ Pt).R; linarith)
    (by have := hDesLe .bool; have := hSerLe .bool; linarith)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; rw [hLenI_eq]; omega)
    (by have := hDesLe (fig8SmCodec ℓ Pt).Q; have := hSerLe (fig8SmCodec ℓ Pt).R; rw [hLenH_eq]; omega)
    (by have := hDesLe .bool; have := hSerLe .bool; rw [hLenF_eq]; omega)
  exact compileRedB_tight_cap (N := N) (cP := 4300) (Lbody := Lcap) (Wtot := litCap + WopCap)
    E_sess EC_c R_re rc hN15 hN193 hwN hEW hECW hpcCaps
    ⟨by change 4 + compReq E_sess EC_c R_re.init ≤ N; omega,
     by change 4 + compReq E_sess EC_c R_re.handle ≤ N; omega,
     by change 4 + compReq E_sess EC_c R_re.finish ≤ N; omega⟩
    (by omega) (by omega) (by dsimp only [N]; omega) hCapL hCapB

/-- **Generic tight static cap for `compileDynOuterDFRed`** (`cP = 5700`, separate `Lcap`,
`WopCap`, `litCap` budgets; discharges `compReq` automatically from `Lcap`). -/
theorem compileDynOuterDFRed_tight {ℓ w n_red qep q Lcap WopCap litCap capB capL : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (chalLen : I.Tag → ℕ) (hChalPos : ∀ g, 1 ≤ chalLen g)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hSmall : RedOps (fun o => fig8SmallHmacOpB o = true) R₀)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc)
    (hQLBy : QueryLBy
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
      (sessBaseTagLenSharp chalLen)
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        (clampQueryCode sessSmallTag qc)))
    (hL :
      let RS := fig8ToSessOps K decT R₀
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.init +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.handle +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.finish ≤ Lcap)
    (hWop :
      let RS := fig8ToSessOps K decT R₀
      compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
        compOpW (sessOpWTight ℓ) RS.finish ≤ WopCap)
    (hLit :
      let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
      compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ litCap)
    (hLN : Lcap ≤ 10 ^ 10)
    (hCapL : 3 * 5701 + Lcap ≤ capL)
    (hCapB : 1206 + 434 * (3 * 5701 + Lcap) + (litCap + WopCap) ≤ capB) :
    Red1StaticCap capB capL
      (compileDynOuterDFRed C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n_red q qc
        R₀) := by
  let hw0 := pos_of_ramWordWindow hWin
  let N : ℕ := 2 ^ 192
  have hw64 : 64 ≤ w := hWin.1
  have hwN : w ≤ N := hWin.2.trans (by dsimp only [N]; norm_num)
  have hN15 : 15 ≤ N := by dsimp only [N]; norm_num
  have hN193 : N ≤ 2 ^ 193 := by dsimp only [N]; norm_num
  have hN512 : 512 ≤ N := by dsimp only [N]; norm_num
  have hPtN : ptBitsOf Pt ≤ N := hPt.trans hN512
  have hℓN : 8 * ℓ ≤ N := by
    have : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
    dsimp only [N]; omega
  have hcap : wordCap w ≤ N := by
    dsimp only [wordCap, N]
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2
    omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let RS := fig8ToSessOps K decT R₀
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I RS
  let R_re := reSampR f RL
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let qcC := clampQueryCode sessSmallTag qc
  let EC_c := reSampEC f (sessBaseExtCodeC w hw0 qcC)
  let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0
    (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q)
  let rc := nativeRC E_sess EC_re R_re cc
    (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF
  have hSm := reSamp_liftFig8_queriesIn_small f hSmall
  have hTeq : compileDynOuterDFRed C K Dh encPt encT decT lam I w hw0 n_red q qc R₀ =
      compileRedB 35 w E_sess EC_c R_re rc := by
    dsimp only [compileDynOuterDFRed, compileFig8Adv, compileSessAdv, mkDynOuterDFRedParams,
      mkSessRedParams]
    rw [← nativeRC_reSampR f E_sess (sessBaseExtCodeC w hw0 qc) RL cc
      (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF]
    rw [← compileRedB_reSampR f 35 w E_sess (sessBaseExtCodeC w hw0 qc) RL rc]
    exact compileRedB_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re rc hSm
  rw [hTeq]
  have hEopL := sessPureExtCode_extOpLen (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hw64
  have hEW := sessPureExtCode_extWOp_tight (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hw64
    hN15 hwN
  have hECW : ExtWC N EC_c := by
    dsimp only [EC_c]
    rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtWC _ _ concreteCompMapCfmCode (by omega)
      (sessBaseSampCode_W hw0 (by omega) hcap hN512)
      (clampQueryCode_queryW sessSmallTag _ hQC.qW)
      (concreteCompMapCfmCode_W (by omega))
  have hECLBy : ExtCodeCLBy (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      75 (sessBaseTagLenSharp chalLen) EC_c := by
    dsimp only [EC_c]
    rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtCodeC_extCodeCLBy _ _
      (sessBaseSampCode_L (by omega) (by decide : 75 ≤ 75)) hQLBy
  have hLenPhase : ∀ {Γ t} (c : Comp _ (withAtomicSmp I) Γ t) (hno : _),
      tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen)
          (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) hno)) ≤
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) c := by
    intro Γ t c hno
    refine le_of_eq_of_le
      ((tightCompLen_reSampC_eq f sessOpLenTight 75 (sessBaseTagLenSharp chalLen) _).trans
        (tightCompLen_dropSamplePtC_eq (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) _ hno))
      (tightCompLen_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) sessOpLenTight 75
        (sessBaseTagLenSharp chalLen) (sessTbl_postLen6 _ sessOpLenTight) c)
  have hTI : tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R_re.init ≤
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.init := hLenPhase RS.init _
  have hTH : tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R_re.handle ≤
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.handle := hLenPhase RS.handle _
  have hTF : tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R_re.finish ≤
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.finish := hLenPhase RS.finish _
  have hCL_I : compLen E_sess EC_c R_re.init ≤
      tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R_re.init :=
    compLen_le_tightCompLen hEopL hECLBy R_re.init
  have hCL_H : compLen E_sess EC_c R_re.handle ≤
      tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R_re.handle :=
    compLen_le_tightCompLen hEopL hECLBy R_re.handle
  have hCL_F : compLen E_sess EC_c R_re.finish ≤
      tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R_re.finish :=
    compLen_le_tightCompLen hEopL hECLBy R_re.finish
  have hLenI_eq : compLen E_sess EC_re R_re.init = compLen E_sess EC_c R_re.init :=
    (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.init hSm.init).1
  have hLenH_eq : compLen E_sess EC_re R_re.handle = compLen E_sess EC_c R_re.handle :=
    (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.handle hSm.handle).1
  have hLenF_eq : compLen E_sess EC_re R_re.finish = compLen E_sess EC_c R_re.finish :=
    (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.finish hSm.finish).1
  have hWopPhase : ∀ {Γ t} (c : Comp _ (withAtomicSmp I) Γ t) (hno : _),
      compOpW (sessOpWTight ℓ)
          (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) hno)) ≤
        compOpW (sessOpWTight ℓ) c := by
    intro Γ t c hno
    refine le_of_eq_of_le
      ((compOpW_reSampC_eq f (sessOpWTight ℓ) _).trans
        (compOpW_dropSamplePtC_eq (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessOpWTight ℓ) _ hno))
      (compOpW_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (sessOpWTight ℓ)
        (sessTbl_postOpW0 _ (sessOpWTight ℓ)) c)
  have hWI : compOpW (sessOpWTight ℓ) R_re.init ≤ compOpW (sessOpWTight ℓ) RS.init := hWopPhase RS.init _
  have hWH : compOpW (sessOpWTight ℓ) R_re.handle ≤ compOpW (sessOpWTight ℓ) RS.handle := hWopPhase RS.handle _
  have hWF : compOpW (sessOpWTight ℓ) R_re.finish ≤ compOpW (sessOpWTight ℓ) RS.finish := hWopPhase RS.finish _
  dsimp only [RS] at hTI hTH hTF hWI hWH hWF
  have hLitRe : compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ litCap := by
    dsimp only [R_re, reSampR]
    rw [compLitW_reSampC_eq, compLitW_reSampC_eq, compLitW_reSampC_eq]
    exact hLit
  have hTagPos := sessBaseTagLenSharp_pos (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) chalLen hChalPos
  have hNodesI : compNodes R_re.init ≤ 2 * Lcap := by
    have h1 := compNodes_le_two_tightCompLen
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (sL := 75) (qL := sessBaseTagLenSharp chalLen)
      (by omega) hTagPos R_re.init (compOps_reSampC f _ (compOps_dropSamplePtC _ _
        (compOps_liftC_sessTbl _ _ _ _ C K Dh encPt encT decT lam RS.init)))
    omega
  have hNodesH : compNodes R_re.handle ≤ 2 * Lcap := by
    have h1 := compNodes_le_two_tightCompLen
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (sL := 75) (qL := sessBaseTagLenSharp chalLen)
      (by omega) hTagPos R_re.handle (compOps_reSampC f _ (compOps_dropSamplePtC _ _
        (compOps_liftC_sessTbl _ _ _ _ C K Dh encPt encT decT lam RS.handle)))
    omega
  have hNodesF : compNodes R_re.finish ≤ 2 * Lcap := by
    have h1 := compNodes_le_two_tightCompLen
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (sL := 75) (qL := sessBaseTagLenSharp chalLen)
      (by omega) hTagPos R_re.finish (compOps_reSampC f _ (compOps_dropSamplePtC _ _
        (compOps_liftC_sessTbl _ _ _ _ C K Dh encPt encT decT lam RS.finish)))
    omega
  have hReqI : compReq E_sess EC_c R_re.init ≤ 32 * (2 * Lcap) := by
    rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.init]
    exact (sess_compReq_le_nodes hw64 (by decide : 7 ≤ 32) qc hQC.qR R_re.init).trans
      (Nat.mul_le_mul_left 32 hNodesI)
  have hReqH : compReq E_sess EC_c R_re.handle ≤ 32 * (2 * Lcap) := by
    rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.handle]
    exact (sess_compReq_le_nodes hw64 (by decide : 7 ≤ 32) qc hQC.qR R_re.handle).trans
      (Nat.mul_le_mul_left 32 hNodesH)
  have hReqF : compReq E_sess EC_c R_re.finish ≤ 32 * (2 * Lcap) := by
    rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.finish]
    exact (sess_compReq_le_nodes hw64 (by decide : 7 ≤ 32) qc hQC.qR R_re.finish).trans
      (Nat.mul_le_mul_left 32 hNodesF)
  obtain ⟨hFB, hHB, _⟩ := outerDF_hWidth_consequences_tight (qep := qep) hWin hℓ hW
  have hDesLe : ∀ t, cc.desLen t ≤ 3600 := fun t =>
    dynFig8SmDFCodecCode_desLen_le' (ℓ := ℓ) (Pt := Pt)
      (tD := outerDFTD ℓ n_red) (tS := outerDFTS ℓ n_red q) hw0 t
  have hSerLe : ∀ t, cc.serLen t ≤ 2000 := fun t =>
    fig8SmSerLen_le (ℓ := ℓ) (Pt := Pt) (w := w) t
  have hBigN : 1 + 3600 + 5 + 10 ^ 10 + 7 + 2 + 2000 ≤ N := by dsimp only [N]; norm_num
  have hReqN : 4 + 32 * (2 * 10 ^ 10) ≤ N := by dsimp only [N]; norm_num
  have hpcCaps := nativeRC_pcCaps (cP := 5700)
    (dst := outerDst) (xI := outerDFXI ℓ q) (xS := outerDFXS ℓ n_red q) (xF := outerDFXF)
    hN15 E_sess EC_re R_re cc
    (dynFig8SmDFCodecCode_small' hw0 hwN hN512 hPtN hℓN)
    hFB hHB (by change 4 ≤ 2 ^ 192; norm_num)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; linarith)
    (by have := hDesLe (fig8SmCodecDF ℓ Pt).Q; have := hSerLe (fig8SmCodecDF ℓ Pt).R; linarith)
    (by have := hDesLe .bool; have := hSerLe .bool; linarith)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; rw [hLenI_eq]; omega)
    (by have := hDesLe (fig8SmCodecDF ℓ Pt).Q; have := hSerLe (fig8SmCodecDF ℓ Pt).R; rw [hLenH_eq]; omega)
    (by have := hDesLe .bool; have := hSerLe .bool; rw [hLenF_eq]; omega)
  exact compileRedB_tight_cap (N := N) (cP := 5700) (Lbody := Lcap) (Wtot := litCap + WopCap)
    E_sess EC_c R_re rc hN15 hN193 hwN hEW hECW hpcCaps
    ⟨by change 4 + compReq E_sess EC_c R_re.init ≤ N; omega,
     by change 4 + compReq E_sess EC_c R_re.handle ≤ N; omega,
     by change 4 + compReq E_sess EC_c R_re.finish ≤ N; omega⟩
    (by omega) (by omega) (by dsimp only [N]; omega) hCapL hCapB

/-- Combined `M = 434 * L + Wop` wrapper for `compileDynFig8Red` (ideal for all single-session `M1`
reductions where `fig8CW` already bounds `434 * L + Wop ≤ 400M`). -/
theorem compileDynFig8Red_cw_tight {ℓ w n_red qep q M litCap capB capL : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (chalLen : I.Tag → ℕ) (hChalPos : ∀ g, 1 ≤ chalLen g)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (xS : ℕ)
    (hSmall : RedOps (fun o => fig8SmallHmacOpB o = true) R₀)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc)
    (hQLBy : QueryLBy
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
      (sessBaseTagLenSharp chalLen)
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        (clampQueryCode sessSmallTag qc)))
    (hM :
      let RS := fig8ToSessOps K decT R₀
      434 * (liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.init +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.handle +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.finish) +
        (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
          compOpW (sessOpWTight ℓ) RS.finish) ≤ M)
    (hLit :
      let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
      compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ litCap)
    (hMN : M ≤ 10 ^ 12)
    (hCapL : 3 * 4301 + M / 434 ≤ capL)
    (hCapB : 1206 + 434 * (3 * 4301) + M + litCap ≤ capB) :
    Red1StaticCap capB capL
      (compileDynFig8Red C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n_red q qc R₀
        xS) := by
  let RS := fig8ToSessOps K decT R₀
  let L := liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.init +
    liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.handle +
    liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.finish
  let Wop := compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
    compOpW (sessOpWTight ℓ) RS.finish
  have hM' : 434 * L + Wop ≤ M := hM
  exact compileDynFig8Red_tight (Lcap := L) (WopCap := Wop) (litCap := litCap)
    hWin hℓ hW hPt C K Dh encPt encT decT lam I qc chalLen hChalPos R₀ xS hSmall hQC hQLBy
    le_rfl le_rfl hLit (by omega) (by omega) (by omega)

/-- Combined `M = 434 * L + Wop` wrapper for `compileDynOuterDFRed`. -/
theorem compileDynOuterDFRed_cw_tight {ℓ w n_red qep q M litCap capB capL : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (chalLen : I.Tag → ℕ) (hChalPos : ∀ g, 1 ≤ chalLen g)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hSmall : RedOps (fun o => fig8SmallHmacOpB o = true) R₀)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc)
    (hQLBy : QueryLBy
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
      (sessBaseTagLenSharp chalLen)
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        (clampQueryCode sessSmallTag qc)))
    (hM :
      let RS := fig8ToSessOps K decT R₀
      434 * (liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.init +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.handle +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.finish) +
        (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
          compOpW (sessOpWTight ℓ) RS.finish) ≤ M)
    (hLit :
      let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
      compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ litCap)
    (hMN : M ≤ 10 ^ 12)
    (hCapL : 3 * 5701 + M / 434 ≤ capL)
    (hCapB : 1206 + 434 * (3 * 5701) + M + litCap ≤ capB) :
    Red1StaticCap capB capL
      (compileDynOuterDFRed C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n_red q qc
        R₀) := by
  let RS := fig8ToSessOps K decT R₀
  let L := liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.init +
    liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.handle +
    liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.finish
  let Wop := compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
    compOpW (sessOpWTight ℓ) RS.finish
  have hM' : 434 * L + Wop ≤ M := hM
  exact compileDynOuterDFRed_tight (Lcap := L) (WopCap := Wop) (litCap := litCap)
    hWin hℓ hW hPt C K Dh encPt encT decT lam I qc chalLen hChalPos R₀ hSmall hQC hQLBy
    le_rfl le_rfl hLit (by omega) (by omega) (by omega)

end GenericClosers

/-! ## §4. `compLitW` and `fig8CW` Transfers Across `dynFig8SingleRed` & `elimDynRed` -/

section Fig8Transfers

private theorem exprLitW_inlOpsE {S : Sig} {O₁ O₂ : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t), exprLitW (inlOpsE (O₂ := O₂) e) = exprLitW e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => exprLitW_inlOpsE a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      dsimp only [inlOpsE, exprLitW]; rw [exprLitW_inlOpsE a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [inlOpsE, exprLitW]; rw [exprLitW_inlOpsE a, exprLitW_inlOpsE b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [inlOpsE, exprLitW]
      rw [exprLitW_inlOpsE a, exprLitW_inlOpsE b, exprLitW_inlOpsE c]

private theorem compLitW_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t), compLitW (inlOpsC (O₂ := O₂) c) = compLitW c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprLitW_inlOpsE e
  | _, _, .bind c k => by dsimp only [inlOpsC, compLitW]; rw [compLitW_inlOpsC c, compLitW_inlOpsC k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [inlOpsC, compLitW]
      rw [exprLitW_inlOpsE b, compLitW_inlOpsC c, compLitW_inlOpsC d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [inlOpsC, compLitW]; rw [exprLitW_inlOpsE e, compLitW_inlOpsC b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [inlOpsC, compLitW]
      rw [exprLitW_inlOpsE l, compLitW_inlOpsC p, exprLitW_inlOpsE mk]
  | _, _, .foldM _ l z f => by
      dsimp only [inlOpsC, compLitW]
      rw [exprLitW_inlOpsE l, exprLitW_inlOpsE z, compLitW_inlOpsC f]

private theorem compLitW_dynPureAuxInit_le {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface (atomicSig ℓ Pt) T₂}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O₂ I₂ [.unit] t) :
    compLitW (dynPureAuxInit c) ≤ compLitW c := by
  cases c with
  | bind c₁ tail =>
      cases c₁ with
      | ret e₁ =>
          dsimp only [dynPureAuxInit]; unfold dynPureAuxBind; split
          · simp only [compLitW, exprLitW, Expr.v0, compLitW_renameM]; omega
          · simp only [compLitW, exprLitW, Expr.v0, compLitW_renameM]; omega
      | _ => simp only [dynPureAuxInit, compLitW, exprLitW, Expr.v0, compLitW_renameM]; omega
  | _ => simp only [dynPureAuxInit, compLitW, exprLitW, Expr.v0, compLitW_renameM]; omega

private theorem gRedBounded_litW_le {ℓ w n qep q qep' : ℕ}
    (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {R : CostedReduction O I G Cd rIn aIn aOut out} {wT : I.Tag → ℕ} {wS : I.smp.Samp → ℕ}
    {qOut : ℕ} (h : GRedBounded R wT wS q qOut (ratchetCostBudget q qep')) :
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 4 * fig8SrcNodes := by
  have hT := lt_two_pow_of_ramWidthOK hW
  have hr := ratchetCostBudget_le_sessionRAMTimeMax_of_le (ℓ := ℓ) (n := n) (q := q) hle
  have hb : bits (ratchetCostBudget q qep') ≤ 192 :=
    (bits_le_of_lt_two_pow (pos_of_ramWordWindow hWin) (by omega)).trans hWin.2
  have hs := h.2.1
  simp only [CostedReduction.size, reductionSizeBudget] at hs
  have hlI := compLitW_le_four_size R.init
  have hlH := compLitW_le_four_size R.handle
  have hlF := compLitW_le_four_size R.finish
  dsimp only [fig8SrcNodes]; omega

private theorem compLitW_dropSamplePtC_fig8 {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      compLitW (dropSamplePtC c h) = compLitW c
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample s _, h => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, .bind c k, h => by
      dsimp only [dropSamplePtC, compLitW]
      rw [compLitW_dropSamplePtC_fig8 c (Bool.and_eq_true_iff.mp h).1,
        compLitW_dropSamplePtC_fig8 k (Bool.and_eq_true_iff.mp h).2]
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      dsimp only [dropSamplePtC, compLitW]
      rw [compLitW_dropSamplePtC_fig8 c (Bool.and_eq_true_iff.mp h).1,
        compLitW_dropSamplePtC_fig8 d (Bool.and_eq_true_iff.mp h).2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h => by
      dsimp only [dropSamplePtC, compLitW]; rw [compLitW_dropSamplePtC_fig8 b h]
  | _, _, .consumeFirstM _ _ p _, h => by
      dsimp only [dropSamplePtC, compLitW]; rw [compLitW_dropSamplePtC_fig8 p h]
  | _, _, .foldM _ _ _ f, h => by
      dsimp only [dropSamplePtC, compLitW]; rw [compLitW_dropSamplePtC_fig8 f h]

/-- `compLitW` of lifted `fig8ToSessOps K decT R₀` is at most `3 * compLitW R₀`. -/
theorem liftSessBaseRed_fig8_litW_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) :
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤
      3 * (compLitW R₀.init + compLitW R₀.handle + compLitW R₀.finish) := by
  intro RL
  have hStep : ∀ {Γ t} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
      (h : noSamp isSamplePt
        (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (inlOpsC (O₂ := atomicSpqrKemOps ℓ Pt C K)
            (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
              c))) = true),
      compLitW (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ h) ≤
        3 * compLitW c := by
    intro Γ t c h
    refine le_of_eq_of_le (compLitW_dropSamplePtC_fig8 (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ h) ?_
    exact (compLitW_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (sessTbl_post_litW_zero _ C K Dh encPt encT decT lam) _).trans
      (by rw [compLitW_inlOpsC, compLitW_inlOpsC])
  dsimp only [RL, liftSessBaseRed, fig8ToSessOps, liftRed,
    Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
  rw [Nat.mul_add, Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (hStep R₀.init _) (hStep R₀.handle _)) (hStep R₀.finish _)

/-- Sharp `compLitW` transfer for `dynFig8SingleRed R_stat` (for `XS` pure-op sims). -/
theorem dynFig8SingleRed_litW_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {aIn aOut out : Ty (atomicSig ℓ Pt)}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit aIn aOut out) :
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_stat))
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤
      3 * (compLitW R_stat.init + compLitW R_stat.handle + compLitW R_stat.finish) := by
  have h1 := liftSessBaseRed_fig8_litW_le (K := K) (decT := decT) (W := W) (I := I)
    (dynFig8SingleRed R_stat)
  have hI := compLitW_dynPureAuxInit_le R_stat.init
  dsimp only [dynFig8SingleRed, Computational.Proofs.WordRAM.Session.DynIdsCompile.mkInitOnlyDynRed] at h1 ⊢
  omega

/-- `compLitW ≤ 210,763,776` for any `GRedBounded` `dynFig8SingleRed R_stat` (for `M1` reds). -/
theorem dynFig8SingleRed_litW_le_211M {ℓ w n qep q qep' : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {aIn aOut out : Ty (atomicSig ℓ Pt)}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit aIn aOut out}
    {wT : (withAtomicSmp I).Tag → ℕ} {wS : (withAtomicSmp I).smp.Samp → ℕ} {qOut : ℕ}
    (hB : GRedBounded R_stat wT wS q qOut (ratchetCostBudget q qep')) :
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_stat))
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 210763776 := by
  have h1 := dynFig8SingleRed_litW_le (K := K) (decT := decT) (W := W) (I := I) R_stat
  have h2 := gRedBounded_litW_le hle hWin hW hB
  have h3 : 12 * fig8SrcNodes = 210763776 := by dsimp only [fig8SrcNodes]; norm_num
  omega

/-- `compLitW ≤ 210,763,776` for any `GRedBounded` `elimDynRed pureOpLiftFig8 R_ext` (for multi-FS
router reds `redFSAuth`, `B_fs`, `B_fs_u`). -/
theorem elimDynRed_fig8_litW_le_211M {ℓ w n qep q qep' : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {aIn aOut out : Ty (atomicSig ℓ Pt)}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (idA idB : IdentityKey)
    {R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) G Cd .unit aIn aOut out}
    {wT : (withAtomicSmp I).Tag → ℕ} {wS : (withAtomicSmp I).smp.Samp → ℕ} {qOut : ℕ}
    (hB : GRedBounded (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext)
      wT wS q qOut (ratchetCostBudget q qep')) :
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext))
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 210763776 := by
  have h1 := liftSessBaseRed_fig8_litW_le (K := K) (decT := decT) (W := W) (I := I)
    (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)
  have h2 := gRedBounded_litW_le hle hWin hW hB
  have hLit0 : ∀ {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) Γ t),
      compLitW (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) ≤
        compLitW (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB c) := by
    intro Γ t c
    rw [compLitW_elimDynComp_eq' (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (fun _ => rfl) (fun _ => rfl) c]
    have hGe : ∀ {Γ' t'} (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ' t'),
        exprLitW e ≤ exprLitW (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB e) := by
      intro Γ' t' e
      induction e with
      | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
      | op o a iha =>
          cases o with
          | inl _ => exact iha
          | inr d =>
              cases d with
              | idKey isB => exact iha
              | lIds66 odd => exact iha
      | mulK _ a iha | divK _ a iha | modK _ a iha => dsimp only [instDynExpr, exprLitW]; omega
      | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha | len a iha
      | tconst a iha => exact iha
      | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
      | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
      | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
      | letE _ _ iha ihb => dsimp only [instDynExpr, exprLitW]; omega
      | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
      | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
          dsimp only [instDynExpr, exprLitW]; omega
    induction c with
    | ret e | sample _ e | query _ e => exact hGe e
    | bind _ _ ihc ihk => dsimp only [instDynComp, compLitW]; omega
    | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
        have := hGe b; dsimp only [instDynComp, compLitW]; omega
    | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
        have := hGe e; dsimp only [instDynComp, compLitW]; omega
    | consumeFirstM _ l _ mk ihp =>
        have := hGe l; have := hGe mk; dsimp only [instDynComp, compLitW]; omega
    | foldM _ l z _ ihf =>
        have := hGe l; have := hGe z; dsimp only [instDynComp, compLitW]; omega
  have hI := hLit0 R_ext.init
  have hH := hLit0 R_ext.handle
  have hF := hLit0 R_ext.finish
  have hRI : compLitW (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).init =
      compLitW (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init) := by
    dsimp only [elimDynRed, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2]
    rw [compLitW_renameM]; omega
  have hRH : compLitW (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).handle =
      compLitW (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle) := by
    dsimp only [elimDynRed, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    rw [compLitW_renameM]; omega
  have hRF : compLitW (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).finish =
      compLitW (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish) := by
    dsimp only [elimDynRed, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2]
    rw [compLitW_renameM]; omega
  have h3 : 12 * fig8SrcNodes = 210763776 := by dsimp only [fig8SrcNodes]; norm_num
  dsimp only [instDynRed] at h2
  omega

private theorem exprOpW_inlOpsE {S : Sig} {O₁ O₂ : Ops S} (opW : (Ops.sum O₁ O₂).Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t),
      exprOpW opW (inlOpsE (O₂ := O₂) e) = exprOpW (fun o => opW (.inl o)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => congrArg (opW (.inl o) + ·) (exprOpW_inlOpsE opW a)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOpW_inlOpsE opW a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [inlOpsE, exprOpW]; rw [exprOpW_inlOpsE opW a, exprOpW_inlOpsE opW b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [inlOpsE, exprOpW]
      rw [exprOpW_inlOpsE opW a, exprOpW_inlOpsE opW b, exprOpW_inlOpsE opW c]

theorem compOpW_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opW : (Ops.sum O₁ O₂).Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      compOpW opW (inlOpsC (O₂ := O₂) c) = compOpW (fun o => opW (.inl o)) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpW_inlOpsE opW e
  | _, _, .bind c k => by dsimp only [inlOpsC, compOpW]; rw [compOpW_inlOpsC opW c, compOpW_inlOpsC opW k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [inlOpsC, compOpW]
      rw [exprOpW_inlOpsE opW b, compOpW_inlOpsC opW c, compOpW_inlOpsC opW d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [inlOpsC, compOpW]; rw [exprOpW_inlOpsE opW e, compOpW_inlOpsC opW b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [inlOpsC, compOpW]
      rw [exprOpW_inlOpsE opW l, compOpW_inlOpsC opW p, exprOpW_inlOpsE opW mk]
  | _, _, .foldM _ l z f => by
      dsimp only [inlOpsC, compOpW]
      rw [exprOpW_inlOpsE opW l, exprOpW_inlOpsE opW z, compOpW_inlOpsC opW f]

private theorem macroExprLen_inlOps_fig8_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      macroExprLen sharpOpMacroLDyn
          (inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K)
            (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT)) e)) =
        macroExprLen fig8SharpOpMacroLDyn e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ iha =>
      rcases o with (p | (⟨⟩ | o)) | o <;>
        exact congrArg (· + _) iha
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha | inl _ iha
  | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      exact congrArg (· + _) iha
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb =>
      dsimp only [inlOpsE, macroExprLen]; omega
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      dsimp only [inlOpsE, macroExprLen]; omega

private theorem liftCompLen_le_macroCompLen_gen {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (opL : O.Op → ℕ) (sL : ℕ) (qL : (withOpQ I E tbl stbl).Tag → ℕ)
    (opM : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    (hOp : ∀ o, liftOpMacroL tbl opL (fun g => qL (.inl g)) o ≤ opM o)
    (hS : ∀ s, liftSampMacroL stbl sL (fun s' => qL (.inr (.inl s'))) s ≤ sW s)
    (hQ : ∀ g, liftQueryMacroL (fun g' => qL (.inr (.inr g'))) g ≤ qW g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      liftCompLen I E tbl stbl opL sL qL c ≤ macroCompLen opM sW qW c
  | _, _, .ret e =>
      (liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) e).trans
        (Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroExprLen_mono hOp e)
  | _, _, .bind c k => by
      have hc := liftCompLen_le_macroCompLen_gen I E tbl stbl opL sL qL opM sW qW hOp hS hQ c
      have hk := liftCompLen_le_macroCompLen_gen I E tbl stbl opL sL qL opM sW qW hOp hS hQ k
      dsimp only [liftCompLen, macroCompLen]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hb := (liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) b).trans
        (Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroExprLen_mono hOp b)
      have hc := liftCompLen_le_macroCompLen_gen I E tbl stbl opL sL qL opM sW qW hOp hS hQ c
      have hd := liftCompLen_le_macroCompLen_gen I E tbl stbl opL sL qL opM sW qW hOp hS hQ d
      dsimp only [liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .sample s e => by
      have he := (liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) e).trans
        (Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroExprLen_mono hOp e)
      have hs := hS s
      dsimp only [liftCompLen, macroCompLen, liftSampMacroL] at hs ⊢
      by_cases h : (stbl s).isSome = true
      · simp only [h, ↓reduceDIte] at hs ⊢; split_ifs <;> omega
      · have hf : (stbl s).isSome = false := Bool.eq_false_iff.mpr h
        simp only [hf, Bool.false_eq_true, ↓reduceDIte] at hs ⊢; split_ifs <;> omega
  | _, _, .query g e => by
      have he := (liftExprLen_le_macroExprLen tbl opL (fun g' => qL (.inl g')) e).trans
        (Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroExprLen_mono hOp e)
      have hg := hQ g
      dsimp only [liftCompLen, macroCompLen, liftQueryMacroL] at hg ⊢
      split_ifs <;> omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have he := (liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) e).trans
        (Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroExprLen_mono hOp e)
      have hb := liftCompLen_le_macroCompLen_gen I E tbl stbl opL sL qL opM sW qW hOp hS hQ b
      dsimp only [liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .consumeFirstM _ l p mk => by
      have hl := (liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) l).trans
        (Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroExprLen_mono hOp l)
      have hp := liftCompLen_le_macroCompLen_gen I E tbl stbl opL sL qL opM sW qW hOp hS hQ p
      have hmk := (liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) mk).trans
        (Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroExprLen_mono hOp mk)
      dsimp only [liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .foldM _ l z f => by
      have hl := (liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) l).trans
        (Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroExprLen_mono hOp l)
      have hz := (liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) z).trans
        (Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroExprLen_mono hOp z)
      have hf := liftCompLen_le_macroCompLen_gen I E tbl stbl opL sL qL opM sW qW hOp hS hQ f
      dsimp only [liftCompLen, macroCompLen]; split_ifs <;> omega

private theorem macroCompLen_inlOps_fig8_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      macroCompLen sharpOpMacroLDyn sW qW
          (inlOpsC (O₂ := atomicSpqrKemOps ℓ Pt C K)
            (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT)) c)) =
        macroCompLen fig8SharpOpMacroLDyn sW qW c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [inlOpsC, macroCompLen]; rw [macroExprLen_inlOps_fig8_eq]
  | _, _, .bind c k => by
      dsimp only [inlOpsC, macroCompLen]
      rw [macroCompLen_inlOps_fig8_eq sW qW c, macroCompLen_inlOps_fig8_eq sW qW k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [inlOpsC, macroCompLen]
      rw [macroExprLen_inlOps_fig8_eq, macroCompLen_inlOps_fig8_eq sW qW c,
        macroCompLen_inlOps_fig8_eq sW qW d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [inlOpsC, macroCompLen]
      rw [macroExprLen_inlOps_fig8_eq, macroCompLen_inlOps_fig8_eq sW qW b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [inlOpsC, macroCompLen]
      rw [macroExprLen_inlOps_fig8_eq, macroCompLen_inlOps_fig8_eq sW qW p,
        macroExprLen_inlOps_fig8_eq]
  | _, _, .foldM _ l z f => by
      dsimp only [inlOpsC, macroCompLen]
      rw [macroExprLen_inlOps_fig8_eq, macroExprLen_inlOps_fig8_eq,
        macroCompLen_inlOps_fig8_eq sW qW f]

private theorem macroCompLen_dynPureAuxInit_le {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface (atomicSig ℓ Pt) T₂}
    (opM : O₂.Op → ℕ) (sW : I₂.smp.Samp → ℕ) (qW : I₂.Tag → ℕ)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O₂ I₂ [.unit] t) :
    macroCompLen opM sW qW (dynPureAuxInit c) ≤ macroCompLen opM sW qW c + 120 := by
  cases c with
  | bind c₁ tail =>
      cases c₁ with
      | ret e₁ =>
          dsimp only [dynPureAuxInit]; unfold dynPureAuxBind; split
          · simp only [macroCompLen, macroExprLen, Expr.v0,
              Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen_renameM]
            omega
          · simp only [macroCompLen, macroExprLen, Expr.v0,
              Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen_renameM]
            omega
      | _ =>
          simp only [dynPureAuxInit, macroCompLen, macroExprLen, Expr.v0,
            Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen_renameM]
          omega
  | _ =>
      simp only [dynPureAuxInit, macroCompLen, macroExprLen, Expr.v0,
        Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen_renameM]
      omega

private theorem compOpW_dynPureAuxInit_le {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface (atomicSig ℓ Pt) T₂}
    (opW : O₂.Op → ℕ) {t : Ty (atomicSig ℓ Pt)} (c : Comp O₂ I₂ [.unit] t) :
    compOpW opW (dynPureAuxInit c) ≤ compOpW opW c := by
  cases c with
  | bind c₁ tail =>
      cases c₁ with
      | ret e₁ =>
          dsimp only [dynPureAuxInit]; unfold dynPureAuxBind; split
          · simp only [compOpW, exprOpW, Expr.v0, compOpW_renameM]; omega
          · simp only [compOpW, exprOpW, Expr.v0, compOpW_renameM]; omega
      | _ => simp only [dynPureAuxInit, compOpW, exprOpW, Expr.v0, compOpW_renameM]; omega
  | _ => simp only [dynPureAuxInit, compOpW, exprOpW, Expr.v0, compOpW_renameM]; omega

/-- **Direct `fig8CW` transfer for `dynFig8SingleRed R_stat`** (closes all 11 single-session `M1`
reductions in `TightAdviceFig8` and `TightAdviceOuterDF`). -/
theorem dynFig8SingleRed_sessBase_fig8CW_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {aIn aOut out : Ty (atomicSig ℓ Pt)}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hℓ : ℓ < 10 ^ 6) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (chalLen : I.Tag → ℕ) (qW : (withAtomicSmp I).Tag → ℕ)
    (hqW : ∀ g : (withAtomicSmp I).Tag, chalLen g + 24 ≤ qW g)
    (R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit aIn aOut out) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed R_stat)
    434 * (liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.init +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.handle +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.finish) +
      (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
        compOpW (sessOpWTight ℓ) RS.finish) ≤
      fig8CW sharpSampM qW R_stat.init + fig8CW sharpSampM qW R_stat.handle +
        fig8CW sharpSampM qW R_stat.finish + 60000 := by
  intro RS
  have hOpL := liftOpMacroL_sessBase_sharp_le (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K)
    (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) chalLen
  have hSmp := liftSampMacroL_ptStbl_sharp_le (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K)
    (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) chalLen
  have hQ : ∀ g, liftQueryMacroL
      (fun g' => sessBaseTagLenSharp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) chalLen (.inr (.inr g'))) g ≤ qW g :=
    fun g => by dsimp only [liftQueryMacroL, sessBaseTagLenSharp]; have := hqW g; omega
  have hPhaseL : ∀ {Γ t} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t),
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen)
          (inlOpsC (O₂ := atomicSpqrKemOps ℓ Pt C K)
            (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT)) c)) ≤
        macroCompLen fig8SharpOpMacroLDyn sharpSampM qW c := by
    intro Γ t c
    refine (liftCompLen_le_macroCompLen_gen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) sessOpLenTight 75
      (sessBaseTagLenSharp chalLen) sharpOpMacroLDyn sharpSampM qW hOpL hSmp hQ _).trans ?_
    rw [macroCompLen_inlOps_fig8_eq]
  have hPhaseW : ∀ {Γ t} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t),
      compOpW (sessOpWTight ℓ)
          (inlOpsC (O₂ := atomicSpqrKemOps ℓ Pt C K)
            (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT)) c)) ≤
        compOpW fig8SharpOpWCap c := by
    intro Γ t c
    refine (compOpW_mono (sessOpWTight_le_sharp hℓ) _).trans ?_
    rw [compOpW_inlOpsC, compOpW_inlOpsC]
    exact compOpW_mono (fun o => by rcases o with (p | (⟨⟩ | o)) | o <;> exact le_rfl) c
  have hLI := (hPhaseL (dynPureAuxInit R_stat.init)).trans
    (macroCompLen_dynPureAuxInit_le fig8SharpOpMacroLDyn sharpSampM qW R_stat.init)
  have hLH := hPhaseL R_stat.handle
  have hLF := hPhaseL R_stat.finish
  have hWI := (hPhaseW (dynPureAuxInit R_stat.init)).trans
    (compOpW_dynPureAuxInit_le fig8SharpOpWCap R_stat.init)
  have hWH := hPhaseW R_stat.handle
  have hWF := hPhaseW R_stat.finish
  dsimp only [RS, fig8ToSessOps, dynFig8SingleRed,
    Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed,
    Computational.Proofs.WordRAM.Session.DynIdsCompile.mkInitOnlyDynRed, fig8CW, cWeight] at hLI hLH hLF hWI hWH hWF ⊢
  omega

end Fig8Transfers

/-! ## §5. `qFree`-Aware Macro Length (`qfExprLen`/`qfCompLen`) & Split-`ctrlNodes` `substQueryComp` -/

section QfAndSplitCtrl

/-- Static `qFree` predicate on source expressions given a per-operator `qOp : O.Op → Bool`. -/
@[expose] def exprQFree {S : Sig} {O : Ops S} (qOp : O.Op → Bool) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => qOp o && exprQFree qOp a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprQFree qOp a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprQFree qOp a && exprQFree qOp b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => exprQFree qOp a && exprQFree qOp b && exprQFree qOp c

/-- `qFree`-aware expression code length: drops to `tightExprLen tOpL e` whenever `exprQFree qOp e`
is `true`, and otherwise pays `liftExprLen` overhead with `mOpL o + 6` on ops. -/
@[expose] def qfExprLen {S : Sig} {O : Ops S} (qOp : O.Op → Bool) (tOpL mOpL : O.Op → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : ℕ :=
  if exprQFree qOp e then tightExprLen tOpL e else
  match e with
  | .var _ => 6
  | .unit | .bool _ | .nat _ | .none => 4
  | .nil => 11
  | .add a b | .sub a b | .and a b => qfExprLen qOp tOpL mOpL a + qfExprLen qOp tOpL mOpL b + 34
  | .mulK _ a | .divK _ a | .modK _ a | .not a => qfExprLen qOp tOpL mOpL a + 20
  | .lt a b => qfExprLen qOp tOpL mOpL a + qfExprLen qOp tOpL mOpL b + 35
  | .eqN a b => qfExprLen qOp tOpL mOpL a + qfExprLen qOp tOpL mOpL b + 39
  | .ite c a b => qfExprLen qOp tOpL mOpL c + qfExprLen qOp tOpL mOpL a + qfExprLen qOp tOpL mOpL b + 18
  | .pair a b => qfExprLen qOp tOpL mOpL a + qfExprLen qOp tOpL mOpL b + 42
  | .fst a | .snd a => qfExprLen qOp tOpL mOpL a + 21
  | .inl a | .inr a | .some a => qfExprLen qOp tOpL mOpL a + 28
  | .caseOpt e n s => qfExprLen qOp tOpL mOpL e + qfExprLen qOp tOpL mOpL n + qfExprLen qOp tOpL mOpL s + 33
  | .caseSum e l r => qfExprLen qOp tOpL mOpL e + qfExprLen qOp tOpL mOpL l + qfExprLen qOp tOpL mOpL r + 51
  | .letE x b => qfExprLen qOp tOpL mOpL x + qfExprLen qOp tOpL mOpL b + 6
  | .op o a => qfExprLen qOp tOpL mOpL a + mOpL o + 6
  | .cons x l => qfExprLen qOp tOpL mOpL x + qfExprLen qOp tOpL mOpL l + 52
  | .len l => qfExprLen qOp tOpL mOpL l + 17
  | .take n l => qfExprLen qOp tOpL mOpL n + qfExprLen qOp tOpL mOpL l + 43
  | .appendL _ a b => qfExprLen qOp tOpL mOpL a + qfExprLen qOp tOpL mOpL b + 61
  | .findB _ l q => qfExprLen qOp tOpL mOpL l + qfExprLen qOp tOpL mOpL q + 59
  | .anyB _ l q => qfExprLen qOp tOpL mOpL l + qfExprLen qOp tOpL mOpL q + 59
  | .mapB _ l f => qfExprLen qOp tOpL mOpL l + qfExprLen qOp tOpL mOpL f + 64
  | .foldrB _ l z f => qfExprLen qOp tOpL mOpL l + qfExprLen qOp tOpL mOpL z + qfExprLen qOp tOpL mOpL f + 181
  | .tconst a => qfExprLen qOp tOpL mOpL a + 25
  | .tget m i => qfExprLen qOp tOpL mOpL m + qfExprLen qOp tOpL mOpL i + 50
  | .tset m i a => qfExprLen qOp tOpL mOpL m + qfExprLen qOp tOpL mOpL i + qfExprLen qOp tOpL mOpL a + 88

/-- `qFree`-aware computation code length (exact `liftCompLen` overhead controlled by `exprQFree`). -/
@[expose] def qfCompLen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qOp : O.Op → Bool) (tOpL mOpL : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => qfExprLen qOp tOpL mOpL e
  | _, _, .bind c k => qfCompLen qOp tOpL mOpL sW qW c + qfCompLen qOp tOpL mOpL sW qW k + 6
  | _, _, .ite b c d =>
      qfExprLen qOp tOpL mOpL b + qfCompLen qOp tOpL mOpL sW qW c +
        qfCompLen qOp tOpL mOpL sW qW d + (if exprQFree qOp b then 6 else 18)
  | _, _, .caseOpt e n s =>
      qfExprLen qOp tOpL mOpL e + qfCompLen qOp tOpL mOpL sW qW n +
        qfCompLen qOp tOpL mOpL sW qW s + (if exprQFree qOp e then 21 else 33)
  | _, _, .caseSum e l r =>
      qfExprLen qOp tOpL mOpL e + qfCompLen qOp tOpL mOpL sW qW l +
        qfCompLen qOp tOpL mOpL sW qW r + (if exprQFree qOp e then 39 else 51)
  | _, _, .sample s e => qfExprLen qOp tOpL mOpL e + sW s + 6
  | _, _, .query g e => qfExprLen qOp tOpL mOpL e + qW g + 6
  | _, _, .iter _ e b =>
      qfExprLen qOp tOpL mOpL e + qfCompLen qOp tOpL mOpL sW qW b + (if exprQFree qOp e then 28 else 40)
  | _, _, .findM _ l p =>
      qfExprLen qOp tOpL mOpL l + qfCompLen qOp tOpL mOpL sW qW p + (if exprQFree qOp l then 47 else 59)
  | _, _, .anyM _ l p =>
      qfExprLen qOp tOpL mOpL l + qfCompLen qOp tOpL mOpL sW qW p + (if exprQFree qOp l then 47 else 59)
  | _, _, .mapM _ l f =>
      qfExprLen qOp tOpL mOpL l + qfCompLen qOp tOpL mOpL sW qW f + (if exprQFree qOp l then 52 else 64)
  | _, _, .consumeFirstM _ l p mk =>
      qfExprLen qOp tOpL mOpL l + qfCompLen qOp tOpL mOpL sW qW p + qfExprLen qOp tOpL mOpL mk +
        (if exprQFree qOp l && exprQFree qOp mk then 104 else 406)
  | _, _, .foldM _ l z f =>
      qfExprLen qOp tOpL mOpL l + qfExprLen qOp tOpL mOpL z + qfCompLen qOp tOpL mOpL sW qW f +
        (if exprQFree qOp l && exprQFree qOp z then 47 else 71)

theorem exprQFree_renameM {S : Sig} {O : Ops S} (qOp : O.Op → Bool) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      exprQFree qOp (e.renameM ρ) = exprQFree qOp e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ρ, .op _ a => by dsimp only [Expr.renameM, exprQFree]; rw [exprQFree_renameM qOp ρ a]
  | _, _, _, ρ, .mulK _ a | _, _, _, ρ, .divK _ a | _, _, _, ρ, .modK _ a | _, _, _, ρ, .not a
  | _, _, _, ρ, .fst a | _, _, _, ρ, .snd a | _, _, _, ρ, .inl a | _, _, _, ρ, .inr a
  | _, _, _, ρ, .some a | _, _, _, ρ, .len a | _, _, _, ρ, .tconst a => exprQFree_renameM qOp ρ a
  | _, _, _, ρ, .add a b | _, _, _, ρ, .sub a b | _, _, _, ρ, .lt a b | _, _, _, ρ, .eqN a b
  | _, _, _, ρ, .and a b | _, _, _, ρ, .pair a b | _, _, _, ρ, .cons a b | _, _, _, ρ, .take a b
  | _, _, _, ρ, .appendL _ a b | _, _, _, ρ, .tget a b => by
      dsimp only [Expr.renameM, exprQFree]
      rw [exprQFree_renameM qOp ρ a, exprQFree_renameM qOp ρ b]
  | _, _, _, ρ, .letE a b | _, _, _, ρ, .findB _ a b | _, _, _, ρ, .anyB _ a b
  | _, _, _, ρ, .mapB _ a b => by
      dsimp only [Expr.renameM, exprQFree]
      rw [exprQFree_renameM qOp ρ a, exprQFree_renameM qOp _ b]
  | _, _, _, ρ, .ite a b c | _, _, _, ρ, .tset a b c => by
      dsimp only [Expr.renameM, exprQFree]
      rw [exprQFree_renameM qOp ρ a, exprQFree_renameM qOp ρ b, exprQFree_renameM qOp ρ c]
  | _, _, _, ρ, .caseOpt a b c | _, _, _, ρ, .caseSum a b c | _, _, _, ρ, .foldrB _ a b c => by
      dsimp only [Expr.renameM, exprQFree]
      rw [exprQFree_renameM qOp ρ a, exprQFree_renameM qOp _ b, exprQFree_renameM qOp _ c]

theorem qfExprLen_renameM {S : Sig} {O : Ops S} (qOp : O.Op → Bool) (tOpL mOpL : O.Op → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      qfExprLen qOp tOpL mOpL (e.renameM ρ) = qfExprLen qOp tOpL mOpL e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ρ, .op o a => by
      unfold qfExprLen; rw [exprQFree_renameM]
      split_ifs
      · dsimp only [Expr.renameM, tightExprLen]; rw [tightExprLen_renameM]
      · dsimp only [Expr.renameM]; rw [qfExprLen_renameM qOp tOpL mOpL ρ a]
  | _, _, _, ρ, .mulK _ a | _, _, _, ρ, .divK _ a | _, _, _, ρ, .modK _ a | _, _, _, ρ, .not a
  | _, _, _, ρ, .fst a | _, _, _, ρ, .snd a | _, _, _, ρ, .inl a | _, _, _, ρ, .inr a
  | _, _, _, ρ, .some a | _, _, _, ρ, .len a | _, _, _, ρ, .tconst a => by
      unfold qfExprLen; rw [exprQFree_renameM]
      split_ifs
      · exact tightExprLen_renameM tOpL ρ _
      · dsimp only [Expr.renameM]; rw [qfExprLen_renameM qOp tOpL mOpL ρ a]
  | _, _, _, ρ, .add a b | _, _, _, ρ, .sub a b | _, _, _, ρ, .lt a b | _, _, _, ρ, .eqN a b
  | _, _, _, ρ, .and a b | _, _, _, ρ, .pair a b | _, _, _, ρ, .cons a b | _, _, _, ρ, .take a b
  | _, _, _, ρ, .appendL _ a b | _, _, _, ρ, .tget a b => by
      unfold qfExprLen; rw [exprQFree_renameM]
      split_ifs
      · exact tightExprLen_renameM tOpL ρ _
      · dsimp only [Expr.renameM]
        rw [qfExprLen_renameM qOp tOpL mOpL ρ a, qfExprLen_renameM qOp tOpL mOpL ρ b]
  | _, _, _, ρ, .letE a b | _, _, _, ρ, .findB _ a b | _, _, _, ρ, .anyB _ a b
  | _, _, _, ρ, .mapB _ a b => by
      unfold qfExprLen; rw [exprQFree_renameM]
      split_ifs
      · exact tightExprLen_renameM tOpL ρ _
      · dsimp only [Expr.renameM]
        rw [qfExprLen_renameM qOp tOpL mOpL ρ a, qfExprLen_renameM qOp tOpL mOpL _ b]
  | _, _, _, ρ, .ite a b c | _, _, _, ρ, .tset a b c => by
      unfold qfExprLen; rw [exprQFree_renameM]
      split_ifs
      · exact tightExprLen_renameM tOpL ρ _
      · dsimp only [Expr.renameM]
        rw [qfExprLen_renameM qOp tOpL mOpL ρ a, qfExprLen_renameM qOp tOpL mOpL ρ b,
          qfExprLen_renameM qOp tOpL mOpL ρ c]
  | _, _, _, ρ, .caseOpt a b c | _, _, _, ρ, .caseSum a b c | _, _, _, ρ, .foldrB _ a b c => by
      unfold qfExprLen; rw [exprQFree_renameM]
      split_ifs
      · exact tightExprLen_renameM tOpL ρ _
      · dsimp only [Expr.renameM]
        rw [qfExprLen_renameM qOp tOpL mOpL ρ a, qfExprLen_renameM qOp tOpL mOpL _ b,
          qfExprLen_renameM qOp tOpL mOpL _ c]

theorem qfCompLen_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qOp : O.Op → Bool) (tOpL mOpL : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      qfCompLen qOp tOpL mOpL sW qW (c.renameM ρ) = qfCompLen qOp tOpL mOpL sW qW c
  | _, _, _, ρ, .ret e | _, _, _, ρ, .sample _ e | _, _, _, ρ, .query _ e => by
      dsimp only [Comp.renameM, qfCompLen]; rw [qfExprLen_renameM]
  | _, _, _, ρ, .bind c k => by
      dsimp only [Comp.renameM, qfCompLen]
      rw [qfCompLen_renameM qOp tOpL mOpL sW qW ρ c, qfCompLen_renameM qOp tOpL mOpL sW qW _ k]
  | _, _, _, ρ, .ite b c d | _, _, _, ρ, .caseOpt b c d | _, _, _, ρ, .caseSum b c d => by
      dsimp only [Comp.renameM, qfCompLen]
      rw [qfExprLen_renameM, exprQFree_renameM, qfCompLen_renameM qOp tOpL mOpL sW qW _ c,
        qfCompLen_renameM qOp tOpL mOpL sW qW _ d]
  | _, _, _, ρ, .iter _ e b | _, _, _, ρ, .findM _ e b | _, _, _, ρ, .anyM _ e b
  | _, _, _, ρ, .mapM _ e b => by
      dsimp only [Comp.renameM, qfCompLen]
      rw [qfExprLen_renameM, exprQFree_renameM, qfCompLen_renameM qOp tOpL mOpL sW qW _ b]
  | _, _, _, ρ, .consumeFirstM _ l p mk => by
      dsimp only [Comp.renameM, qfCompLen]
      rw [qfExprLen_renameM, qfExprLen_renameM, exprQFree_renameM, exprQFree_renameM,
        qfCompLen_renameM qOp tOpL mOpL sW qW _ p]
  | _, _, _, ρ, .foldM _ l z f => by
      dsimp only [Comp.renameM, qfCompLen]
      rw [qfExprLen_renameM, qfExprLen_renameM, exprQFree_renameM, exprQFree_renameM,
        qfCompLen_renameM qOp tOpL mOpL sW qW _ f]

theorem qFree_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {auxT : Ty S₂} (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (tbl : OpQTbl O₂ T')
    (qOp : O₁.Op → Bool) (hOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprQFree qOp e = true → qFree tbl (compilePureAuxExpr M e) = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op o a, h => by
      obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [compilePureAuxExpr, callPureMacroAux, qFree]
      rw [qFree_renameM, hOp o ho, qFree_compilePureAuxExpr M tbl qOp hOp a ha]; rfl
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      qFree_compilePureAuxExpr M tbl qOp hOp a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [compilePureAuxExpr, qFree]
      rw [qFree_compilePureAuxExpr M tbl qOp hOp a ha, qFree_compilePureAuxExpr M tbl qOp hOp b hb]; rfl
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      dsimp only [compilePureAuxExpr, qFree]
      rw [qFree_compilePureAuxExpr M tbl qOp hOp a ha, qFree_compilePureAuxExpr M tbl qOp hOp b hb,
        qFree_compilePureAuxExpr M tbl qOp hOp c hc]; rfl

private theorem tightExprLen_compilePureAuxExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opL : O₂.Op → ℕ) (tOpL : O₁.Op → ℕ)
    (htOp : ∀ o, tightExprLen opL (M.opMacro o) + 6 ≤ tOpL o) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      tightExprLen opL (compilePureAuxExpr M e) ≤ tightExprLen tOpL e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op o a => by
      have iha := tightExprLen_compilePureAuxExpr_le M opL tOpL htOp a
      have ho := htOp o
      dsimp only [compilePureAuxExpr, callPureMacroAux, tightExprLen]
      rw [tightExprLen_renameM]; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      have iha := tightExprLen_compilePureAuxExpr_le M opL tOpL htOp a
      dsimp only [compilePureAuxExpr, tightExprLen]; omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      have iha := tightExprLen_compilePureAuxExpr_le M opL tOpL htOp a
      have ihb := tightExprLen_compilePureAuxExpr_le M opL tOpL htOp b
      dsimp only [compilePureAuxExpr, tightExprLen]; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      have iha := tightExprLen_compilePureAuxExpr_le M opL tOpL htOp a
      have ihb := tightExprLen_compilePureAuxExpr_le M opL tOpL htOp b
      have ihc := tightExprLen_compilePureAuxExpr_le M opL tOpL htOp c
      dsimp only [compilePureAuxExpr, tightExprLen]; omega

theorem liftExprLen_compilePureAuxExpr_le_qf {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {auxT : Ty S₂} (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (tbl : OpQTbl O₂ T')
    (opL : O₂.Op → ℕ) (qL_op : {o : O₂.Op // (tbl o).isSome = true} → ℕ)
    (qOp : O₁.Op → Bool) (tOpL mOpL : O₁.Op → ℕ)
    (hqOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true)
    (htOp : ∀ o, qOp o = true → tightExprLen opL (M.opMacro o) + 6 ≤ tOpL o)
    (hmOp : ∀ o, liftExprLen tbl opL qL_op (M.opMacro o) ≤ mOpL o) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      liftExprLen tbl opL qL_op (compilePureAuxExpr M e) ≤ qfExprLen qOp tOpL mOpL e := by
  have step1 : ∀ (kT kL : ℕ) {Γ₁ Γ₂ : List (Ty S₁)} {t₁ t₂ : Ty S₁}
      (e : Expr O₁ Γ₁ t₁) (a : Expr O₁ Γ₂ t₂)
      (hEqQ : exprQFree qOp e = exprQFree qOp a)
      (hEqQ2 : qFree tbl (compilePureAuxExpr M e) = qFree tbl (compilePureAuxExpr M a))
      (hT : tightExprLen opL (compilePureAuxExpr M e) = tightExprLen opL (compilePureAuxExpr M a) + kT)
      (hT1 : tightExprLen tOpL e = tightExprLen tOpL a + kT)
      (hL2 : qFree tbl (compilePureAuxExpr M e) = false →
        liftExprLen tbl opL qL_op (compilePureAuxExpr M e) =
          liftExprLen tbl opL qL_op (compilePureAuxExpr M a) + kL)
      (hL1 : exprQFree qOp e = false → qfExprLen qOp tOpL mOpL e = qfExprLen qOp tOpL mOpL a + kL)
      (hk : kT ≤ kL)
      (iha : liftExprLen tbl opL qL_op (compilePureAuxExpr M a) ≤ qfExprLen qOp tOpL mOpL a),
      liftExprLen tbl opL qL_op (compilePureAuxExpr M e) ≤ qfExprLen qOp tOpL mOpL e := by
    intro kT kL _ _ _ _ e a hEqQ hEqQ2 hT hT1 hL2 hL1 hk iha
    cases hqa : exprQFree qOp a with
    | true =>
        have hqe : exprQFree qOp e = true := hEqQ.trans hqa
        have hqte := qFree_compilePureAuxExpr M tbl qOp hqOp e hqe
        have hqta := qFree_compilePureAuxExpr M tbl qOp hqOp a hqa
        rw [liftExprLen_of_qFree _ _ _ _ hqte]
        rw [liftExprLen_of_qFree _ _ _ _ hqta] at iha
        unfold qfExprLen at iha ⊢
        simp only [hqe, hqa, ↓reduceIte] at iha ⊢
        omega
    | false =>
        have hqe : exprQFree qOp e = false := hEqQ.trans hqa
        rw [hL1 hqe]
        cases h2 : qFree tbl (compilePureAuxExpr M e) with
        | true =>
            have h2a : qFree tbl (compilePureAuxExpr M a) = true := hEqQ2.symm.trans h2
            rw [liftExprLen_of_qFree _ _ _ _ h2]
            rw [liftExprLen_of_qFree _ _ _ _ h2a] at iha
            omega
        | false => rw [hL2 h2]; omega
  have step2 : ∀ (kT kL : ℕ) {Γ₁ Γ₂ Γ₃ : List (Ty S₁)} {t₁ t₂ t₃ : Ty S₁}
      (e : Expr O₁ Γ₁ t₁) (a : Expr O₁ Γ₂ t₂) (b : Expr O₁ Γ₃ t₃)
      (hEqQ : exprQFree qOp e = (exprQFree qOp a && exprQFree qOp b))
      (hEqQ2 : qFree tbl (compilePureAuxExpr M e) =
        (qFree tbl (compilePureAuxExpr M a) && qFree tbl (compilePureAuxExpr M b)))
      (hT : tightExprLen opL (compilePureAuxExpr M e) =
        tightExprLen opL (compilePureAuxExpr M a) + tightExprLen opL (compilePureAuxExpr M b) + kT)
      (hT1 : tightExprLen tOpL e = tightExprLen tOpL a + tightExprLen tOpL b + kT)
      (hL2 : qFree tbl (compilePureAuxExpr M e) = false →
        liftExprLen tbl opL qL_op (compilePureAuxExpr M e) =
          liftExprLen tbl opL qL_op (compilePureAuxExpr M a) +
            liftExprLen tbl opL qL_op (compilePureAuxExpr M b) + kL)
      (hL1 : exprQFree qOp e = false →
        qfExprLen qOp tOpL mOpL e = qfExprLen qOp tOpL mOpL a + qfExprLen qOp tOpL mOpL b + kL)
      (hk : kT ≤ kL)
      (iha : liftExprLen tbl opL qL_op (compilePureAuxExpr M a) ≤ qfExprLen qOp tOpL mOpL a)
      (ihb : liftExprLen tbl opL qL_op (compilePureAuxExpr M b) ≤ qfExprLen qOp tOpL mOpL b),
      liftExprLen tbl opL qL_op (compilePureAuxExpr M e) ≤ qfExprLen qOp tOpL mOpL e := by
    intro kT kL _ _ _ _ _ _ e a b hEqQ hEqQ2 hT hT1 hL2 hL1 hk iha ihb
    cases hqe : exprQFree qOp e with
    | true =>
        obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp (hEqQ.symm.trans hqe)
        have hqte := qFree_compilePureAuxExpr M tbl qOp hqOp e hqe
        have hqta := qFree_compilePureAuxExpr M tbl qOp hqOp a hqa
        have hqtb := qFree_compilePureAuxExpr M tbl qOp hqOp b hqb
        rw [liftExprLen_of_qFree _ _ _ _ hqte]
        rw [liftExprLen_of_qFree _ _ _ _ hqta] at iha
        rw [liftExprLen_of_qFree _ _ _ _ hqtb] at ihb
        unfold qfExprLen at iha ihb ⊢
        simp only [hqe, hqa, hqb, ↓reduceIte] at iha ihb ⊢
        omega
    | false =>
        rw [hL1 hqe]
        cases h2 : qFree tbl (compilePureAuxExpr M e) with
        | true =>
            obtain ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.mp (hEqQ2.symm.trans h2)
            rw [liftExprLen_of_qFree _ _ _ _ h2]
            rw [liftExprLen_of_qFree _ _ _ _ h2a] at iha
            rw [liftExprLen_of_qFree _ _ _ _ h2b] at ihb
            omega
        | false => rw [hL2 h2]; omega
  have step3 : ∀ (kT kL : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ : List (Ty S₁)} {t₁ t₂ t₃ t₄ : Ty S₁}
      (e : Expr O₁ Γ₁ t₁) (a : Expr O₁ Γ₂ t₂) (b : Expr O₁ Γ₃ t₃) (c : Expr O₁ Γ₄ t₄)
      (hEqQ : exprQFree qOp e = (exprQFree qOp a && exprQFree qOp b && exprQFree qOp c))
      (hEqQ2 : qFree tbl (compilePureAuxExpr M e) =
        (qFree tbl (compilePureAuxExpr M a) && qFree tbl (compilePureAuxExpr M b) &&
          qFree tbl (compilePureAuxExpr M c)))
      (hT : tightExprLen opL (compilePureAuxExpr M e) =
        tightExprLen opL (compilePureAuxExpr M a) + tightExprLen opL (compilePureAuxExpr M b) +
          tightExprLen opL (compilePureAuxExpr M c) + kT)
      (hT1 : tightExprLen tOpL e =
        tightExprLen tOpL a + tightExprLen tOpL b + tightExprLen tOpL c + kT)
      (hL2 : qFree tbl (compilePureAuxExpr M e) = false →
        liftExprLen tbl opL qL_op (compilePureAuxExpr M e) =
          liftExprLen tbl opL qL_op (compilePureAuxExpr M a) +
            liftExprLen tbl opL qL_op (compilePureAuxExpr M b) +
            liftExprLen tbl opL qL_op (compilePureAuxExpr M c) + kL)
      (hL1 : exprQFree qOp e = false →
        qfExprLen qOp tOpL mOpL e =
          qfExprLen qOp tOpL mOpL a + qfExprLen qOp tOpL mOpL b + qfExprLen qOp tOpL mOpL c + kL)
      (hk : kT ≤ kL)
      (iha : liftExprLen tbl opL qL_op (compilePureAuxExpr M a) ≤ qfExprLen qOp tOpL mOpL a)
      (ihb : liftExprLen tbl opL qL_op (compilePureAuxExpr M b) ≤ qfExprLen qOp tOpL mOpL b)
      (ihc : liftExprLen tbl opL qL_op (compilePureAuxExpr M c) ≤ qfExprLen qOp tOpL mOpL c),
      liftExprLen tbl opL qL_op (compilePureAuxExpr M e) ≤ qfExprLen qOp tOpL mOpL e := by
    intro kT kL _ _ _ _ _ _ _ _ e a b c hEqQ hEqQ2 hT hT1 hL2 hL1 hk iha ihb ihc
    cases hqe : exprQFree qOp e with
    | true =>
        obtain ⟨hqab, hqc⟩ := Bool.and_eq_true_iff.mp (hEqQ.symm.trans hqe)
        obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hqab
        have hqte := qFree_compilePureAuxExpr M tbl qOp hqOp e hqe
        have hqta := qFree_compilePureAuxExpr M tbl qOp hqOp a hqa
        have hqtb := qFree_compilePureAuxExpr M tbl qOp hqOp b hqb
        have hqtc := qFree_compilePureAuxExpr M tbl qOp hqOp c hqc
        rw [liftExprLen_of_qFree _ _ _ _ hqte]
        rw [liftExprLen_of_qFree _ _ _ _ hqta] at iha
        rw [liftExprLen_of_qFree _ _ _ _ hqtb] at ihb
        rw [liftExprLen_of_qFree _ _ _ _ hqtc] at ihc
        unfold qfExprLen at iha ihb ihc ⊢
        simp only [hqe, hqa, hqb, hqc, ↓reduceIte] at iha ihb ihc ⊢
        omega
    | false =>
        rw [hL1 hqe]
        cases h2 : qFree tbl (compilePureAuxExpr M e) with
        | true =>
            obtain ⟨h2ab, h2c⟩ := Bool.and_eq_true_iff.mp (hEqQ2.symm.trans h2)
            obtain ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.mp h2ab
            rw [liftExprLen_of_qFree _ _ _ _ h2]
            rw [liftExprLen_of_qFree _ _ _ _ h2a] at iha
            rw [liftExprLen_of_qFree _ _ _ _ h2b] at ihb
            rw [liftExprLen_of_qFree _ _ _ _ h2c] at ihc
            omega
        | false => rw [hL2 h2]; omega
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o a iha =>
      cases hq : exprQFree qOp (.op o a) with
      | true =>
          have hqt := qFree_compilePureAuxExpr M tbl qOp hqOp (.op o a) hq
          rw [liftExprLen_of_qFree _ _ _ _ hqt]
          unfold qfExprLen; simp only [hq, ↓reduceIte]
          obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp hq
          have hqta := qFree_compilePureAuxExpr M tbl qOp hqOp a ha
          rw [liftExprLen_of_qFree _ _ _ _ hqta] at iha
          unfold qfExprLen at iha; simp only [ha, ↓reduceIte] at iha
          have hto := htOp o ho
          dsimp only [compilePureAuxExpr, callPureMacroAux, tightExprLen]
          rw [tightExprLen_renameM]; omega
      | false =>
          have hmo := hmOp o
          unfold qfExprLen; simp only [hq, Bool.false_eq_true, ↓reduceIte]
          dsimp only [compilePureAuxExpr, callPureMacroAux]
          rw [Computational.Proofs.WordRAM.Session.TightAdviceMacro.liftExprLen_letE,
            liftExprLen_renameM]; omega
  | mulK k a iha =>
      exact step1 8 20 (.mulK k a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | divK k a iha =>
      exact step1 8 20 (.divK k a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | modK k a iha =>
      exact step1 8 20 (.modK k a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | not a iha =>
      exact step1 8 20 (.not a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | fst a iha =>
      exact step1 9 21 (.fst a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | snd a iha =>
      exact step1 9 21 (.snd a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | inl a iha =>
      exact step1 16 28 (.inl a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | inr a iha =>
      exact step1 16 28 (.inr a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | some a iha =>
      exact step1 16 28 (.some a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | len a iha =>
      exact step1 5 17 (.len a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | tconst a iha =>
      exact step1 13 25 (.tconst a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | add a b iha ihb =>
      exact step2 10 34 (.add a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | sub a b iha ihb =>
      exact step2 10 34 (.sub a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | and a b iha ihb =>
      exact step2 10 34 (.and a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | lt a b iha ihb =>
      exact step2 11 35 (.lt a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | eqN a b iha ihb =>
      exact step2 15 39 (.eqN a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | pair a b iha ihb =>
      exact step2 18 42 (.pair a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | cons a b iha ihb =>
      exact step2 28 52 (.cons a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | take a b iha ihb =>
      exact step2 19 43 (.take a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | appendL k a b iha ihb =>
      exact step2 37 61 (.appendL k a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | findB k a b iha ihb =>
      exact step2 49 59 (.findB k a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | anyB k a b iha ihb =>
      exact step2 52 59 (.anyB k a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | mapB k a b iha ihb =>
      exact step2 52 64 (.mapB k a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | tget a b iha ihb =>
      exact step2 26 50 (.tget a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | letE a b iha ihb =>
      exact step2 6 6 (.letE a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | ite a b c iha ihb ihc =>
      exact step3 6 18 (.ite a b c) a b c rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb ihc
  | caseOpt a b c iha ihb ihc =>
      exact step3 21 33 (.caseOpt a b c) a b c rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb ihc
  | caseSum a b c iha ihb ihc =>
      exact step3 39 51 (.caseSum a b c) a b c rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb ihc
  | foldrB k a b c iha ihb ihc =>
      exact step3 38 181 (.foldrB k a b c) a b c rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb ihc
  | tset a b c iha ihb ihc =>
      exact step3 52 88 (.tset a b c) a b c rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureAuxExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb ihc

theorem liftCompLen_compilePureAuxComp_le_qf {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {auxT : Ty S₂} (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (E : TEmbed T T')
    (tbl : OpQTbl O₂ T') (stbl : SampQTbl I₂ T') (opL : O₂.Op → ℕ) (sL : ℕ)
    (qL : (withOpQ I₂ E tbl stbl).Tag → ℕ)
    (qOp : O₁.Op → Bool) (tOpL mOpL : O₁.Op → ℕ) (sW : I₁.smp.Samp → ℕ) (qW : I₁.Tag → ℕ)
    (hqOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true)
    (htOp : ∀ o, qOp o = true → tightExprLen opL (M.opMacro o) + 6 ≤ tOpL o)
    (hmOp : ∀ o, liftExprLen tbl opL (fun g => qL (.inl g)) (M.opMacro o) ≤ mOpL o)
    (hsW : ∀ s, liftCompLen I₂ E tbl stbl opL sL qL (M.sampMacro s) ≤ sW s)
    (hqW : ∀ g, liftCompLen I₂ E tbl stbl opL sL qL (M.queryMacro g) ≤ qW g) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      liftCompLen I₂ E tbl stbl opL sL qL (compilePureAuxComp M c) ≤
        qfCompLen qOp tOpL mOpL sW qW c
  | _, _, .ret e => liftExprLen_compilePureAuxExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp e
  | _, _, .bind c k => by
      have hc := liftCompLen_compilePureAuxComp_le_qf M E tbl stbl opL sL qL qOp tOpL mOpL sW qW
        hqOp htOp hmOp hsW hqW c
      have hk := liftCompLen_compilePureAuxComp_le_qf M E tbl stbl opL sL qL qOp tOpL mOpL sW qW
        hqOp htOp hmOp hsW hqW k
      dsimp only [compilePureAuxComp, liftCompLen, qfCompLen]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hb := liftExprLen_compilePureAuxExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp b
      have hc := liftCompLen_compilePureAuxComp_le_qf M E tbl stbl opL sL qL qOp tOpL mOpL sW qW
        hqOp htOp hmOp hsW hqW c
      have hd := liftCompLen_compilePureAuxComp_le_qf M E tbl stbl opL sL qL qOp tOpL mOpL sW qW
        hqOp htOp hmOp hsW hqW d
      dsimp only [compilePureAuxComp, liftCompLen, qfCompLen]
      cases hq : exprQFree qOp b with
      | true =>
          rw [qFree_compilePureAuxExpr M tbl qOp hqOp b hq]; simp only [↓reduceIte]; omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  | _, _, .sample s e => by
      have he := liftExprLen_compilePureAuxExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp e
      have hs := hsW s
      dsimp only [compilePureAuxComp, callMacroAux, liftCompLen, qfCompLen]
      rw [liftCompLen_renameM]; omega
  | _, _, .query g e => by
      have he := liftExprLen_compilePureAuxExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp e
      have hq := hqW g
      dsimp only [compilePureAuxComp, callMacroAux, liftCompLen, qfCompLen]
      rw [liftCompLen_renameM]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have he := liftExprLen_compilePureAuxExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp e
      have hb := liftCompLen_compilePureAuxComp_le_qf M E tbl stbl opL sL qL qOp tOpL mOpL sW qW
        hqOp htOp hmOp hsW hqW b
      dsimp only [compilePureAuxComp, liftCompLen, qfCompLen]
      cases hq : exprQFree qOp e with
      | true =>
          rw [qFree_compilePureAuxExpr M tbl qOp hqOp e hq]; simp only [↓reduceIte]; omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  | _, _, .consumeFirstM _ l p mk => by
      have hl := liftExprLen_compilePureAuxExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp l
      have hp := liftCompLen_compilePureAuxComp_le_qf M E tbl stbl opL sL qL qOp tOpL mOpL sW qW
        hqOp htOp hmOp hsW hqW p
      have hmk := liftExprLen_compilePureAuxExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp mk
      dsimp only [compilePureAuxComp, liftCompLen, qfCompLen]
      cases hql : exprQFree qOp l <;> cases hqmk : exprQFree qOp mk
      · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]; split_ifs <;> omega
      · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]; split_ifs <;> omega
      · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]; split_ifs <;> omega
      · rw [qFree_compilePureAuxExpr M tbl qOp hqOp l hql,
          qFree_compilePureAuxExpr M tbl qOp hqOp mk hqmk]
        simp only [Bool.and_self, ↓reduceIte]; omega
  | _, _, .foldM _ l z f => by
      have hl := liftExprLen_compilePureAuxExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp l
      have hz := liftExprLen_compilePureAuxExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp z
      have hf := liftCompLen_compilePureAuxComp_le_qf M E tbl stbl opL sL qL qOp tOpL mOpL sW qW
        hqOp htOp hmOp hsW hqW f
      dsimp only [compilePureAuxComp, liftCompLen, qfCompLen]
      cases hql : exprQFree qOp l <;> cases hqz : exprQFree qOp z
      · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]; split_ifs <;> omega
      · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]; split_ifs <;> omega
      · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]; split_ifs <;> omega
      · rw [qFree_compilePureAuxExpr M tbl qOp hqOp l hql,
          qFree_compilePureAuxExpr M tbl qOp hqOp z hqz]
        simp only [Bool.and_self, ↓reduceIte]; omega

/-- Small (non-loop) `Comp` control nodes for sharp `substQueryComp` length accounting (`≤ 90 + rCap`
per node instead of `900 + rCap`). -/
@[expose] def compSmallCtrlNodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => 1
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compSmallCtrlNodes c + compSmallCtrlNodes k + 1
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compSmallCtrlNodes b

/-- Loop `Comp` control nodes for sharp `substQueryComp` length accounting (`≤ 900 + rCap` per
node). -/
@[expose] def compLoopCtrlNodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => 0
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compLoopCtrlNodes c + compLoopCtrlNodes k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compLoopCtrlNodes b + 1

theorem compCtrlNodes_eq_small_add_loop {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compCtrlNodes c = compSmallCtrlNodes c + compLoopCtrlNodes c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      have hc := compCtrlNodes_eq_small_add_loop c
      have hk := compCtrlNodes_eq_small_add_loop k
      dsimp only [compCtrlNodes, compSmallCtrlNodes, compLoopCtrlNodes]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      have hb := compCtrlNodes_eq_small_add_loop b
      dsimp only [compCtrlNodes, compSmallCtrlNodes, compLoopCtrlNodes]; omega

theorem compSmallCtrlNodes_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compSmallCtrlNodes (c.renameM ρ) = compSmallCtrlNodes c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ρ, .bind c k | _, _, _, ρ, .ite _ c k | _, _, _, ρ, .caseOpt _ c k
  | _, _, _, ρ, .caseSum _ c k => by
      dsimp only [Comp.renameM, compSmallCtrlNodes]
      rw [compSmallCtrlNodes_renameM _ c, compSmallCtrlNodes_renameM _ k]
  | _, _, _, ρ, .iter _ _ b | _, _, _, ρ, .findM _ _ b | _, _, _, ρ, .anyM _ _ b
  | _, _, _, ρ, .mapM _ _ b | _, _, _, ρ, .consumeFirstM _ _ b _ | _, _, _, ρ, .foldM _ _ _ b =>
      compSmallCtrlNodes_renameM _ b

theorem compLoopCtrlNodes_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compLoopCtrlNodes (c.renameM ρ) = compLoopCtrlNodes c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ρ, .bind c k | _, _, _, ρ, .ite _ c k | _, _, _, ρ, .caseOpt _ c k
  | _, _, _, ρ, .caseSum _ c k => by
      dsimp only [Comp.renameM, compLoopCtrlNodes]
      rw [compLoopCtrlNodes_renameM _ c, compLoopCtrlNodes_renameM _ k]
  | _, _, _, ρ, .iter _ _ b | _, _, _, ρ, .findM _ _ b | _, _, _, ρ, .anyM _ _ b
  | _, _, _, ρ, .mapM _ _ b | _, _, _, ρ, .consumeFirstM _ _ b _ | _, _, _, ρ, .foldM _ _ _ b => by
      dsimp only [Comp.renameM, compLoopCtrlNodes]; rw [compLoopCtrlNodes_renameM _ b]

theorem compSmallCtrlNodes_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compSmallCtrlNodes (compilePureAuxComp M c) =
        compSmallCtrlNodes c +
          compSQWeight (fun s => compSmallCtrlNodes (M.sampMacro s) + 1)
            (fun g => compSmallCtrlNodes (M.queryMacro g) + 1) c
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => by
      dsimp only [compilePureAuxComp, compSmallCtrlNodes, compSQWeight, callMacroAux]
      rw [compSmallCtrlNodes_renameM]; omega
  | _, _, .query g _ => by
      dsimp only [compilePureAuxComp, compSmallCtrlNodes, compSQWeight, callMacroAux]
      rw [compSmallCtrlNodes_renameM]; omega
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [compilePureAuxComp, compSmallCtrlNodes, compSQWeight]
      rw [compSmallCtrlNodes_compilePureAuxComp M c, compSmallCtrlNodes_compilePureAuxComp M k]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [compilePureAuxComp, compSmallCtrlNodes, compSQWeight]
      rw [compSmallCtrlNodes_compilePureAuxComp M b]

theorem compLoopCtrlNodes_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compLoopCtrlNodes (compilePureAuxComp M c) =
        compLoopCtrlNodes c +
          compSQWeight (fun s => compLoopCtrlNodes (M.sampMacro s))
            (fun g => compLoopCtrlNodes (M.queryMacro g)) c
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => by
      dsimp only [compilePureAuxComp, compLoopCtrlNodes, compSQWeight, callMacroAux]
      rw [compLoopCtrlNodes_renameM]
  | _, _, .query g _ => by
      dsimp only [compilePureAuxComp, compLoopCtrlNodes, compSQWeight, callMacroAux]
      rw [compLoopCtrlNodes_renameM]
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [compilePureAuxComp, compLoopCtrlNodes, compSQWeight]
      rw [compLoopCtrlNodes_compilePureAuxComp M c, compLoopCtrlNodes_compilePureAuxComp M k]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [compilePureAuxComp, compLoopCtrlNodes, compSQWeight]
      rw [compLoopCtrlNodes_compilePureAuxComp M b]; omega

private theorem liftExprLen_pair_le' {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (a : Expr O Γ t₁) (b : Expr O Γ t₂) :
    liftExprLen tbl opL qL_op (.pair a b) ≤
      liftExprLen tbl opL qL_op a + liftExprLen tbl opL qL_op b + 42 := by
  cases h : qFree tbl (.pair a b) with
  | true =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      rw [liftExprLen_of_qFree _ _ _ _ h, liftExprLen_of_qFree _ _ _ _ ha,
        liftExprLen_of_qFree _ _ _ _ hb]
      dsimp only [tightExprLen]; omega
  | false =>
      conv_lhs => unfold liftExprLen
      simp only [h, Bool.false_eq_true, ↓reduceIte]; omega

/-- **Split-`ctrlNodes` `substQueryComp` lifted-length bound**: small control nodes pay `90 + rCap`
and only loop control nodes pay `900 + rCap`, saving ~`800k` instructions on `B_fs_u`. -/
theorem liftCompLen_substQueryComp_sharp {S : Sig} {O : Ops S} {ι₁ ι₂ ι' : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {T' : OracleSpec ι'}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂} {rStTy : Ty S}
    (E₁ : TEmbed T₁ T') (E₂ : TEmbed T₂ T') (tbl : OpQTbl O T')
    (stbl₁ : SampQTbl I₁ T') (stbl₂ : SampQTbl I₂ T')
    (hSt1 : ∀ s, (stbl₁ s).isSome = false)
    (opL opW : O.Op → ℕ) (sL : ℕ)
    (qL₁ : (withOpQ I₁ E₁ tbl stbl₁).Tag → ℕ) (qL₂ : (withOpQ I₂ E₂ tbl stbl₂).Tag → ℕ)
    (hqOp : ∀ g, qL₂ (.inl g) = qL₁ (.inl g))
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hMapSamp : ∀ s {Δ} (e : Expr O Δ (I₁.smp.sDom s)),
      liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (mapSamp s e) ≤
        liftExprLen tbl opL (fun g => qL₂ (.inl g)) e + sL + (if qFree tbl e then 0 else 12))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (qCap : I₁.Tag → ℕ)
    (hqImpl : ∀ g, liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (qImpl g) ≤ qCap g)
    (rCap : ℕ) (hr15 : 15 ≤ rCap) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
      {rExpr : Expr O Δ rStTy},
      SmallEnvMap tbl opL opW envMap →
      liftExprLen tbl opL (fun g => qL₂ (.inl g)) rExpr ≤ rCap →
      (c : Comp O I₁ Γ t) →
      liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (substQueryComp mapSamp qImpl envMap rExpr c) ≤
        liftCompLen I₁ E₁ tbl stbl₁ opL sL qL₁ c + compQWeight qCap c +
          9 * compVarCount c + (90 + rCap) * compSmallCtrlNodes c +
          (900 + rCap) * compLoopCtrlNodes c := by
  have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
  intro Γ Δ t envMap rExpr hEnv hrL c
  induction c generalizing Δ with
  | ret e =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes,
      compLoopCtrlNodes]
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap e) rExpr
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    rw [hfn] at hp hrL ⊢; omega
  | bind c k ihc ihk =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes,
      compLoopCtrlNodes]
    have h1 := ihc hEnv hrL
    have h2 := ihk (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero))
      (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    have hS : (90 + rCap) * (compSmallCtrlNodes c + compSmallCtrlNodes k + 1) =
        (90 + rCap) * compSmallCtrlNodes c + (90 + rCap) * compSmallCtrlNodes k + (90 + rCap) := by ring
    have hL : (900 + rCap) * (compLoopCtrlNodes c + compLoopCtrlNodes k) =
        (900 + rCap) * compLoopCtrlNodes c + (900 + rCap) * compLoopCtrlNodes k := by ring
    omega
  | ite b c d ihc ihd =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes,
      compLoopCtrlNodes]
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have h1 := ihc hEnv hrL; have h2 := ihd hEnv hrL
    have hS : (90 + rCap) * (compSmallCtrlNodes c + compSmallCtrlNodes d + 1) =
        (90 + rCap) * compSmallCtrlNodes c + (90 + rCap) * compSmallCtrlNodes d + (90 + rCap) := by ring
    have hL : (900 + rCap) * (compLoopCtrlNodes c + compLoopCtrlNodes d) =
        (900 + rCap) * compLoopCtrlNodes c + (900 + rCap) * compLoopCtrlNodes d := by ring
    rw [hfn, qFree_substExpr tbl hEnv b]; omega
  | caseOpt b c d ihc ihd =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes,
      compLoopCtrlNodes]
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have h1 := ihc hEnv hrL
    have h2 := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr)
      (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    have hS : (90 + rCap) * (compSmallCtrlNodes c + compSmallCtrlNodes d + 1) =
        (90 + rCap) * compSmallCtrlNodes c + (90 + rCap) * compSmallCtrlNodes d + (90 + rCap) := by ring
    have hL : (900 + rCap) * (compLoopCtrlNodes c + compLoopCtrlNodes d) =
        (900 + rCap) * compLoopCtrlNodes c + (900 + rCap) * compLoopCtrlNodes d := by ring
    rw [hfn, qFree_substExpr tbl hEnv b]; omega
  | caseSum b c d ihc ihd =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes,
      compLoopCtrlNodes]
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have h1 := ihc (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr)
      (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    have h2 := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr)
      (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    have hS : (90 + rCap) * (compSmallCtrlNodes c + compSmallCtrlNodes d + 1) =
        (90 + rCap) * compSmallCtrlNodes c + (90 + rCap) * compSmallCtrlNodes d + (90 + rCap) := by ring
    have hL : (900 + rCap) * (compLoopCtrlNodes c + compLoopCtrlNodes d) =
        (900 + rCap) * compLoopCtrlNodes c + (900 + rCap) * compLoopCtrlNodes d := by ring
    rw [hfn, qFree_substExpr tbl hEnv b]; omega
  | sample s e =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes,
      compLoopCtrlNodes]
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    have hms := hMapSamp s (substExpr envMap e)
    have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := I₁.smp.sTy s) rExpr) ≤ rCap := by
      dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := I₁.smp.sTy s) rExpr)
    have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (I₁.smp.sTy s :: Δ) _) = 6 := by
      rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
    simp only [hSt1 s, Bool.false_eq_true, ↓reduceDIte, hfn, qFree_substExpr tbl hEnv e] at *
    omega
  | query g e =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes,
      compLoopCtrlNodes, callBinaryComp]
    rw [liftCompLen_renameM]
    have hp := liftExprLen_pair_le' tbl opL (fun g' => qL₂ (.inl g')) (substExpr envMap e) rExpr
    have he := liftExprLen_substExpr_le tbl opL opW (fun g' => qL₁ (.inl g')) hEnv e
    have hq := hqImpl g
    have h1 : liftExprLen tbl opL (fun g' => qL₂ (.inl g')) (.snd (.var .zero) : Expr O (.prod (I₁.dom g) rStTy :: Δ) _) = 15 := by
      rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
    have h2 : liftExprLen tbl opL (fun g' => qL₂ (.inl g')) (.fst (.var (.succ .zero)) : Expr O (rStTy :: .prod (I₁.dom g) rStTy :: Δ) _) = 15 := by
      rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
    rw [hfn] at hp hrL h1 h2 ⊢; omega
  | iter n e body ih =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes,
      compLoopCtrlNodes]
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap e) rExpr
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    have h1 := ih (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero))
      (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    have hL : (900 + rCap) * (compLoopCtrlNodes body + 1) =
        (900 + rCap) * compLoopCtrlNodes body + (900 + rCap) := by ring
    rw [hfn] at hp hrL ⊢; split_ifs <;> omega
  | foldM K l z f ih =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes,
      compLoopCtrlNodes]
    have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
    have hz := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv z
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap z) rExpr
    have h1 := ih (smallEnvMap_liftEnvFold hEnv) (rExpr := .snd (.var (.succ .zero)))
      (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    have hL : (900 + rCap) * (compLoopCtrlNodes f + 1) =
        (900 + rCap) * compLoopCtrlNodes f + (900 + rCap) := by ring
    rw [hfn] at hp hrL ⊢; split_ifs <;> omega
  | @findM Γ' tElem K l p ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes,
        compLoopCtrlNodes]
      have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) rExpr
      have hn : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) = 4 := by
        rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
      have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
          (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
        have hnq := liftCompLen_substNoQueryComp_le E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL
          qL₁ qL₂ hqOp mapSamp hMapSamp hEnv (.findM (K + 1) l p) hc0
        have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := .opt tElem) rExpr) ≤ rCap := by
          dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := .opt tElem) rExpr)
        have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (.opt tElem :: Δ) (.opt tElem)) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hEqCtrl := compCtrlNodes_eq_small_add_loop p
        have h12 : 12 * compCtrlNodes p ≤ (90 + rCap) * compSmallCtrlNodes p + (900 + rCap) * compLoopCtrlNodes p := by
          rw [hEqCtrl, Nat.mul_add]
          exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
        have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
            (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
        dsimp only [liftCompLen, compVarCount, compCtrlNodes] at hnq
        omega
      · dsimp only [liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) rExpr
        let accTy := Ty.prod (.opt tElem) rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        have hn : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) = 4 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hq0 : qFree tbl (.fst (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) (.opt tElem)) = true := rfl
        have hc1 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.fst (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) (.opt tElem)) = 15 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var (.succ (.succ .zero)) : Expr O (tElem :: tElem :: accTy :: Δ) accTy) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc3 : liftExprLen tbl opL (fun g => qL₂ (.inl g))
            (.pair (.ite (.fst (.var .zero)) (.some (.var (.succ .zero))) .none) (.snd (.var .zero)) :
              Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) accTy) = 80 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
            (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
        rw [hfn] at hp hrL hn; rw [hq0, hc1, hc2, hc3, hfn]; split_ifs <;> omega
  | @anyM Γ' tElem K l p ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes,
        compLoopCtrlNodes]
      have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) rExpr
      have hb : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) = 4 := by
        rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
      have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
          (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
        have hnq := liftCompLen_substNoQueryComp_le E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL
          qL₁ qL₂ hqOp mapSamp hMapSamp hEnv (.anyM (K + 1) l p) hc0
        have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := .bool) rExpr) ≤ rCap := by
          dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := .bool) rExpr)
        have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (.bool :: Δ) .bool) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hEqCtrl := compCtrlNodes_eq_small_add_loop p
        have h12 : 12 * compCtrlNodes p ≤ (90 + rCap) * compSmallCtrlNodes p + (900 + rCap) * compLoopCtrlNodes p := by
          rw [hEqCtrl, Nat.mul_add]
          exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
        have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
            (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
        dsimp only [liftCompLen, compVarCount, compCtrlNodes] at hnq
        omega
      · dsimp only [liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) rExpr
        let accTy := Ty.prod .bool rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        have hb : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) = 4 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hq0 : qFree tbl (.fst (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) .bool) = true := rfl
        have hc1 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.fst (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) .bool) = 15 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var (.succ .zero) : Expr O (tElem :: accTy :: Δ) accTy) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
            (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
        rw [hfn] at hp hrL hb; rw [hq0, hc1, hc2, hfn]; split_ifs <;> omega
  | @mapM Γ' tElem uElem K l f ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes,
        compLoopCtrlNodes]
      have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) rExpr
      have hn : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) = 11 := by
        rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
      have hL : (900 + rCap) * (compLoopCtrlNodes f + 1) =
          (900 + rCap) * compLoopCtrlNodes f + (900 + rCap) := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
        have hnq := liftCompLen_substNoQueryComp_le E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL
          qL₁ qL₂ hqOp mapSamp hMapSamp hEnv (.mapM (K + 1) l f) hc0
        have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := uElem.list) rExpr) ≤ rCap := by
          dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := uElem.list) rExpr)
        have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (uElem.list :: Δ) uElem.list) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hEqCtrl := compCtrlNodes_eq_small_add_loop f
        have h12 : 12 * compCtrlNodes f ≤ (90 + rCap) * compSmallCtrlNodes f + (900 + rCap) * compLoopCtrlNodes f := by
          rw [hEqCtrl, Nat.mul_add]
          exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
        have hL : (900 + rCap) * (compLoopCtrlNodes f + 1) =
            (900 + rCap) * compLoopCtrlNodes f + (900 + rCap) := by ring
        dsimp only [liftCompLen, compVarCount, compCtrlNodes] at hnq
        omega
      · dsimp only [liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) rExpr
        let accTy := Ty.prod uElem.list rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        have hn : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) = 11 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hn2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O (accTy :: Δ) uElem.list) = 11 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc1 : liftExprLen tbl opL (fun g => qL₂ (.inl g))
            (.pair (.cons (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)) :
              Expr O (.prod uElem rStTy :: tElem :: accTy :: Δ) accTy) = 91 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.fst (.var .zero) : Expr O (accTy :: Δ) uElem.list) = 15 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc3 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.cons (.var .zero) (.var (.succ .zero)) : Expr O (uElem :: uElem.list :: accTy :: Δ) uElem.list) = 40 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc4 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.var .zero) (.snd (.var (.succ .zero))) : Expr O (uElem.list :: accTy :: Δ) accTy) = 39 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hqf2 : (qFree tbl (.fst (.var .zero) : Expr O (accTy :: Δ) uElem.list) && qFree tbl (.nil : Expr O (accTy :: Δ) uElem.list)) = true := rfl
        have hL : (900 + rCap) * (compLoopCtrlNodes f + 1) =
            (900 + rCap) * compLoopCtrlNodes f + (900 + rCap) := by ring
        rw [hfn] at hp hrL hn; rw [hc1, hc2, hc3, hc4, hn2, hqf2, hfn]; split_ifs <;> omega
  | @consumeFirstM Γ' tElem K l p mk ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes,
        compLoopCtrlNodes]
      have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil : Expr O Δ (.prod .bool tElem.list)) rExpr
      have h0 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil : Expr O Δ (.prod .bool tElem.list)) = 33 := by
        rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
      have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
          (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]
      split_ifs with hc0
      · dsimp only [liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
        have hnq := liftCompLen_substNoQueryComp_le E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL
          qL₁ qL₂ hqOp mapSamp hMapSamp hEnv (.consumeFirstM (K + 1) l p mk) hc0
        have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := .prod .bool tElem.list) rExpr) ≤ rCap := by
          dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := .prod .bool tElem.list) rExpr)
        have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (.prod .bool tElem.list :: Δ) (.prod .bool tElem.list)) = 6 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hEqCtrl := compCtrlNodes_eq_small_add_loop p
        have h12 : 12 * compCtrlNodes p ≤ (90 + rCap) * compSmallCtrlNodes p + (900 + rCap) * compLoopCtrlNodes p := by
          rw [hEqCtrl, Nat.mul_add]
          exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
        have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
            (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
        dsimp only [liftCompLen, compVarCount, compCtrlNodes] at hnq
        omega
      · dsimp only [liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        let innerTy := Ty.prod .bool tElem.list
        let accTy := Ty.prod innerTy rStTy
        have hmk := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g))
          (smallEnvMap_liftEnvMk3 (y := .prod .bool rStTy) (x := accTy) hEnv) mk
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil : Expr O Δ innerTy) rExpr
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        have h0 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil : Expr O Δ innerTy) = 33 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hq0 : qFree tbl (.fst (.fst (.var (.succ .zero))) : Expr O (tElem :: accTy :: Δ) .bool) = true := rfl
        have hq1 : qFree tbl (.fst (.var .zero) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) .bool) = true := rfl
        have hqf2 : (qFree tbl (.snd (.fst (.var .zero)) : Expr O (accTy :: Δ) tElem.list) && qFree tbl (.nil : Expr O (accTy :: Δ) tElem.list)) = true := rfl
        have hc1 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.fst (.fst (.var (.succ .zero))) : Expr O (tElem :: accTy :: Δ) .bool) = 24 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.pair (.bool true) (.cons (.var .zero) (.snd (.fst (.var (.succ .zero)))))) (.snd (.var (.succ .zero))) : Expr O (tElem :: accTy :: Δ) accTy) = 113 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc3 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.fst (.var .zero) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) .bool) = 15 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc4 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.pair (.bool false) (.cons (.var (.succ .zero)) (.snd (.fst (.var (.succ (.succ .zero))))))) (.snd (.var .zero)) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) accTy) = 113 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc5 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.snd (.fst (.var .zero)) : Expr O (accTy :: Δ) tElem.list) = 24 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc6 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O (accTy :: Δ) tElem.list) = 11 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc7 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.cons (.var .zero) (.var (.succ .zero)) : Expr O (tElem :: tElem.list :: accTy :: Δ) tElem.list) = 40 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc8 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.pair (.fst (.fst (.var (.succ .zero)))) (.var .zero)) (.snd (.var (.succ .zero))) : Expr O (tElem.list :: accTy :: Δ) accTy) = 81 := by
          rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hmkP : liftExprLen tbl opL (fun g => qL₂ (.inl g))
            (.pair (.pair (.bool true) (.cons (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk)
              (.snd (.fst (.var (.succ (.succ .zero))))))) (.snd (.var .zero)) :
              Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) accTy) ≤
            liftExprLen tbl opL (fun g => qL₂ (.inl g)) (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk) + 185 := by
          have ha := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g))
            (.pair (.bool true) (.cons (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk)
              (.snd (.fst (.var (.succ (.succ .zero)))))) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) innerTy)
            (.snd (.var .zero) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) rStTy)
          have hb := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.bool true : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) .bool)
            (.cons (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk)
              (.snd (.fst (.var (.succ (.succ .zero))))) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) tElem.list)
          have hc : liftExprLen tbl opL (fun g => qL₂ (.inl g))
              (.cons (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk)
                (.snd (.fst (.var (.succ (.succ .zero))))) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) tElem.list) ≤
              liftExprLen tbl opL (fun g => qL₂ (.inl g)) (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk) + 76 := by
            cases hqc : qFree tbl (.cons (substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk)
                (.snd (.fst (.var (.succ (.succ .zero))))) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) tElem.list) with
            | true =>
                obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hqc
                rw [liftExprLen_of_qFree _ _ _ _ hqc, liftExprLen_of_qFree _ _ _ _ hqa]
                dsimp only [tightExprLen]; omega
            | false =>
                conv_lhs => unfold liftExprLen
                simp only [hqc, Bool.false_eq_true, ↓reduceIte]
                have htail : liftExprLen tbl opL (fun g => qL₂ (.inl g))
                    (.snd (.fst (.var (.succ (.succ .zero)))) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) tElem.list) = 24 := by
                  rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
                omega
          have hd1 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.bool true : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) .bool) = 4 := by
            rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
          have hd2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.snd (.var .zero) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) rStTy) = 15 := by
            rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
          omega
        have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) =
            (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
        rw [hfn] at hp hrL h0 hmkP
        rw [hq0, hq1, hqf2, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hfn]
        split_ifs <;> omega

end QfAndSplitCtrl

end Computational.Proofs.WordRAM.Session.TightAdviceFig8Core
