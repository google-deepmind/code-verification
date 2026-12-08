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
  intro _ _ e; cases e <;> (dsimp only [exprNodes]; omega)

private theorem exprNodes_le_tightExprLen {S : Sig} {O : Ops S} {opL : O.Op → ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ExprOps (fun o => 1 ≤ opL o) e → exprNodes e ≤ tightExprLen opL e := by
  intro _ _ e h
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => dsimp only [exprNodes, tightExprLen]; omega
  | op _ _ ih => have := ih h.2; have := h.1; dsimp only [exprNodes, tightExprLen]; omega
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => have := ih h; dsimp only [exprNodes, tightExprLen]; omega
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb => have := iha h.1; have := ihb h.2; dsimp only [exprNodes, tightExprLen]; omega
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    have := iha h.1; have := ihb h.2.1; have := ihc h.2.2; dsimp only [exprNodes, tightExprLen]; omega

private theorem compNodes_le_two_tightCompLen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {opL : O.Op → ℕ} {sL : ℕ} {qL : I.Tag → ℕ} (hs : 1 ≤ sL) (hq : ∀ g, 1 ≤ qL g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompOps (fun o => 1 ≤ opL o) c → compNodes c ≤ 2 * tightCompLen opL sL qL c := by
  intro _ _ c h
  induction c with
  | ret e => have := exprNodes_pos e; have := exprNodes_le_tightExprLen e h; dsimp only [compNodes, tightCompLen]; omega
  | sample _ e => have := exprNodes_le_tightExprLen e h; dsimp only [compNodes, tightCompLen]; omega
  | query g e => have := exprNodes_le_tightExprLen e h; have := hq g; dsimp only [compNodes, tightCompLen]; omega
  | bind _ _ ihc ihk => have := ihc h.1; have := ihk h.2; dsimp only [compNodes, tightCompLen]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have := exprNodes_le_tightExprLen b h.1; have := ihc h.2.1; have := ihd h.2.2
    dsimp only [compNodes, tightCompLen]; omega
  | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
    have := exprNodes_le_tightExprLen e h.1; have := ihb h.2; dsimp only [compNodes, tightCompLen]; omega
  | consumeFirstM _ l _ mk ihp =>
    have := exprNodes_le_tightExprLen l h.1; have := ihp h.2.1; have := exprNodes_le_tightExprLen mk h.2.2
    dsimp only [compNodes, tightCompLen]; omega
  | foldM _ l z _ ihf =>
    have := exprNodes_le_tightExprLen l h.1; have := exprNodes_le_tightExprLen z h.2.1; have := ihf h.2.2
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
  all_goals first | cases h | (cases o <;> cases h)

private theorem exprOps_of_qFree_sessTbl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      qFree (sessTbl ℓ Pt emb C K Dh encPt encT decT lam) e = true →
      ExprOps (fun o => 1 ≤ sessOpLenTight o) e := by
  intro _ _ e
  induction e with
  | op o _ iha =>
    intro h; simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨sessTbl_isSome_eq_false_imp_pos emb C K Dh encPt encT decT lam o h.1, iha h.2⟩
  | _ => intro h; simp only [qFree, ExprOps, Bool.and_eq_true] at h ⊢; try tauto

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
  all_goals first | trivial | (cases o <;> trivial)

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
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ iha =>
    cases his : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome with
    | true =>
      dsimp only [liftE]; simp only [his, ↓reduceDIte, CompOps, ExprOps]
      exact ⟨iha, trivial, (exprOps_renameM _ _).2 (sessTbl_post_ops_pos emb C K Dh encPt encT decT lam o his)⟩
    | false =>
      have hoPos := sessTbl_isSome_eq_false_imp_pos emb C K Dh encPt encT decT lam o his
      dsimp only [liftE, guardQ]; simp only [his, Bool.false_eq_true, ↓reduceDIte]
      split_ifs with hq
      · exact exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam _ hq
      · exact ⟨iha, hoPos, trivial⟩
  | _ =>
    dsimp only [liftE, guardQ]; split_ifs with hq
    · exact exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam _ hq
    · simp only [CompOps, ExprOps, compOps_renameM, and_true, *]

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
  intro _ _ c
  have hE := fun {Γ' t'} (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t') =>
    compOps_liftE_sessTbl I E emb stbl C K Dh encPt encT decT lam e
  have hQ := fun {Γ' t'} (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t') =>
    exprOps_of_qFree_sessTbl emb C K Dh encPt encT decT lam e
  induction c with
  | ret e => exact hE e
  | bind _ _ ihc ihk => exact ⟨ihc, ihk⟩
  | sample s e =>
    dsimp only [liftC]; by_cases hs : (stbl s).isSome = true
    · simp only [hs, ↓reduceDIte]
      cases hq : qFree (sessTbl ℓ Pt emb C K Dh encPt encT decT lam) e with
      | true => simp only [↓reduceIte, CompOps]; exact hQ e hq
      | false => simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps]; exact ⟨hE e, trivial⟩
    · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceDIte]
      cases hq : qFree (sessTbl ℓ Pt emb C K Dh encPt encT decT lam) e with
      | true => simp only [↓reduceIte, CompOps]; exact hQ e hq
      | false => simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps]; exact ⟨hE e, trivial⟩
  | query _ e =>
    dsimp only [liftC]
    cases hq : qFree (sessTbl ℓ Pt emb C K Dh encPt encT decT lam) e with
    | true => simp only [↓reduceIte, CompOps]; exact hQ e hq
    | false => simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps]; exact ⟨hE e, trivial⟩
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    dsimp only [liftC]; split_ifs with hq
    · exact ⟨hQ b hq, ihc, ihd⟩
    · exact ⟨hE b, trivial, (compOps_renameM _ _).2 ihc, (compOps_renameM _ _).2 ihd⟩
  | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
    dsimp only [liftC]; split_ifs with hq
    · exact ⟨hQ e hq, ihb⟩
    · exact ⟨hE e, trivial, (compOps_renameM _ _).2 ihb⟩
  | consumeFirstM _ l _ mk ihp =>
    dsimp only [liftC]; split_ifs with hq
    · exact ⟨hQ l (Bool.and_eq_true_iff.mp hq).1, ihp, hQ mk (Bool.and_eq_true_iff.mp hq).2⟩
    · simp only [CompOps, ExprOps, compOps_renameM, hE l, hE mk, ihp, and_true]
  | foldM _ l z _ ihf =>
    dsimp only [liftC]; split_ifs with hq
    · exact ⟨hQ l (Bool.and_eq_true_iff.mp hq).1, hQ z (Bool.and_eq_true_iff.mp hq).2, ihf⟩
    · exact ⟨hE l, (compOps_renameM _ _).2 (hE z), trivial, trivial, (compOps_renameM _ _).2 ihf⟩

private theorem compOps_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {P : O.Op → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      CompOps P c → CompOps P (dropSamplePtC c h) := by
  intro _ _ c h hc
  induction c with
  | ret _ | query _ _ => exact hc
  | sample s _ =>
    rcases s with _ | _ | (_ | _ | _ | _)
    · exact hc
    · exact hc
    · exact hc
    · exact hc
    · exact hc
    · exact nomatch h
  | bind _ _ ih1 ih2 => exact ⟨ih1 (Bool.and_eq_true_iff.mp h).1 hc.1, ih2 (Bool.and_eq_true_iff.mp h).2 hc.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨hc.1, ih1 (Bool.and_eq_true_iff.mp h).1 hc.2.1, ih2 (Bool.and_eq_true_iff.mp h).2 hc.2.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih => exact ⟨hc.1, ih h hc.2⟩
  | consumeFirstM _ _ _ _ ih => exact ⟨hc.1, ih h hc.2.1, hc.2.2⟩
  | foldM _ _ _ _ ih => exact ⟨hc.1, hc.2.1, ih h hc.2.2⟩

private theorem compOps_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {P : O.Op → Prop} (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompOps P c → CompOps P (reSampC f c) := by
  intro _ _ c hc
  induction c <;> simp only [reSampC, CompOps] at hc ⊢ <;> tauto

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

private theorem dynSm_des_split {ℓ : ℕ} {Pt : Type} (t : Ty (atomicSig ℓ Pt))
    (P : Ty (atomicSig ℓ Pt) → Prop)
    (hU : P .unit) (hB : P .bool) (hD : P (dynInTy .unit))
    (hO : ∀ t, t ≠ .unit → t ≠ .bool → t ≠ dynInTy .unit → P t) : P t := by
  by_cases h1 : t = .unit; · exact h1 ▸ hU
  by_cases h2 : t = .bool; · exact h2 ▸ hB
  by_cases h3 : t = dynInTy .unit; · exact h3 ▸ hD
  exact hO t h1 h2 h3

private theorem dynSm_desLen_base {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) :
    phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial ≤ 2200 ∧
    phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ≤ 2200 ∧
    phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ ≤ 2200 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .unit trivial)).le.trans ?_
    dsimp only [sLayPtPlainLen]; omega
  · refine (congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .bool trivial)).le.trans ?_
    dsimp only [sLayPtPlainLen]; omega
  · refine (congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 (dynInTy .unit)
      ⟨⟨trivial, trivial⟩, trivial⟩)).le.trans ?_
    dsimp only [dynInTy, IdsT, IdKey, sLayPtPlainLen, aSortDesLen]; omega

private theorem dynFig8SmCodecCode_des_other {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) {t : Ty (atomicSig ℓ Pt)} (h1 : t ≠ .unit) (h2 : t ≠ .bool) (h3 : t ≠ dynInTy .unit) :
    (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS).des t = fig8SmQDesCode (ℓ := ℓ) (Pt := Pt) w hw0 ∧
    (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS).desLen t = fig8SmQDesLen (ℓ := ℓ) (Pt := Pt) w hw0 := by
  constructor <;> (dsimp only [dynFig8SmCodecCode]; split <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl)

private theorem dynFig8SmDFCodecCode_des_other {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) {t : Ty (atomicSig ℓ Pt)} (h1 : t ≠ .unit) (h2 : t ≠ .bool) (h3 : t ≠ dynInTy .unit) :
    (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS).des t = fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w hw0 ∧
    (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS).desLen t = fig8SmDFQDesLen (ℓ := ℓ) (Pt := Pt) w hw0 := by
  constructor <;> (dsimp only [dynFig8SmDFCodecCode]; split <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl)

private theorem dynFig8SmCodecCode_small' {ℓ w tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS) N := by
  refine ⟨fun t o ho => ?_, (fig8SmCodecCode_small (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN).2⟩
  by_cases h1 : t = .unit; · subst h1; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
  by_cases h2 : t = .bool; · subst h2; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
  by_cases h3 : t = dynInTy .unit
  · subst h3; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
  obtain ⟨hd, hl⟩ := dynFig8SmCodecCode_des_other (tD := tD) (tS := tS) hw0 h1 h2 h3
  rw [hd]; rw [hl] at ho; exact sp_fig8SmQDesCode hw0 hwN h512 hPtN hℓN o ho

private theorem dynFig8SmCodecCode_desLen_le' {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS).desLen t ≤ 2200 := by
  obtain ⟨hU, hB, hD⟩ := dynSm_desLen_base (ℓ := ℓ) (Pt := Pt) hw0
  exact dynSm_des_split t (fun t => (dynFig8SmCodecCode w hw0 tD tS).desLen t ≤ 2200) hU hB hD
    (fun t h1 h2 h3 => by
      rw [(dynFig8SmCodecCode_des_other (tD := tD) (tS := tS) hw0 h1 h2 h3).2]
      exact fig8SmDesLen_le (ℓ := ℓ) (Pt := Pt) hw0 (.sum .unit .unit))

private theorem dynFig8SmDFCodecCode_small' {ℓ w tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS) N := by
  refine ⟨fun t o ho => ?_, (fig8SmDFCodecCode_small (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN).2⟩
  by_cases h1 : t = .unit; · subst h1; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
  by_cases h2 : t = .bool; · subst h2; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
  by_cases h3 : t = dynInTy .unit
  · subst h3; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
  obtain ⟨hd, hl⟩ := dynFig8SmDFCodecCode_des_other (tD := tD) (tS := tS) hw0 h1 h2 h3
  rw [hd]; rw [hl] at ho; exact sp_fig8SmDFQDesCode hw0 hwN h512 hPtN hℓN o ho

private theorem dynFig8SmDFCodecCode_desLen_le' {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS).desLen t ≤ 3600 := by
  obtain ⟨hU, hB, hD⟩ := dynSm_desLen_base (ℓ := ℓ) (Pt := Pt) hw0
  exact dynSm_des_split t (fun t => (dynFig8SmDFCodecCode w hw0 tD tS).desLen t ≤ 3600)
    (hU.trans (by omega)) (hB.trans (by omega)) (hD.trans (by omega))
    (fun t h1 h2 h3 => by
      rw [(dynFig8SmDFCodecCode_des_other (tD := tD) (tS := tS) hw0 h1 h2 h3).2]
      exact fig8SmDFDesLen_le (ℓ := ℓ) (Pt := Pt) hw0 (.sum .unit .unit))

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
  have hHB_hmax : fig8HB ℓ n ≤ Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q := Nat.le_add_right _ _
  have hHB : dynFig8HB ℓ n ≤ 2 ^ 192 := (hHB_hmax.trans (Nat.le_add_right _ _)).trans htot
  have hFB : dynFig8FB ℓ n ≤ 2 ^ 192 := (Nat.le_add_right (fig8FB ℓ n) (2 ^ 36)).trans hHB
  have hQM : sessQueryMaxF8 ℓ n ≤ fig8HB ℓ n := by dsimp only [fig8HB, fig8FB]; omega
  have hTS : 48 * ℓ + 2 ^ 28 * (q + 2) ≤ fig8TS ℓ w n q := by
    dsimp only [fig8TS, fig8StepTS]
    have hk : 0 < 2 * (9 * w + 160) := by omega
    exact (Nat.le_mul_of_pos_left _ hk).trans (by omega)
  have hBound : sessQueryMaxF8 ℓ n + (48 * ℓ + 2 ^ 28 * (q + 2)) ≤ 2 ^ 192 :=
    (Nat.add_le_add hQM hTS).trans ((Nat.add_le_add_right hHB_hmax _).trans htot)
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  refine ⟨hFB, hHB, fun g₀ => le_trans ?_ hBound, fun g₀ => le_trans ?_ hBound⟩
  · clear hWin hW hfit hw2 htot hHB_hmax hHB hFB hQM hTS hBound
    cases g₀ <;> dsimp only [fsAnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega
  · clear hWin hW hfit hw2 htot hHB_hmax hHB hFB hQM hTS hBound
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
  have hD : outerDFDelta ℓ n q ≤ (q + 2) * outerDFDelta ℓ n q := Nat.le_mul_of_pos_left _ (by omega)
  have hHD : outerHB ℓ n + outerDFDelta ℓ n q ≤ 2 ^ 192 := by unfold Hmax at htot; omega
  have hDl : 4096 * ℓ + 35 * (2 ^ 40 * (q + 2)) ≤ outerDFDelta ℓ n q := by
    dsimp only [outerDFDelta, outerDFTD, outerPhaseCostCap]; omega
  have hHB : outerHB ℓ n ≤ 2 ^ 192 := le_trans (Nat.le_add_right _ _) hHD
  refine ⟨le_trans (by dsimp only [outerHB]; omega) hHB, hHB, fun g₀ => ?_⟩
  have hBound : sessQueryMaxF8 ℓ n + (4096 * ℓ + 35 * (2 ^ 40 * (q + 2))) ≤ 2 ^ 192 :=
    (Nat.add_le_add (by dsimp only [outerHB, outerFB]; omega) hDl).trans hHD
  refine le_trans ?_ hBound
  clear hWin hW hfit hw2 htot hD hHD hDl hHB hBound
  cases g₀ <;> dsimp only [fig8DFAnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega

private theorem sessBase_qc_wordBounds {ℓ w ptBits : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBits ≤ 512) :
    w ≤ 2 ^ 192 ∧ (512 : ℕ) ≤ 2 ^ 192 ∧ ptBits ≤ 2 ^ 192 ∧ 8 * ℓ ≤ 2 ^ 192 := by
  have h512 : (512 : ℕ) ≤ 2 ^ 192 := by norm_num
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  exact ⟨hWin.2.trans (by norm_num), h512, hPt.trans h512, by omega⟩

private theorem capAt_le_192 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hℓ : ℓ < 10 ^ 6)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) :
    (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) ≤ 2 ^ 192 := by
  cases sessOpOfBaseTag g with
  | none => exact Nat.zero_le _
  | some o => exact sessOpAnsCap_le_192 hℓ o

theorem ckaQC_caps_tight {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := sessBase_qc_wordBounds hWin hℓ hPt
  let capFor (g : (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)).Tag) : ℕ :=
    match g with | .inr (.inr _) => ckaPrngAnsCap | _ => match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  have hcapFor : ∀ g, capFor g ≤ 2 ^ 192 := by
    rintro (g₁ | (g₂ | _))
    · exact capAt_le_192 hℓ (.inl g₁)
    · exact capAt_le_192 hℓ (.inr (.inl g₂))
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
        ckaPrngAnsCap) :=
  ckaQC_caps_tight hWin hℓ hPt C K Dh encPt encT decT lam

theorem prngQC_caps_tight {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := sessBase_qc_wordBounds hWin hℓ hPt
  let capFor (g : (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)).Tag) : ℕ :=
    match g with | .inr (.inr _) => ckaPrngAnsCap | _ => match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  have hcapFor : ∀ g, capFor g ≤ 2 ^ 192 := by
    rintro (g₁ | (g₂ | _))
    · exact capAt_le_192 hℓ (.inl g₁)
    · exact capAt_le_192 hℓ (.inr (.inl g₂))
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
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := sessBase_qc_wordBounds hWin hℓ hPt
  have hfsCap : fsCapNat ≤ 2 ^ 192 := by dsimp only [fsCapNat]; norm_num
  obtain ⟨_, _, hfsAns, _⟩ := fig8_hWidth_consequences_tight hWin hℓ hW
  let capAt (g : (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, ⟨fun g => ?_⟩⟩
  · exact (fsSessQueryCode_tight_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN (capAt_le_192 hℓ g) hfsAns hfsCap).primW g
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
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := sessBase_qc_wordBounds hWin hℓ hPt
  have hf8Cap : fig8CapNat ≤ 2 ^ 192 := by dsimp only [fig8CapNat]; norm_num
  obtain ⟨_, _, _, hf8Ans⟩ := fig8_hWidth_consequences_tight hWin hℓ hW
  let capAt (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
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
      (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN (capAt_le_192 hℓ g) hf8Ans hf8Cap).primW g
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
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := sessBase_qc_wordBounds hWin hℓ hPt
  have hf8Cap : fig8CapNat ≤ 2 ^ 192 := by dsimp only [fig8CapNat]; norm_num
  obtain ⟨_, _, hdfAns⟩ := outerDF_hWidth_consequences_tight (qep := qep) hWin hℓ hW
  let capFor (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag) : ℕ :=
    match g with | .inr (.inr g₀) => fig8DFAnsCap ℓ q n g₀ | _ => match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  have hcapFor : ∀ g, capFor g ≤ 2 ^ 192 := by
    rintro (g₁ | (g₂ | g₀))
    · exact capAt_le_192 hℓ (.inl g₁)
    · exact capAt_le_192 hℓ (.inr (.inl g₂))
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
    · have hc := dfChalQC_tight_fields (ℓ := ℓ) (Pt := Pt) hw0 (fig8DFAnsCap ℓ q n) fig8CapNat g₀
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

private theorem compileDynFig8Core_tight {ℓ w Lcap WopCap litCap capB capL cP desMax fb hb dst xI xS xF : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (chalLen : I.Tag → ℕ) (hChalPos : ∀ g, 1 ≤ chalLen g)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd (dynInTy .unit) .unit .bool .bool)
    (cc : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode (atomicSig ℓ Pt))
    (hSmall : RedOps (fun o => fig8SmallHmacOpB o = true) R₀)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc)
    (hQLBy : QueryLBy
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
      (sessBaseTagLenSharp chalLen)
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        (clampQueryCode sessSmallTag qc)))
    (hCCSmall : CodecSmall cc (2 ^ 192))
    (hFB : fb ≤ 2 ^ 192) (hHB : hb ≤ 2 ^ 192)
    (hDesLe : ∀ t, cc.desLen t ≤ desMax) (hSerLe : ∀ t, cc.serLen t ≤ 2000)
    (hDesCP : desMax + 2015 ≤ cP) (hDesBig : desMax ≤ 10000)
    (hCPN : cP ≤ 10000) (hDst : dst ≤ 4)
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
    (hCapL : 3 * (cP + 1) + Lcap ≤ capL)
    (hCapB : 1206 + 434 * (3 * (cP + 1) + Lcap) + (litCap + WopCap) ≤ capB) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
    let R_re := reSampR f RL
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let EC_c := reSampEC f (sessBaseExtCodeC w hw0 (clampQueryCode sessSmallTag qc))
    Red1StaticCap capB capL (compileRedB 35 w E_sess EC_c R_re
      (nativeRC E_sess EC_re R_re cc fb hb dst xI xS xF)) := by
  let hw0 := pos_of_ramWordWindow hWin
  let N : ℕ := 2 ^ 192
  have hw64 : 64 ≤ w := hWin.1
  obtain ⟨hwN, hN512, _, _⟩ := sessBase_qc_wordBounds hWin hℓ hPt
  have hN15 : 15 ≤ N := by dsimp only [N]; norm_num
  have hN193 : N ≤ 2 ^ 193 := by dsimp only [N]; norm_num
  have hcap : wordCap w ≤ N := by
    dsimp only [wordCap, N]; have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2; omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let RS := fig8ToSessOps K decT R₀
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I RS
  let R_re := reSampR f RL
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let qcC := clampQueryCode sessSmallTag qc
  let EC_c := reSampEC f (sessBaseExtCodeC w hw0 qcC)
  let rc := nativeRC E_sess EC_re R_re cc fb hb dst xI xS xF
  have hSm := reSamp_liftFig8_queriesIn_small f hSmall
  have hEopL := sessPureExtCode_extOpLen (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hw64
  have hEW := sessPureExtCode_extWOp_tight (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hw64 hN15 hwN
  have hECW : ExtWC N EC_c := by
    dsimp only [EC_c]; rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtWC _ _ concreteCompMapCfmCode (by omega)
      (sessBaseSampCode_W hw0 (by omega) hcap hN512)
      (clampQueryCode_queryW sessSmallTag _ hQC.qW) (concreteCompMapCfmCode_W (by omega))
  have hECLBy : ExtCodeCLBy (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      75 (sessBaseTagLenSharp chalLen) EC_c := by
    dsimp only [EC_c]; rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtCodeC_extCodeCLBy _ _ (sessBaseSampCode_L (by omega) (by decide : 75 ≤ 75)) hQLBy
  have hLenPhase : ∀ {Γ t} (c : Comp _ (withAtomicSmp I) Γ t) (hno : _),
      tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen)
          (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) hno)) ≤
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) c := fun c hno =>
    le_of_eq_of_le
      ((TightAdviceCore.tightCompLen_reSampC f sessOpLenTight 75 (sessBaseTagLenSharp chalLen) _).trans
        (TightAdviceCore.tightCompLen_dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) _ hno))
      (tightCompLen_liftC_le _ _ _ _ sessOpLenTight 75 (sessBaseTagLenSharp chalLen)
        (sessTbl_postLen6 _ sessOpLenTight) c)
  have hTI : tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R_re.init ≤
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.init := by
    dsimp only [R_re, reSampR, RL, liftSessBaseRed, liftRed]
    exact hLenPhase RS.init (Computational.Proofs.WordRAM.Session.Fig8Compile.noSamplePt_liftC W I _ RS.init)
  have hTH : tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R_re.handle ≤
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.handle := by
    dsimp only [R_re, reSampR, RL, liftSessBaseRed, liftRed]
    exact hLenPhase RS.handle (Computational.Proofs.WordRAM.Session.Fig8Compile.noSamplePt_liftC W I _ RS.handle)
  have hTF : tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R_re.finish ≤
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.finish := by
    dsimp only [R_re, reSampR, RL, liftSessBaseRed, liftRed]
    exact hLenPhase RS.finish (Computational.Proofs.WordRAM.Session.Fig8Compile.noSamplePt_liftC W I _ RS.finish)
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
        compOpW (sessOpWTight ℓ) c := fun c hno =>
    le_of_eq_of_le
      ((TightAdviceCore.compOpW_reSampC f (sessOpWTight ℓ) _).trans
        (TightAdviceCore.compOpW_dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessOpWTight ℓ) _ hno))
      (compOpW_liftC_le _ _ _ _ (sessOpWTight ℓ) (sessTbl_postOpW0 _ (sessOpWTight ℓ)) c)
  have hWI : compOpW (sessOpWTight ℓ) R_re.init ≤ compOpW (sessOpWTight ℓ) RS.init := by
    dsimp only [R_re, reSampR, RL, liftSessBaseRed, liftRed]
    exact hWopPhase RS.init (Computational.Proofs.WordRAM.Session.Fig8Compile.noSamplePt_liftC W I _ RS.init)
  have hWH : compOpW (sessOpWTight ℓ) R_re.handle ≤ compOpW (sessOpWTight ℓ) RS.handle := by
    dsimp only [R_re, reSampR, RL, liftSessBaseRed, liftRed]
    exact hWopPhase RS.handle (Computational.Proofs.WordRAM.Session.Fig8Compile.noSamplePt_liftC W I _ RS.handle)
  have hWF : compOpW (sessOpWTight ℓ) R_re.finish ≤ compOpW (sessOpWTight ℓ) RS.finish := by
    dsimp only [R_re, reSampR, RL, liftSessBaseRed, liftRed]
    exact hWopPhase RS.finish (Computational.Proofs.WordRAM.Session.Fig8Compile.noSamplePt_liftC W I _ RS.finish)
  have hL' : liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.init +
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.handle +
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.finish ≤ Lcap := hL
  have hWop' : compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish ≤ WopCap := hWop
  have hLitRe : compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ litCap := by
    dsimp only [R_re, reSampR]
    rw [TightAdviceCore.compLitW_reSampC, TightAdviceCore.compLitW_reSampC, TightAdviceCore.compLitW_reSampC]
    exact hLit
  have hTagPos := sessBaseTagLenSharp_pos (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) chalLen hChalPos
  have hReqOf : ∀ {Γ t} (c : Comp _ (withAtomicSmp I) Γ t) (hno : _),
      tightCompLen (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen)
          (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) hno)) ≤ Lcap →
      compReq E_sess EC_c
          (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) hno)) ≤ 32 * (2 * Lcap) := by
    intro Γ t c hno htc
    rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E_sess]
    refine (sess_compReq_le_nodes hw64 (by decide : 7 ≤ 32) qc hQC.qR _).trans
      (Nat.mul_le_mul_left 32 ?_)
    exact (compNodes_le_two_tightCompLen
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (sL := 75) (qL := sessBaseTagLenSharp chalLen) (by omega) hTagPos _
      (compOps_reSampC f _ (compOps_dropSamplePtC _ hno (compOps_liftC_sessTbl _ _ _ _ C K Dh encPt encT decT lam c)))).trans
      (Nat.mul_le_mul_left 2 htc)
  have hReqI : compReq E_sess EC_c R_re.init ≤ 32 * (2 * Lcap) := by
    dsimp only [R_re, reSampR, RL, liftSessBaseRed, liftRed] at hTI ⊢
    exact hReqOf RS.init (Computational.Proofs.WordRAM.Session.Fig8Compile.noSamplePt_liftC W I _ RS.init) (by omega)
  have hReqH : compReq E_sess EC_c R_re.handle ≤ 32 * (2 * Lcap) := by
    dsimp only [R_re, reSampR, RL, liftSessBaseRed, liftRed] at hTH ⊢
    exact hReqOf RS.handle (Computational.Proofs.WordRAM.Session.Fig8Compile.noSamplePt_liftC W I _ RS.handle) (by omega)
  have hReqF : compReq E_sess EC_c R_re.finish ≤ 32 * (2 * Lcap) := by
    dsimp only [R_re, reSampR, RL, liftSessBaseRed, liftRed] at hTF ⊢
    exact hReqOf RS.finish (Computational.Proofs.WordRAM.Session.Fig8Compile.noSamplePt_liftC W I _ RS.finish) (by omega)
  have hBigN : 1 + 10000 + 5 + 10 ^ 10 + 7 + 2 + 2000 ≤ N := by dsimp only [N]; norm_num
  have hReqN : 4 + 32 * (2 * 10 ^ 10) ≤ N := by dsimp only [N]; norm_num
  have hpcCaps := nativeRC_pcCaps (cP := cP) (dst := dst) (xI := xI) (xS := xS) (xF := xF)
    hN15 E_sess EC_re R_re cc hCCSmall hFB hHB (by dsimp only [N]; omega)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; linarith)
    (by have := hDesLe Cd.Q; have := hSerLe Cd.R; linarith)
    (by have := hDesLe .bool; have := hSerLe .bool; linarith)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; rw [hLenI_eq]; omega)
    (by have := hDesLe Cd.Q; have := hSerLe Cd.R; rw [hLenH_eq]; omega)
    (by have := hDesLe .bool; have := hSerLe .bool; rw [hLenF_eq]; omega)
  exact compileRedB_tight_cap (N := N) (cP := cP) (Lbody := Lcap) (Wtot := litCap + WopCap)
    E_sess EC_c R_re rc hN15 hN193 hwN hEW hECW hpcCaps
    ⟨by change dst + compReq E_sess EC_c R_re.init ≤ N; dsimp only [N]; omega,
     by change dst + compReq E_sess EC_c R_re.handle ≤ N; dsimp only [N]; omega,
     by change dst + compReq E_sess EC_c R_re.finish ≤ N; dsimp only [N]; omega⟩
    (by omega) (by omega) (by dsimp only [N]; omega) hCapL hCapB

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
  obtain ⟨hwN, hN512, hPtN, hℓN⟩ := sessBase_qc_wordBounds hWin hℓ hPt
  obtain ⟨hFB, hHB, _, _⟩ := fig8_hWidth_consequences_tight hWin hℓ hW
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
  let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n_red) (fig8StepTS ℓ w n_red q)
  have hTeq : compileDynFig8Red C K Dh encPt encT decT lam I w hw0 n_red q qc R₀ xS =
      compileRedB 35 w E_sess (reSampEC f (sessBaseExtCodeC w hw0 (clampQueryCode sessSmallTag qc)))
        (reSampR f RL) (nativeRC E_sess (reSampEC f (sessBaseExtCodeC w hw0 qc)) (reSampR f RL) cc
          (dynFig8FB ℓ n_red) (dynFig8HB ℓ n_red) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF) := by
    dsimp only [compileDynFig8Red, compileFig8Adv, compileSessAdv, mkDynFig8RedParams, mkSessRedParams]
    rw [← nativeRC_reSampR f E_sess (sessBaseExtCodeC w hw0 qc) RL cc
      (dynFig8FB ℓ n_red) (dynFig8HB ℓ n_red) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF,
      ← compileRedB_reSampR f 35 w E_sess (sessBaseExtCodeC w hw0 qc) RL]
    exact compileRedB_clampQueryCode_eq hw0 sessSmallTag qc E_sess (reSampR f RL) _
      (reSamp_liftFig8_queriesIn_small f hSmall)
  rw [hTeq]
  exact compileDynFig8Core_tight (cP := 4300) (desMax := 2200) hWin hℓ hPt C K Dh encPt encT decT
    lam I qc chalLen hChalPos R₀ cc hSmall hQC hQLBy
    (dynFig8SmCodecCode_small' hw0 hwN hN512 hPtN hℓN) hFB hHB
    (fun t => dynFig8SmCodecCode_desLen_le' hw0 t) (fun t => fig8SmSerLen_le (w := w) t)
    (by decide) (by decide) (by decide) (by decide) hL hWop hLit hLN hCapL hCapB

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
  obtain ⟨hwN, hN512, hPtN, hℓN⟩ := sessBase_qc_wordBounds hWin hℓ hPt
  obtain ⟨hFB, hHB, _⟩ := outerDF_hWidth_consequences_tight (qep := qep) hWin hℓ hW
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
  let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q)
  have hTeq : compileDynOuterDFRed C K Dh encPt encT decT lam I w hw0 n_red q qc R₀ =
      compileRedB 35 w E_sess (reSampEC f (sessBaseExtCodeC w hw0 (clampQueryCode sessSmallTag qc)))
        (reSampR f RL) (nativeRC E_sess (reSampEC f (sessBaseExtCodeC w hw0 qc)) (reSampR f RL) cc
          (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF) := by
    dsimp only [compileDynOuterDFRed, compileFig8Adv, compileSessAdv, mkDynOuterDFRedParams, mkSessRedParams]
    rw [← nativeRC_reSampR f E_sess (sessBaseExtCodeC w hw0 qc) RL cc
      (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF,
      ← compileRedB_reSampR f 35 w E_sess (sessBaseExtCodeC w hw0 qc) RL]
    exact compileRedB_clampQueryCode_eq hw0 sessSmallTag qc E_sess (reSampR f RL) _
      (reSamp_liftFig8_queriesIn_small f hSmall)
  rw [hTeq]
  exact compileDynFig8Core_tight (cP := 5700) (desMax := 3600) hWin hℓ hPt C K Dh encPt encT decT
    lam I qc chalLen hChalPos R₀ cc hSmall hQC hQLBy
    (dynFig8SmDFCodecCode_small' hw0 hwN hN512 hPtN hℓN) hFB hHB
    (fun t => dynFig8SmDFCodecCode_desLen_le' hw0 t) (fun t => fig8SmSerLen_le (w := w) t)
    (by decide) (by decide) (by decide) (by decide) hL hWop hLit hLN hCapL hCapB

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

private theorem compLitW_dynPureAuxInit_le {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface (atomicSig ℓ Pt) T₂}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O₂ I₂ [.unit] t) :
    compLitW (dynPureAuxInit c) ≤ compLitW c := by
  cases c with
  | bind c₁ _ =>
    cases c₁ with
    | ret _ => dsimp only [dynPureAuxInit]; unfold dynPureAuxBind; split <;> (simp only [compLitW, exprLitW, Expr.v0, compLitW_renameM]; omega)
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
  have hs := h.2.1; simp only [CostedReduction.size, reductionSizeBudget] at hs
  have := compLitW_le_four_size R.init; have := compLitW_le_four_size R.handle; have := compLitW_le_four_size R.finish
  dsimp only [fig8SrcNodes]; omega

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
            (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT)) c))) = true),
      compLitW (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ h) ≤
        3 * compLitW c := fun c h =>
    le_of_eq_of_le (TightAdviceCore.compLitW_dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ h)
      ((compLitW_liftC_le _ _ _ _ (sessTbl_post_litW_zero _ C K Dh encPt encT decT lam) _).trans
        (by rw [TightAdviceCore.compLitW_inlOpsC, TightAdviceCore.compLitW_inlOpsC]))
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
  have h1 := liftSessBaseRed_fig8_litW_le (K := K) (decT := decT) (W := W) (I := I) (dynFig8SingleRed R_stat)
  have hI := compLitW_dynPureAuxInit_le R_stat.init
  dsimp only [dynFig8SingleRed, Computational.Proofs.WordRAM.Session.DynIdsCompile.mkInitOnlyDynRed] at h1 ⊢; omega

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
  have hGe : ∀ {Γ' t'} (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ' t'),
      exprLitW e ≤ exprLitW (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB e) := by
    intro _ _ e
    induction e with
    | op o _ iha => rcases o with _ | (_ | _) <;> exact iha
    | _ => dsimp only [instDynExpr, exprLitW]; omega
  have hLit0 : ∀ {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) Γ t),
      compLitW (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) ≤
        compLitW (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB c) := by
    intro _ _ c
    rw [compLitW_elimDynComp_eq' (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) (fun _ => rfl) (fun _ => rfl) c]
    induction c with
    | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
      have := hGe l; have := hGe mk; dsimp only [instDynComp, compLitW]; omega
    | _ =>
      try have := hGe ‹Expr _ _ _›
      dsimp only [instDynComp, compLitW]; omega
  have hI := hLit0 R_ext.init; have hH := hLit0 R_ext.handle; have hF := hLit0 R_ext.finish
  have hR : compLitW (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).init +
      compLitW (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).handle +
      compLitW (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).finish =
      compLitW (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init) +
      compLitW (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle) +
      compLitW (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish) := by
    simp only [elimDynRed, compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compLitW_renameM]; omega
  have h3 : 12 * fig8SrcNodes = 210763776 := by dsimp only [fig8SrcNodes]; norm_num
  dsimp only [instDynRed] at h2; omega

theorem compOpW_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opW : (Ops.sum O₁ O₂).Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      compOpW opW (inlOpsC (O₂ := O₂) c) = compOpW (fun o => opW (.inl o)) c :=
  TightAdviceCore.compOpW_inlOpsC opW

private theorem macroExprLen_inlOps_fig8_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      macroExprLen sharpOpMacroLDyn
          (inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K)
            (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT)) e)) =
        macroExprLen fig8SharpOpMacroLDyn e := by
  intro _ _ e
  induction e with
  | op o _ iha => rcases o with (p | (⟨⟩ | o)) | o <;> exact congrArg (· + _) iha
  | _ => simp_all only [inlOpsE, macroExprLen]

private theorem liftCompLen_le_macroCompLen_gen {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (opL : O.Op → ℕ) (sL : ℕ) (qL : (withOpQ I E tbl stbl).Tag → ℕ)
    (opM : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    (hOp : ∀ o, liftOpMacroL tbl opL (fun g => qL (.inl g)) o ≤ opM o)
    (hS : ∀ s, liftSampMacroL stbl sL (fun s' => qL (.inr (.inl s'))) s ≤ sW s)
    (hQ : ∀ g, liftQueryMacroL (fun g' => qL (.inr (.inr g'))) g ≤ qW g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      liftCompLen I E tbl stbl opL sL qL c ≤ macroCompLen opM sW qW c := by
  intro _ _ c
  have hE : ∀ {Γ' t'} (e : Expr O Γ' t'), liftExprLen tbl opL (fun g => qL (.inl g)) e ≤ macroExprLen opM e :=
    fun e => (liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) e).trans
      (Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroExprLen_mono hOp e)
  induction c with
  | sample s e =>
    have := hE e; have hs := hS s; dsimp only [liftCompLen, macroCompLen, liftSampMacroL] at hs ⊢
    by_cases h : (stbl s).isSome = true
    · simp only [h, ↓reduceDIte] at hs ⊢; split_ifs <;> omega
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceDIte] at hs ⊢; split_ifs <;> omega
  | query g e =>
    have := hE e; have hg := hQ g; dsimp only [liftCompLen, macroCompLen, liftQueryMacroL] at hg ⊢
    split_ifs <;> omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
    have := hE l; have := hE mk; dsimp only [liftCompLen, macroCompLen]; split_ifs <;> omega
  | _ =>
    try have := hE ‹Expr O _ _›
    dsimp only [liftCompLen, macroCompLen]; (try split_ifs) <;> omega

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
        macroCompLen fig8SharpOpMacroLDyn sW qW c := by
  intro _ _ c; induction c <;> simp_all only [inlOpsC, macroCompLen, macroExprLen_inlOps_fig8_eq]

private theorem macroCompLen_dynPureAuxInit_le {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface (atomicSig ℓ Pt) T₂}
    (opM : O₂.Op → ℕ) (sW : I₂.smp.Samp → ℕ) (qW : I₂.Tag → ℕ)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O₂ I₂ [.unit] t) :
    macroCompLen opM sW qW (dynPureAuxInit c) ≤ macroCompLen opM sW qW c + 120 := by
  cases c with
  | bind c₁ _ =>
    cases c₁ with
    | ret _ =>
      dsimp only [dynPureAuxInit]; unfold dynPureAuxBind
      split <;> (simp only [macroCompLen, macroExprLen, Expr.v0,
        Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen_renameM]; omega)
    | _ =>
      simp only [dynPureAuxInit, macroCompLen, macroExprLen, Expr.v0,
        Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen_renameM]; omega
  | _ =>
    simp only [dynPureAuxInit, macroCompLen, macroExprLen, Expr.v0,
      Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen_renameM]; omega

private theorem compOpW_dynPureAuxInit_le {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface (atomicSig ℓ Pt) T₂}
    (opW : O₂.Op → ℕ) {t : Ty (atomicSig ℓ Pt)} (c : Comp O₂ I₂ [.unit] t) :
    compOpW opW (dynPureAuxInit c) ≤ compOpW opW c := by
  cases c with
  | bind c₁ _ =>
    cases c₁ with
    | ret _ =>
      dsimp only [dynPureAuxInit]; unfold dynPureAuxBind
      split <;> (simp only [compOpW, exprOpW, Expr.v0, compOpW_renameM]; omega)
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
      exprQFree qOp (e.renameM ρ) = exprQFree qOp e := by
  intro _ Δ _ ρ e; induction e generalizing Δ <;> simp only [Expr.renameM, exprQFree, *]

theorem qfExprLen_renameM {S : Sig} {O : Ops S} (qOp : O.Op → Bool) (tOpL mOpL : O.Op → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      qfExprLen qOp tOpL mOpL (e.renameM ρ) = qfExprLen qOp tOpL mOpL e := by
  intro _ Δ _ ρ e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | _ =>
    conv_lhs => unfold qfExprLen
    conv_rhs => unfold qfExprLen
    rw [exprQFree_renameM]
    split_ifs
    · exact tightExprLen_renameM tOpL ρ _
    · dsimp only [Expr.renameM]; simp only [*]

theorem qfCompLen_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qOp : O.Op → Bool) (tOpL mOpL : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      qfCompLen qOp tOpL mOpL sW qW (c.renameM ρ) = qfCompLen qOp tOpL mOpL sW qW c := by
  intro _ Δ _ ρ c
  induction c generalizing Δ <;> simp only [Comp.renameM, qfCompLen, qfExprLen_renameM, exprQFree_renameM, *]

theorem qFree_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {auxT : Ty S₂} (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (tbl : OpQTbl O₂ T')
    (qOp : O₁.Op → Bool) (hOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprQFree qOp e = true → qFree tbl (compilePureAuxExpr M e) = true := by
  intro _ _ e
  induction e with
  | op o _ iha =>
    intro h; obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp h
    dsimp only [compilePureAuxExpr, callPureMacroAux, qFree]; rw [qFree_renameM, hOp o ho, iha ha]; rfl
  | _ => intro h; simp only [compilePureAuxExpr, exprQFree, qFree, Bool.and_eq_true] at h ⊢; try tauto

private theorem tightExprLen_compilePureAuxExpr_le_of_qFree {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opL : O₂.Op → ℕ)
    (qOp : O₁.Op → Bool) (tOpL : O₁.Op → ℕ)
    (htOp : ∀ o, qOp o = true → tightExprLen opL (M.opMacro o) + 6 ≤ tOpL o) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprQFree qOp e = true → tightExprLen opL (compilePureAuxExpr M e) ≤ tightExprLen tOpL e := by
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; exact le_rfl
  | op o _ iha =>
    intro h; obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp h
    have := iha ha; have := htOp o ho
    dsimp only [compilePureAuxExpr, callPureMacroAux, tightExprLen]; rw [tightExprLen_renameM]; omega
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    intro h; have := ih h; dsimp only [compilePureAuxExpr, tightExprLen]; omega
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb =>
    intro h; obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    have := iha ha; have := ihb hb; dsimp only [compilePureAuxExpr, tightExprLen]; omega
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    intro h; obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp h; obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
    have := iha ha; have := ihb hb; have := ihc hc; dsimp only [compilePureAuxExpr, tightExprLen]; omega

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
  intro _ _ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o a iha =>
    conv_rhs => unfold qfExprLen
    split_ifs with hq
    · rw [liftExprLen_of_qFree _ _ _ _ (qFree_compilePureAuxExpr M tbl qOp hqOp (.op o a) hq)]
      exact tightExprLen_compilePureAuxExpr_le_of_qFree M opL qOp tOpL htOp (.op o a) hq
    · have := hmOp o; dsimp only [compilePureAuxExpr, callPureMacroAux]
      rw [Computational.Proofs.WordRAM.Session.TightAdviceMacro.liftExprLen_letE, liftExprLen_renameM]; omega
  | _ =>
    conv_rhs => unfold qfExprLen
    split_ifs with hq
    · rw [liftExprLen_of_qFree _ _ _ _ (qFree_compilePureAuxExpr M tbl qOp hqOp _ hq)]
      exact tightExprLen_compilePureAuxExpr_le_of_qFree M opL qOp tOpL htOp _ hq
    · dsimp only [compilePureAuxExpr]
      conv_lhs => unfold liftExprLen
      split_ifs with h2
      · simp only [qFree, Bool.and_eq_true] at h2
        simp only [tightExprLen]
        simp_all only [liftExprLen_of_qFree]; omega
      · dsimp only [ReductionDsl.MacroLift.mapTy]; omega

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
        qfCompLen qOp tOpL mOpL sW qW c := by
  intro _ _ c
  have hE := fun {Γ' t'} (e : Expr O₁ Γ' t') =>
    liftExprLen_compilePureAuxExpr_le_qf M tbl opL (fun g => qL (.inl g)) qOp tOpL mOpL hqOp htOp hmOp e
  induction c with
  | ret e => exact hE e
  | bind _ _ _ _ => dsimp only [compilePureAuxComp, liftCompLen, qfCompLen]; omega
  | sample s e =>
    have := hE e; have := hsW s; dsimp only [compilePureAuxComp, callMacroAux, liftCompLen, qfCompLen]
    rw [liftCompLen_renameM]; omega
  | query g e =>
    have := hE e; have := hqW g; dsimp only [compilePureAuxComp, callMacroAux, liftCompLen, qfCompLen]
    rw [liftCompLen_renameM]; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _
  | iter _ b _ _ | findM _ b _ _ | anyM _ b _ _ | mapM _ b _ _ =>
    have := hE b; dsimp only [compilePureAuxComp, liftCompLen, qfCompLen]
    cases hq : exprQFree qOp b with
    | true => rw [qFree_compilePureAuxExpr M tbl qOp hqOp b hq]; simp only [↓reduceIte]; omega
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
    have := hE l; have := hE mk; dsimp only [compilePureAuxComp, liftCompLen, qfCompLen]
    cases hql : exprQFree qOp l <;> cases hqm : exprQFree qOp mk
    · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]; split_ifs <;> omega
    · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]; split_ifs <;> omega
    · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]; split_ifs <;> omega
    · rw [qFree_compilePureAuxExpr M tbl qOp hqOp l hql, qFree_compilePureAuxExpr M tbl qOp hqOp mk hqm]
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
      compCtrlNodes c = compSmallCtrlNodes c + compLoopCtrlNodes c := by
  intro _ _ c; induction c <;> (dsimp only [compCtrlNodes, compSmallCtrlNodes, compLoopCtrlNodes]; try omega)

theorem compSmallCtrlNodes_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compSmallCtrlNodes (c.renameM ρ) = compSmallCtrlNodes c := by
  intro _ Δ _ ρ c; induction c generalizing Δ <;> simp only [Comp.renameM, compSmallCtrlNodes, *]

theorem compLoopCtrlNodes_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compLoopCtrlNodes (c.renameM ρ) = compLoopCtrlNodes c := by
  intro _ Δ _ ρ c; induction c generalizing Δ <;> simp only [Comp.renameM, compLoopCtrlNodes, *]

theorem compSmallCtrlNodes_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compSmallCtrlNodes (compilePureAuxComp M c) =
        compSmallCtrlNodes c +
          compSQWeight (fun s => compSmallCtrlNodes (M.sampMacro s) + 1)
            (fun g => compSmallCtrlNodes (M.queryMacro g) + 1) c := by
  intro _ _ c
  induction c <;> (simp only [compilePureAuxComp, compSmallCtrlNodes, compSQWeight, callMacroAux,
    compSmallCtrlNodes_renameM, *]; try omega)

theorem compLoopCtrlNodes_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compLoopCtrlNodes (compilePureAuxComp M c) =
        compLoopCtrlNodes c +
          compSQWeight (fun s => compLoopCtrlNodes (M.sampMacro s))
            (fun g => compLoopCtrlNodes (M.queryMacro g)) c := by
  intro _ _ c
  induction c <;> (simp only [compilePureAuxComp, compLoopCtrlNodes, compSQWeight, callMacroAux,
    compLoopCtrlNodes_renameM, *]; try omega)

private theorem liftExprLen_pair_le' {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (a : Expr O Γ t₁) (b : Expr O Γ t₂) :
    liftExprLen tbl opL qL_op (.pair a b) ≤
      liftExprLen tbl opL qL_op a + liftExprLen tbl opL qL_op b + 42 := by
  cases h : qFree tbl (.pair a b) with
  | true =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [liftExprLen_of_qFree _ _ _ _ h, liftExprLen_of_qFree _ _ _ _ ha, liftExprLen_of_qFree _ _ _ _ hb]
    dsimp only [tightExprLen]; omega
  | false =>
    conv_lhs => unfold liftExprLen
    simp only [h, Bool.false_eq_true, ↓reduceIte]; exact le_rfl

private theorem liftExprLen_cons_le' {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (x : Expr O Γ t) (l : Expr O Γ t.list) :
    liftExprLen tbl opL qL_op (.cons x l) ≤
      liftExprLen tbl opL qL_op x + liftExprLen tbl opL qL_op l + 52 := by
  cases h : qFree tbl (.cons x l) with
  | true =>
    obtain ⟨hx, hl⟩ := Bool.and_eq_true_iff.mp h
    rw [liftExprLen_of_qFree _ _ _ _ h, liftExprLen_of_qFree _ _ _ _ hx, liftExprLen_of_qFree _ _ _ _ hl]
    dsimp only [tightExprLen]; omega
  | false =>
    conv_lhs => unfold liftExprLen
    simp only [h, Bool.false_eq_true, ↓reduceIte]; exact le_rfl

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
  have hNoQ : ∀ {Γ' Δ' : List (Ty S)} {t' : Ty S} {em : ∀ ⦃u⦄, Var Γ' u → Expr O Δ' u}
      {rE : Expr O Δ' rStTy} (hE : SmallEnvMap tbl opL opW em)
      (hR : liftExprLen tbl opL (fun g => qL₂ (.inl g)) rE ≤ rCap)
      (c' : Comp O I₁ Γ' t') (hloop : 1 ≤ compLoopCtrlNodes c')
      (hc0 : c'.queries (fun _ => 1) (fun _ => 0) = 0),
      liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂
        (.bind (substNoQueryComp mapSamp em c' hc0) (.ret (.pair (.var .zero) (exprWk1 rE)))) ≤
        liftCompLen I₁ E₁ tbl stbl₁ opL sL qL₁ c' + compQWeight qCap c' +
          9 * compVarCount c' + (90 + rCap) * compSmallCtrlNodes c' +
          (900 + rCap) * compLoopCtrlNodes c' := by
    intro Γ' Δ' t' em rE hE hR c' hloop hc0
    have hnq := liftCompLen_substNoQueryComp_le E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL
      qL₁ qL₂ hqOp mapSamp hMapSamp hE c' hc0
    have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := t') rE) ≤ rCap := by
      dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hR
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (t' :: Δ') t') (exprWk1 rE)
    rw [liftExprLen_of_qFree _ _ _ (.var .zero) rfl] at hp
    have h12 : 12 * compCtrlNodes c' + (54 + rCap) ≤
        (90 + rCap) * compSmallCtrlNodes c' + (900 + rCap) * compLoopCtrlNodes c' := by
      rw [compCtrlNodes_eq_small_add_loop c', Nat.mul_add]
      have h1 : 12 * compSmallCtrlNodes c' ≤ (90 + rCap) * compSmallCtrlNodes c' := Nat.mul_le_mul_right _ (by omega)
      have h2 : 12 * compLoopCtrlNodes c' + (888 + rCap) * compLoopCtrlNodes c' =
          (900 + rCap) * compLoopCtrlNodes c' := by ring
      have h3 : 54 + rCap ≤ (888 + rCap) * compLoopCtrlNodes c' :=
        (by omega : 54 + rCap ≤ 888 + rCap).trans (Nat.le_mul_of_pos_right _ hloop)
      omega
    dsimp only [liftCompLen, tightExprLen] at hp ⊢; omega
  induction c generalizing Δ with
  | ret e =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap e) rExpr
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    rw [hfn] at hp hrL ⊢; omega
  | bind _ _ ihc ihk =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
    have := ihc hEnv hrL
    have := ihk (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero)) (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    simp only [Nat.mul_add, Nat.mul_one]; omega
  | ite b _ _ ihc ihd =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have := ihc hEnv hrL; have := ihd hEnv hrL
    rw [hfn, qFree_substExpr tbl hEnv b]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | caseOpt b _ _ ihc ihd =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have := ihc hEnv hrL
    have := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr) (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    rw [hfn, qFree_substExpr tbl hEnv b]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | caseSum b _ _ ihc ihd =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have := ihc (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr) (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    have := ihd (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr) (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    rw [hfn, qFree_substExpr tbl hEnv b]; simp only [Nat.mul_add, Nat.mul_one]; omega
  | sample s e =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    have hms := hMapSamp s (substExpr envMap e)
    have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := I₁.smp.sTy s) rExpr) ≤ rCap := by
      dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.var .zero) (exprWk1 (a := I₁.smp.sTy s) rExpr)
    rw [liftExprLen_of_qFree _ _ _ (.var .zero) rfl] at hp
    simp only [hSt1 s, Bool.false_eq_true, ↓reduceDIte, hfn, qFree_substExpr tbl hEnv e, tightExprLen] at *; omega
  | query g e =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes, callBinaryComp]
    rw [liftCompLen_renameM]
    have hp := liftExprLen_pair_le' tbl opL (fun g' => qL₂ (.inl g')) (substExpr envMap e) rExpr
    have he := liftExprLen_substExpr_le tbl opL opW (fun g' => qL₁ (.inl g')) hEnv e
    have hq := hqImpl g
    rw [liftExprLen_of_qFree _ _ _ (.snd (.var .zero)) rfl,
      liftExprLen_of_qFree _ _ _ (.fst (.var (.succ .zero))) rfl]
    dsimp only [tightExprLen]; rw [hfn] at hp hrL ⊢; omega
  | iter _ e _ ih =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap e) rExpr
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    have := ih (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero)) (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    rw [hfn] at hp hrL ⊢; simp only [Nat.mul_add, Nat.mul_one]; split_ifs <;> omega
  | foldM _ l z _ ih =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
    have := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv z
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap z) rExpr
    have := ih (smallEnvMap_liftEnvFold hEnv) (rExpr := .snd (.var (.succ .zero))) (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    rw [hfn] at hp hrL ⊢; simp only [Nat.mul_add, Nat.mul_one]; split_ifs <;> omega
  | @findM _ tElem K l p ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
      have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) rExpr
      rw [liftExprLen_of_qFree _ _ _ .none rfl] at hp
      dsimp only [tightExprLen] at hp; simp only [Nat.mul_add, Nat.mul_one]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact hNoQ hEnv hrL (.findM (K + 1) l p) (by dsimp only [compLoopCtrlNodes]; omega) hc0
      · dsimp only [liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) rExpr
        let accTy := Ty.prod (.opt tElem) rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        rw [hfn] at hp hrL ⊢
        generalize (fun g => qL₁ (.inl g)) = f₁ at hl hp hrL ⊢
        rw [liftExprLen_of_qFree _ _ _ .none rfl] at hp
        rw [liftExprLen_of_qFree _ _ _ (.fst (.var (.succ .zero))) rfl,
          liftExprLen_of_qFree _ _ _ (.var (.succ (.succ .zero))) rfl]
        simp only [liftExprLen_of_qFree, qFree, tightExprLen, Bool.and_true, Bool.true_and, ↓reduceIte,
          Nat.mul_add, Nat.mul_one] at hp ⊢
        split_ifs <;> omega
  | @anyM _ tElem K l p ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
      have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) rExpr
      rw [liftExprLen_of_qFree _ _ _ (.bool false) rfl] at hp
      dsimp only [tightExprLen] at hp; simp only [Nat.mul_add, Nat.mul_one]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact hNoQ hEnv hrL (.anyM (K + 1) l p) (by dsimp only [compLoopCtrlNodes]; omega) hc0
      · dsimp only [liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) rExpr
        let accTy := Ty.prod .bool rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        rw [hfn] at hp hrL ⊢
        generalize (fun g => qL₁ (.inl g)) = f₁ at hl hp hrL ⊢
        rw [liftExprLen_of_qFree _ _ _ (.bool false) rfl] at hp
        rw [liftExprLen_of_qFree _ _ _ (.fst (.var (.succ .zero))) rfl,
          liftExprLen_of_qFree _ _ _ (.var (.succ .zero)) rfl]
        simp only [qFree, tightExprLen, Bool.true_and, ↓reduceIte, Nat.mul_add, Nat.mul_one] at hp ⊢
        split_ifs <;> omega
  | @mapM _ tElem uElem K l f ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
      have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) rExpr
      rw [liftExprLen_of_qFree _ _ _ .nil rfl] at hp
      dsimp only [tightExprLen] at hp; simp only [Nat.mul_add, Nat.mul_one]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact hNoQ hEnv hrL (.mapM (K + 1) l f) (by dsimp only [compLoopCtrlNodes]; omega) hc0
      · dsimp only [liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) rExpr
        let accTy := Ty.prod uElem.list rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        rw [hfn] at hp hrL ⊢
        generalize (fun g => qL₁ (.inl g)) = f₁ at hl hp hrL ⊢
        rw [liftExprLen_of_qFree _ _ _ .nil rfl] at hp
        rw [liftExprLen_of_qFree _ _ _ (.fst (.var .zero)) rfl,
          liftExprLen_of_qFree _ _ _ .nil rfl]
        simp only [liftExprLen_of_qFree, qFree, tightExprLen, Bool.and_true, Bool.true_and, ↓reduceIte,
          Nat.mul_add, Nat.mul_one] at hp ⊢
        split_ifs <;> omega
  | @consumeFirstM _ tElem K l p mk ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
      have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil : Expr O Δ (.prod .bool tElem.list)) rExpr
      rw [liftExprLen_of_qFree _ _ _ (.pair (.bool false) .nil) rfl] at hp
      dsimp only [tightExprLen] at hp; simp only [Nat.mul_add, Nat.mul_one]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact hNoQ hEnv hrL (.consumeFirstM (K + 1) l p mk) (by dsimp only [compLoopCtrlNodes]; omega) hc0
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
        let mk' := substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk
        let tailE : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) tElem.list := .snd (.fst (.var (.succ (.succ .zero))))
        let stE : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) rStTy := .snd (.var .zero)
        have hmkP := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool true) (.cons mk' tailE)) stE
        have hmkP2 := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.bool true) (.cons mk' tailE)
        have hmkC := liftExprLen_cons_le' tbl opL (fun g => qL₂ (.inl g)) mk' tailE
        rw [hfn] at hp hrL hmkP hmkP2 hmkC ⊢
        generalize (fun g => qL₁ (.inl g)) = f₁ at hl hmk hp hrL hmkP hmkP2 hmkC ⊢
        rw [liftExprLen_of_qFree _ _ _ (.pair (.bool false) .nil) rfl] at hp
        rw [liftExprLen_of_qFree _ _ _ stE rfl] at hmkP
        rw [liftExprLen_of_qFree _ _ _ (.bool true) rfl] at hmkP2
        rw [liftExprLen_of_qFree _ _ _ tailE rfl] at hmkC
        rw [liftExprLen_of_qFree _ _ _ (.fst (.fst (.var (.succ .zero)))) rfl,
          liftExprLen_of_qFree _ _ _ (.fst (.var .zero)) rfl,
          liftExprLen_of_qFree _ _ _ (.snd (.fst (.var .zero))) rfl,
          liftExprLen_of_qFree _ _ _ .nil rfl]
        simp only [liftExprLen_of_qFree, qFree, tightExprLen, Bool.and_true, Bool.true_and, ↓reduceIte,
          Nat.mul_add, Nat.mul_one, mk', tailE, stE] at hp hmkP hmkP2 hmkC ⊢
        split_ifs <;> omega

end QfAndSplitCtrl

end Computational.Proofs.WordRAM.Session.TightAdviceFig8Core
