/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.IoHonest  -- proof-setup: allow-public-import ioM and IfaceIoCapped appear in exported theorems
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift  -- proof-setup: allow-public-import PureAuxBundle, PureAuxAdapters, and compilePureAux* appear in exported theorems
public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import fig8RedsInst and atomic Fig8 compilers appear in exported theorems
public import Computational.Proofs.SessionCostedHalt  -- proof-setup: allow-public-import dummyFig8SmRed and clamp combinators appear in exported theorems
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import dslCompSize, dslRedSize, compOpW, and redOpW appear in exported theorems
public import Computational.Proofs.WordRAM.Session.AtomicT1  -- proof-setup: allow-public-import DynKit and HioD appear in exported theorems
public import Computational.Proofs.WordRAM.Session.ClassesInst  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import sessPureExtCode, fig8UnliftedOpB, and QueryCode constructors appear in exported theorems
public import Computational.Proofs.WordRAM.Session.HolesOfBounded  -- proof-setup: allow-public-import SizeSide and FitsReach appear in exported theorems
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.ReductionDsl.AtomicSessionIoFacts
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.CostAlg.RunCalls
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps

/-!
# Unconditional `RedOps`, `ExtOKOn`, Closed `RedGenOK1`, `DynKit` Fuels, and Code-Size Bounds for Figure 8 & `DeliverForge` (SC3)

**Not trusted.** Establishes unconditional pure-operator coverage (`fig8UnliftedOpB` / `sessPureOpB`),
`ExtOKOn (fun _ => False)` on `sessPureExtCode`, closed `RedGenOK1 35` corollaries, `OpsSizeHonest` /
`SampSizeHonest` / `GsuppFiniteAll`, concrete `DynKit` & `CompXB` fuel bounds, and `compReq` /
`compLen` / `ramProgramBits` / `descBits` bounds across Figure 8 and `DeliverForge`:

* **§1 `ExtOKOn (fun _ => False)` for `sessPureExtCode`**:
  discharges `RedHolesRB.extOK` and `AtomicT1.DynKit.extOK` under any `RAMMacros` (`28 ≤ B`).
* **§2 Generic `PureAuxMacroLift`, `MacroLift.guardRed`, and `substQueryRed` `RedOps` preservation**:
  proves `exprOps_compilePureAuxExpr`, `compOps_compilePureAuxComp`, `redOps_compilePureAuxRed`,
  `redOps_guardRed`, `redOps_dummyFig8SmRed`, `redOps_dummyFig8SmDFRed`, and `redOps_substQueryRed`.
* **§3 Unconditional `RedOps` for `fig8RedsInst` and `v1SessionRedsHaltedClamped`**:
  proves `RedOps (fun o => fig8UnliftedOpB o = true)` for all 10 fields of `fig8RedsInst`, all 10
  fields of `(v1SessionRedsHaltedClamped …).fig8`, and all 7 `DeliverForge` fields (`challSimDF`,
  `B_cka`, `B_prng`, `B_fs`, `B_cka_u`, `B_prng_u`, `B_fs_u`) of `v1SessionRedsHaltedClamped`.
* **§4 Closed `RedGenOK1 35` corollaries**:
  applies `Fig8ExtCode.fig8RedGenOK1_cka` and `Fig8ExtCode.fig8RedGenOK1_prng` to all 5 CKA/PRNG
  fields of `(v1SessionRedsHaltedClamped …).fig8` and all 4 CKA/PRNG `DeliverForge` fields of
  `v1SessionRedsHaltedClamped`.
* **§5 `OpsSizeHonest`, `SampSizeHonest`, `SizeSide`, and `GsuppFiniteAll`**:
  proves `fig8Ops_sizeHonest`, `sessOps_sizeHonest`, `unifSamplersR_atomic_sizeHonest`,
  `sessReSampI_sampSizeHonest`, `sessSizeSide`, and `gsuppFiniteAll_of_injOn_sessWireAnsA` /
  `gsuppFiniteAll_of_lawfulSigma_sessWireAnsA` (with closed CKA/PRNG/FS instances).
* **§6 `DynKit` and concrete polynomial `CompXB` fuel bounds (`HioD` & `RedHolesRB` `xInit`/`xStep`/`xFin`)**:
  proves `sessPureOpSz_le_ioW`, constructs `sessDynKit` via `AtomicT1.DynKit.ofSize`, bounds `dynX`
  by `sessCompFuelPoly`, and derives `HioD` plus `RedHolesRB`'s `xInit`/`xStep`/`xFin`/`reachInit`/`reachStep`
  witnesses for `reSampR f (liftSessBaseRed … R)` and `reSampR f (liftSessBaseRed … (fig8ToSessOps K decT R₀))`.
* **§7 `ExtRC`/`ExtLC`/`ExtWC`, `compReq`/`compLen`, `compilePhase`, and `descBits` bounds**:
  proves frame-window (`compReq`), instruction-count (`compLen`), per-phase `ramProgramBits`, and
  whole-transducer `descBits` bounds (`< 2 ^ 48`, `< 2 ^ 63`, `< 2 ^ 64`) for `sessPureExtCode` and
  `reSampEC f (sessBaseExtCodeC w hw0 qc)`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMMacros
  RAMProgram RAMSnapshot ramProgramBits)
open ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface CostedReduction GameCodec UniformSamplerTag
  OpsSizeHonest SampSizeHonest IfaceIoCapped IfaceIoPoly ioM bits atomicIoCoef atomicIoDeg
  AtomicBaseUnif AtomicPureOp OTCCATag FSAEADTag atomicSig atomicPureOps atomicFsOps atomicFig8Ops
  atomicSessionOps atomicBaseSamplers ckaTargetIface prngTargetIface fsaeadHeaderIface fig8SmIface
  fig8SmIfaceDF coinOnlyBaseIface slotOtccaTargetIface BV256 IdKey PlainT lpubT wireSaltCtT)
open CryptoGames (Party)
open CryptoGames.CKA (DHFun CKAOp CKASamp)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.SM (SMOp SMSamp)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessageProtoCodec)
open CryptoGames.Ratchet.LibsignalInst (lIds)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq v1SessionRedsPaper v1SessionReds)
open CryptoVerification.E2E.RAM (CkaG PrngG FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open SessionPrim (sessPrimSpec instBitCodecSessCod)

namespace Computational.Proofs.WordRAM.Session.Fig8AstOps

open Computational.Proofs.ReductionDsl.MacroLift (mapTy guardRed)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle PureAuxAdapters
  compilePureAuxExpr compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compilePureComp)
open Computational.Proofs.ReductionDsl.FsAtomicOps (pkLitExpr idKeyLitExpr optBytesEqExpr
  optPtEqExpr eqLpubExpr eqFig8PubAdExpr eqSlotAdExpr eqWireSaltCtExpr lPubOfExpr chainGenExpr
  lIdsExpr lHeaderExpr eqWireSignalHdrExpr saltOfSlotAdExpr aeadKEncExpr aeadKDecExpr aeadREncExpr
  aeadRDecExpr signalEncodeSerOnlyExpr sampleIdealComp sampleMsgKeyComp)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybOpMacro swOpMacro prgZeroMacroBundle
  multiMacroBundle slotSwMacroBundle)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadEncExpr aeadDecExpr appAux unitsPowExpr
  fsInitSendExpr fsInitRecvExpr fsSendExpr fsRecvExpr ckaInitAExpr ckaInitBExpr ckaSendExpr
  ckaRecvExpr prngInitExpr prngUpExpr lamIExpr defaultEExpr eqPtExpr eqMExpr lctEqBody eqEExpr
  smEqCtExpr smBlankExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8RedsInst compileSmAtomic compileSmDFAtomic
  compileCkaAtomic compileCkaDFAtomic compilePrngAtomic compilePrngDFAtomic compileFsAtomic
  compileFsDFAtomic smOpMacro smSampMacro smDFSampMacro ckaOpMacro ckaSampMacro prngSampMacro
  fsSampMacro fig8SplitIn fig8AdaptQ fig8AdaptR fig8AdaptQDF fig8AdaptRDF)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (exprWk1 liftEnv1 liftEnv2
  liftEnvFst liftEnvFold liftEnvPred2 liftEnvMk3 substExpr substNoQueryComp callBinaryComp
  substQueryComp substQueryRed liftFsExpr liftBaseSamp liftFsCoinComp liftFsSlotComp
  liftNoQuerySlotComp hybSessStTy initHybSessStExpr emptySaltSlotAtomExpr realTrStep realChStep realCsStep
  realCrStep realDlStep realIjStep slotOtccaImpl liftSlotHybStep slotTrStep slotChStep slotCsStep
  slotCrStep slotDlStep slotIjStep initRouterStExpr ensureSessInit initRealSessComp
  initSlotSessComp mapRrWithPubExpr runLazyPubSess routerQueryMacro fsMultiSampMacro
  fsMultiPureAuxBundle compileFsMultiAtomic compileFsMultiDFAtomic)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg
  redCKAAuthDFCasePaperAtomicProg redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyFsStage2AtomicProg
  dummyPrngStage2AtomicProg redCKAAuthDFPaperBucketAtomicProg
  redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (redFSAuthDFPaperMultiAtomicProg
  redFSAuthDFShiftedPaperMultiAtomicProg redFSAuthDFShiftedDir2PaperMultiAtomicProg
  redFSAuthDFCasePaperMultiAtomicProg redFSAuthDFPaperMultiBucketAtomicProg)
open Computational.Proofs.SessionCostedHalt (dummyFig8SmRed dummyFig8SmDFRed dummyFig8CostedReds
  clampFig8CostedReds clampDFRed clampDFFsRed clampSessionCostedReductions
  clampSessionCostedReductionFamily)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB compLitK)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (loopBase_extOKOn)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono exprOps_renameM
  compOps_renameM)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps sessBaseIface
  sessReSampWireBij liftSessBaseRed reSampEC sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessPureExtCode fig8UnliftedOpB
  sessWireAnsA ckaSessQueryCode prngSessQueryCode sessBaseExtCodeC fig8RedGenOK1_cka
  fig8RedGenOK1_prng)
open Computational.Proofs.WordRAM.Session.FsExtCode (exprOps_compilePureExpr
  compOps_compilePureComp)

/-! ## 1. `ExtOKOn (fun _ => False)` for `sessPureExtCode` -/

section ExtOKFalse

/-- `ExtOKOn (fun _ => False)` for `sessPureExtCode` at any `28 ≤ B` and any `RAMMacros` `M`:
`op_ok` is vacuous on `False`, and the bounded-loop fields of `sessPureExtCode` coincide
definitionally with `LoopBaseExt.loopBase`. -/
theorem sessPureExtCode_extOKOn_false_of_hB {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {w B : ℕ} (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOn (fun _ => False) w M (aEnc ℓ Pt) B
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) :=
  have h := loopBase_extOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (w := w) (M := M) (enc := aEnc ℓ Pt) hB
  { findB_ok := h.findB_ok
    anyB_ok := h.anyB_ok
    mapB_ok := h.mapB_ok
    foldrB_ok := h.foldrB_ok
    op_ok := fun _ _ _ _ _ _ hp _ => hp.elim }


end ExtOKFalse

/-! ## 2. Generic `PureAuxMacroLift`, `MacroLift.guardRed`, and `substQueryRed` `RedOps` -/

section GenericPureAuxOps

/-- `compilePureAuxExpr M` satisfies `ExprOps P` whenever every `M.opMacro o` satisfies `ExprOps P`. -/
theorem exprOps_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {P : O₂.Op → Prop}
    (hOp : ∀ o, ExprOps P (M.opMacro o)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t), ExprOps P (compilePureAuxExpr M e) :=
  Computational.Proofs.WordRAM.Session.OuterDFReachWFOps.exprOps_compilePureAuxExpr M hOp

/-- `compilePureAuxComp M` satisfies `CompOps P` whenever `M.opMacro`, `M.sampMacro`, and
`M.queryMacro` satisfy `ExprOps P` / `CompOps P`. -/
theorem compOps_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {P : O₂.Op → Prop}
    (hOp : ∀ o, ExprOps P (M.opMacro o))
    (hSamp : ∀ s, CompOps P (M.sampMacro s))
    (hQuery : ∀ g, CompOps P (M.queryMacro g)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t), CompOps P (compilePureAuxComp M c) :=
  Computational.Proofs.WordRAM.Session.OuterDFReachWFOps.compOps_compilePureAuxComp M hOp hSamp
    hQuery

/-- `compilePureAuxRed M A R` satisfies `RedOps P` whenever `M`'s macros and `A`'s six adapter
expressions satisfy `ExprOps P` / `CompOps P`. -/
theorem redOps_compilePureAuxRed {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    {rIn₁ aIn₁ aOut₁ out₁ : Ty S₁} {rIn₂ aIn₂ aOut₂ out₂ : Ty S₂}
    (A : PureAuxAdapters M.fSort O₂ C₁ C₂ auxT rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁)
    {P : O₂.Op → Prop}
    (hOp : ∀ o, ExprOps P (M.opMacro o))
    (hSamp : ∀ s, CompOps P (M.sampMacro s))
    (hQuery : ∀ g, CompOps P (M.queryMacro g))
    (hSplitIn : ExprOps P A.splitIn)
    (hAdaptAIn : ExprOps P A.adaptAIn)
    (hAdaptQ : ExprOps P A.adaptQ)
    (hAdaptR : ExprOps P A.adaptR)
    (hAdaptAOut : ExprOps P A.adaptAOut)
    (hAdaptOut : ExprOps P A.adaptOut) :
    RedOps P (compilePureAuxRed M A R) :=
  Computational.Proofs.WordRAM.Session.OuterDFReachWFOps.redOps_compilePureAuxRed M A R hOp hSamp hQuery hSplitIn hAdaptAIn hAdaptQ hAdaptR hAdaptAOut hAdaptOut

theorem redOps_guardRed {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {P : O.Op → Prop} (cond : Prop) [Decidable cond]
    (realR : CostedReduction O I G Cd rIn aIn aOut out)
    (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] Cd.R) (dfltOut : Expr O [] out)
    (hR : RedOps P realR)
    (hdAIn : ExprOps P dfltAIn) (hdR : ExprOps P dfltR) (hdOut : ExprOps P dfltOut) :
    RedOps P (guardRed cond realR dfltAIn dfltR dfltOut) :=
  Computational.Proofs.WordRAM.Session.OuterDFReachWFOps.redOps_guardRed cond realR dfltAIn dfltR dfltOut hR hdAIn hdR hdOut

theorem redOps_dummyFig8SmRed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    {ιT : Type} {T : OracleSpec ιT} (I : Iface (atomicSig ℓ Pt) T)
    (P : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → Prop) :
    RedOps P (dummyFig8SmRed ℓ C Dh encPt encT lam I) :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

/-- `dummyFig8SmDFRed` contains no `.op` nodes and satisfies `RedOps P` for every `P`. -/
theorem redOps_dummyFig8SmDFRed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    {ιT : Type} {T : OracleSpec ιT} (I : Iface (atomicSig ℓ Pt) T)
    (P : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → Prop) :
    RedOps P (dummyFig8SmDFRed ℓ C Dh encPt encT lam I) :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

/-! ### `substExpr`, `substNoQueryComp`, `substQueryComp`, and `substQueryRed` `RedOps` -/

private theorem exprOps_exprWk1 {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {a t : Ty S} {Γ : List (Ty S)} {e : Expr O Γ t} (he : ExprOps P e) :
    ExprOps P (exprWk1 (a := a) e) :=
  (exprOps_renameM e _).2 he

theorem exprOps_substExpr {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (hEnv : ∀ ⦃u⦄ (v : Var Γ u), ExprOps P (envMap v)) :
    ∀ {t : Ty S} (e : Expr O Γ t), ExprOps P e → ExprOps P (substExpr envMap e) :=
  fun e he =>
    Computational.Proofs.WordRAM.Session.OuterDFReachWFOps.exprOps_substExpr e he envMap hEnv

theorem compOps_substNoQueryComp {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂}
    {mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s)}
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)} (e : Expr O Δ (I₁.smp.sDom s)),
      ExprOps P e → CompOps P (mapSamp s e)) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u},
      (∀ ⦃u⦄ (v : Var Γ u), ExprOps P (envMap v)) →
      ∀ (c : Comp O I₁ Γ t) (hc0 : c.queries (fun _ => 1) (fun _ => 0) = 0),
      CompOps P c → CompOps P (substNoQueryComp mapSamp envMap c hc0) :=
  fun {_ _ _ envMap} hEnv c hc0 hc =>
    Computational.Proofs.WordRAM.Session.OuterDFReachWFOps.compOps_substNoQueryComp
      mapSamp hSamp envMap hEnv c hc0 hc

theorem compOps_substQueryComp {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂}
    {rStTy : Ty S}
    {mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s)}
    {qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)}
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)} (e : Expr O Δ (I₁.smp.sDom s)),
      ExprOps P e → CompOps P (mapSamp s e))
    (hQ : ∀ g, CompOps P (qImpl g)) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
      (rExpr : Expr O Δ rStTy),
      (∀ ⦃u⦄ (v : Var Γ u), ExprOps P (envMap v)) →
      ExprOps P rExpr →
      ∀ (c : Comp O I₁ Γ t),
      CompOps P c → CompOps P (substQueryComp mapSamp qImpl envMap rExpr c) :=
  fun {_ _ _ envMap} rExpr hEnv hr c hc =>
    Computational.Proofs.WordRAM.Session.OuterDFReachWFOps.compOps_substQueryComp
      mapSamp qImpl hSamp hQ envMap hEnv rExpr hr c hc

/-- `substQueryRed rInit mapSamp qImpl R` preserves `RedOps P`. -/
theorem redOps_substQueryRed {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out rStTy : Ty S}
    (rInit : Expr O [rIn] rStTy)
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (R : CostedReduction O I₁ G Cd rIn aIn aOut out)
    (hrInit : ExprOps P rInit)
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)} (e : Expr O Δ (I₁.smp.sDom s)),
      ExprOps P e → CompOps P (mapSamp s e))
    (hQ : ∀ g, CompOps P (qImpl g))
    (hR : RedOps P R) :
    RedOps P (substQueryRed rInit mapSamp qImpl R) :=
  Computational.Proofs.WordRAM.Session.OuterDFReachWFOps.redOps_substQueryRed rInit mapSamp qImpl R hrInit hSamp hQ hR

end GenericPureAuxOps

/-! ## 3. Unconditional `RedOps` for `Fig8Atomic`, `Bundles`, `fig8RedsInst`, and Clamped Bundle -/

section FsMacroOps

variable {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}

private abbrev fsOpPred : (atomicFsOps ℓ Pt C encT).Op → Prop :=
  Sum.elim (fun o => compMFOpB o = true) (fun _ => True)

abbrev fig8OpPred {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} :
    (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → Prop :=
  fun o => fig8UnliftedOpB o = true

section Fig8LiftFsOps

variable [DecidableEq Pt] [Zero Pt]
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {lam : Pt}

private theorem exprOps_liftFsExpr {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} :
    ∀ (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      ExprOps fsOpPred e →
      ExprOps fig8OpPred (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e)
  | .var _, _ | .unit, _ | .bool _, _ | .nat _, _ | .none, _ | .nil, _ => trivial
  | .op (Sum.inl _) a, h => ⟨h.1, exprOps_liftFsExpr a h.2⟩
  | .op (Sum.inr _) a, h => ⟨rfl, exprOps_liftFsExpr a h.2⟩
  | .mulK _ a, h | .divK _ a, h | .modK _ a, h | .not a, h | .fst a, h | .snd a, h
  | .inl a, h | .inr a, h | .some a, h | .len a, h | .tconst a, h => exprOps_liftFsExpr a h
  | .add a b, h | .sub a b, h | .lt a b, h | .eqN a b, h | .and a b, h | .pair a b, h
  | .cons a b, h | .take a b, h | .appendL _ a b, h | .findB _ a b, h | .anyB _ a b, h
  | .mapB _ a b, h | .tget a b, h | .letE a b, h =>
      ⟨exprOps_liftFsExpr a h.1, exprOps_liftFsExpr b h.2⟩
  | .ite c a b, h | .caseOpt c a b, h | .caseSum c a b, h | .foldrB _ c a b, h
  | .tset c a b, h =>
      ⟨exprOps_liftFsExpr c h.1, exprOps_liftFsExpr a h.2.1, exprOps_liftFsExpr b h.2.2⟩

private theorem compOps_liftBaseSamp [SampleableType Pt] {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : UniformSamplerTag AtomicBaseUnif)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ
      ((ReductionDsl.atomicBaseSamplers ℓ Pt).sDom s))
    (he : ExprOps fig8OpPred e) :
    CompOps fig8OpPred (liftBaseSamp s e) := by
  rcases s with _ | _ | (_ | _ | _) <;> exact he

private theorem compOps_liftFsCoinComp [SampleableType Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t),
      CompOps fsOpPred c →
      CompOps fig8OpPred (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) c)
  | _, _, .ret e, h => exprOps_liftFsExpr e h
  | _, _, .bind c k, h => ⟨compOps_liftFsCoinComp c h.1, compOps_liftFsCoinComp k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_liftFsExpr b h.1, compOps_liftFsCoinComp c h.2.1, compOps_liftFsCoinComp d h.2.2⟩
  | _, _, .sample s e, h => compOps_liftBaseSamp s _ (exprOps_liftFsExpr e h)
  | _, _, .query g _, _ => nomatch g
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h => ⟨exprOps_liftFsExpr e h.1, compOps_liftFsCoinComp body h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_liftFsExpr l h.1, compOps_liftFsCoinComp p h.2.1, exprOps_liftFsExpr mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_liftFsExpr l h.1, exprOps_liftFsExpr z h.2.1, compOps_liftFsCoinComp f h.2.2⟩

private theorem compOps_liftFsSlotComp [SampleableType Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t),
      CompOps fsOpPred c →
      CompOps fig8OpPred (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c)
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => exprOps_liftFsExpr e h
  | _, _, .bind c k, h => ⟨compOps_liftFsSlotComp c h.1, compOps_liftFsSlotComp k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_liftFsExpr b h.1, compOps_liftFsSlotComp c h.2.1, compOps_liftFsSlotComp d h.2.2⟩
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h => ⟨exprOps_liftFsExpr e h.1, compOps_liftFsSlotComp body h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_liftFsExpr l h.1, compOps_liftFsSlotComp p h.2.1, exprOps_liftFsExpr mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_liftFsExpr l h.1, exprOps_liftFsExpr z h.2.1, compOps_liftFsSlotComp f h.2.2⟩

private theorem compOps_liftNoQuerySlotComp [SampleableType Pt]
    (dflt : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] (.opt wireSaltCtT))
    (dfltM : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] (.opt PlainT))
    (hd : ExprOps fig8OpPred dflt) (hdM : ExprOps fig8OpPred dfltM) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t),
      CompOps fsOpPred c →
      CompOps fig8OpPred (liftNoQuerySlotComp dflt dfltM c)
  | _, _, .ret e, h => exprOps_liftFsExpr e h
  | _, _, .bind c k, h =>
      ⟨compOps_liftNoQuerySlotComp dflt dfltM hd hdM c h.1,
        compOps_liftNoQuerySlotComp dflt dfltM hd hdM k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_liftFsExpr b h.1,
        compOps_liftNoQuerySlotComp dflt dfltM hd hdM c h.2.1,
        compOps_liftNoQuerySlotComp dflt dfltM hd hdM d h.2.2⟩
  | _, _, .sample s e, h => compOps_liftBaseSamp s _ (exprOps_liftFsExpr e h)
  | _, _, .query OTCCATag.enc _, _ => (exprOps_renameM dflt _).2 hd
  | _, _, .query OTCCATag.dec _, _ => (exprOps_renameM dfltM _).2 hdM
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h =>
      ⟨exprOps_liftFsExpr e h.1, compOps_liftNoQuerySlotComp dflt dfltM hd hdM body h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_liftFsExpr l h.1,
        compOps_liftNoQuerySlotComp dflt dfltM hd hdM p h.2.1,
        exprOps_liftFsExpr mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_liftFsExpr l h.1, exprOps_liftFsExpr z h.2.1,
        compOps_liftNoQuerySlotComp dflt dfltM hd hdM f h.2.2⟩

end Fig8LiftFsOps

/-! ### `FsAtomicOps` / `FsAtomicBundles` operator macro proofs on `fsOpPred` -/

private theorem fs_exprOps_pkLit {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps (fsOpPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) := by
  refine ⟨rfl, ?_, trivial⟩
  show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, compLitK, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8,
    pk.bytes.toList_length]

private theorem fs_exprOps_idKeyLit {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps (fsOpPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) := by
  refine ⟨rfl, ?_, trivial⟩
  show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, compLitK, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8,
    ik.publicKey.bytes.toList_length]

private theorem fs_exprOps_optBytesEq {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base (.bytes 32))))
    (hx : ExprOps fsOpPred x) (hy : ExprOps fsOpPred y) :
    ExprOps fsOpPred (optBytesEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, trivial, trivial⟩⟩⟩

private theorem fs_exprOps_optPtEq {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base .pt)))
    (hx : ExprOps fsOpPred x) (hy : ExprOps fsOpPred y) :
    ExprOps fsOpPred (optPtEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩,
    ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩

private theorem fs_exprOps_eqLpub {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ lpubT)
    (hx : ExprOps fsOpPred x) (hy : ExprOps fsOpPred y) :
    ExprOps fsOpPred (eqLpubExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    fs_exprOps_optBytesEq _ _ trivial trivial⟩

private theorem fs_exprOps_eqFig8PubAd {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.fig8PubAdT)
    (hx : ExprOps fsOpPred x) (hy : ExprOps fsOpPred y) :
    ExprOps fsOpPred (eqFig8PubAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩, fs_exprOps_optPtEq _ _ trivial trivial,
    fs_exprOps_eqLpub _ _ trivial trivial⟩

private theorem fs_exprOps_eqSlotAd {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.slotAdT)
    (hx : ExprOps fsOpPred x) (hy : ExprOps fsOpPred y) :
    ExprOps fsOpPred (eqSlotAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩, fs_exprOps_eqFig8PubAd _ _ trivial trivial⟩

private theorem fs_exprOps_eqWireSaltCt {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT)
    (hx : ExprOps fsOpPred x) (hy : ExprOps fsOpPred y) :
    ExprOps fsOpPred (eqWireSaltCtExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩

private theorem fs_exprOps_lPubOf {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) (hc : ExprOps fsOpPred cV) :
    ExprOps fsOpPred (lPubOfExpr ℓ Pt C encT cV) := by
  dsimp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, ExprOps]
  refine ⟨hc, ⟨rfl, rfl, trivial, ?_, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  show compMFOpB (.bytesLit 8 (List.replicate 8 0#8)) = true
  simp [compMFOpB, compLitK]

private theorem fs_exprOps_chainGen {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFsOps ℓ Pt C encT) Γ BV256) (hck : ExprOps fsOpPred ck) :
    ExprOps fsOpPred (chainGenExpr ℓ Pt C encT ck) := by
  dsimp only [chainGenExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  refine ⟨hck, ⟨trivial, trivial, ?_, trivial⟩, ⟨trivial, trivial, ?_, trivial⟩⟩
  · show compMFOpB (.bytesLit 1 _) = true
    simp [compMFOpB, compLitK]
  · show compMFOpB (.bytesLit 1 _) = true
    simp [compMFOpB, compLitK]

private theorem fs_exprOps_lIds (idOf : Party → IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (tE : Expr (atomicFsOps ℓ Pt C encT) Γ .nat) (ht : ExprOps fsOpPred tE) :
    ExprOps (fsOpPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (lIdsExpr ℓ Pt C encT idOf tE) := by
  refine ⟨⟨ht, trivial⟩, ⟨?_, trivial⟩, ⟨?_, trivial⟩⟩
  · show compMFOpB (.bytesLit 66 (lIds idOf 1).toList) = true
    simp [compMFOpB, compLitK]
  · show compMFOpB (.bytesLit 66 (lIds idOf 0).toList) = true
    simp [compMFOpB, compLitK]

private theorem fs_exprOps_lHeader {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.slotAdT) (ha : ExprOps fsOpPred aE) :
    ExprOps fsOpPred (lHeaderExpr ℓ Pt C encT aE) := by
  dsimp only [lHeaderExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk, ExprOps]
  refine ⟨ha, ?_⟩
  repeat' first
    | exact fs_exprOps_pkLit _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_exprOps_eqWireSignalHdr {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.wireSignalHdrT)
    (hx : ExprOps fsOpPred x) (hy : ExprOps fsOpPred y) :
    ExprOps fsOpPred (eqWireSignalHdrExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    fs_exprOps_optBytesEq _ _ trivial trivial⟩

private theorem fs_exprOps_aeadKEnc (idOf : Party → IdentityKey) :
    ExprOps (fsOpPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (aeadKEncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKEncExpr, saltOfSlotAdExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk, ExprOps]
  repeat' first
    | exact fs_exprOps_pkLit _
    | exact fs_exprOps_idKeyLit _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_exprOps_aeadKDec (idOf : Party → IdentityKey) :
    ExprOps (fsOpPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (aeadKDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKDecExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  have hlit8 : compMFOpB (.bytesLit 8 (List.replicate 8 0#8)) = true := by
    simp [compMFOpB, compLitK]
  repeat' first
    | exact fs_exprOps_idKeyLit _
    | exact fs_exprOps_eqWireSignalHdr _ _ trivial (fs_exprOps_lHeader _ trivial)
    | exact hlit8
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_exprOps_aeadREnc (idOf : Party → IdentityKey) :
    ExprOps (fsOpPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (aeadREncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadREncExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first
    | exact (exprOps_renameM (aeadKEncExpr ℓ Pt C encT idOf) _).2 (fs_exprOps_aeadKEnc idOf)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_exprOps_aeadRDec (idOf : Party → IdentityKey) :
    ExprOps (fsOpPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (aeadRDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadRDecExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first
    | exact (exprOps_renameM (aeadKDecExpr ℓ Pt C encT idOf) _).2 (fs_exprOps_aeadKDec idOf)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_exprOps_signalEncodeSerOnly :
    ExprOps (fsOpPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (signalEncodeSerOnlyExpr ℓ Pt C encT) := by
  dsimp only [signalEncodeSerOnlyExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first
    | exact fs_exprOps_idKeyLit _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_compOps_sampleIdeal {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      CompOps fsOpPred (sampU (Γ := Γ) b)) :
    CompOps fsOpPred (sampleIdealComp ℓ Pt C encT sampU) := by
  dsimp only [sampleIdealComp, Computational.Proofs.ReductionDsl.FsAtomicOps.sampleU64Comp,
    saltOfSlotAdExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, CompOps, ExprOps]
  repeat' first
    | exact hU _
    | exact fs_exprOps_lHeader _ trivial
    | exact (exprOps_renameM (signalEncodeSerOnlyExpr ℓ Pt C encT) _).2
        fs_exprOps_signalEncodeSerOnly
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fs_compOps_sampleMsgKey {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      CompOps fsOpPred (sampU (Γ := Γ) b)) :
    CompOps fsOpPred (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) :=
  ⟨hU _, hU _, hU _, ⟨⟨trivial, trivial⟩, trivial⟩⟩

private theorem fs_exprOps_hybOpMacro [DecidableEq Pt] (idOf : Party → IdentityKey) (o) :
    ExprOps (fsOpPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (hybOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · exact fs_exprOps_chainGen _ trivial
  · exact fs_exprOps_aeadREnc idOf
  · exact fs_exprOps_aeadRDec idOf
  · trivial
  · exact fs_exprOps_eqFig8PubAd _ _ trivial trivial
  · exact ⟨rfl, trivial, trivial⟩
  · exact fs_exprOps_eqWireSaltCt _ _ trivial trivial
  · trivial

private theorem fs_exprOps_swOpMacro [DecidableEq Pt] (idOf : Party → IdentityKey) (o) :
    ExprOps (fsOpPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (swOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · exact fs_exprOps_aeadKEnc idOf
  · exact fs_exprOps_aeadKDec idOf
  · exact trivial
  · exact fs_exprOps_eqSlotAd _ _ trivial trivial
  · exact ⟨rfl, trivial, trivial⟩
  · exact fs_exprOps_eqWireSaltCt _ _ trivial trivial
  · exact ⟨rfl, trivial, trivial⟩
  · exact fs_exprOps_aeadREnc idOf
  · exact fs_exprOps_aeadRDec idOf
  · exact trivial
  · exact fs_exprOps_eqSlotAd _ _ trivial trivial
  · exact ⟨rfl, trivial, trivial⟩
  · exact fs_exprOps_eqWireSaltCt _ _ trivial trivial
  · exact ⟨rfl, trivial, trivial⟩
  · exact fs_exprOps_lIds idOf _ trivial
  · exact fs_exprOps_lHeader _ trivial
  · exact fs_exprOps_eqWireSignalHdr _ _ trivial trivial
  · exact ⟨rfl, trivial⟩

private theorem compOps_prgZeroSamp [DecidableEq Pt] (idOf : Party → IdentityKey) (s) :
    CompOps (fsOpPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) := by
  rcases s with (_ | ⟨⟩) | (_ | _ | (_ | _))
  · exact nomatch ‹_›
  · dsimp only [prgZeroMacroBundle]
    refine fs_compOps_sampleIdeal _ ?_
    intro _ _; trivial
  all_goals trivial

private theorem compOps_multiSamp [DecidableEq Pt] (idOf : Party → IdentityKey) (s) :
    CompOps (fsOpPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) := by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · dsimp only [multiMacroBundle]
    refine fs_compOps_sampleIdeal _ ?_
    intro _ _; trivial
  all_goals trivial

private theorem compOps_slotSwSamp [DecidableEq Pt] (idOf : Party → IdentityKey) (s) :
    CompOps (fsOpPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) := by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · dsimp only [slotSwMacroBundle]
    refine fs_compOps_sampleIdeal _ ?_
    intro _ _; trivial
  · trivial
  · trivial
  · dsimp only [slotSwMacroBundle]
    refine fs_compOps_sampleMsgKey _ ?_
    intro _ _; trivial
  · trivial

end FsMacroOps

section Fig8MacroOps

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {lam : Pt}

/-! ### `Fig8Atomic` pure/macro expression proofs on `fig8OpPred` -/

private theorem fig8_exprOps_pkLit {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (Computational.Proofs.ReductionDsl.Fig8Atomic.pkLitExpr ℓ Pt C Dh encPt encT lam
        (Γ := Γ) pk) := by
  refine ⟨rfl, ?_, trivial⟩
  show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, compLitK, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8,
    pk.bytes.toList_length]

private theorem fig8_exprOps_idKeyLit {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (Computational.Proofs.ReductionDsl.Fig8Atomic.idKeyLitExpr ℓ Pt C Dh encPt encT lam
        (Γ := Γ) ik) := by
  refine ⟨rfl, ?_, trivial⟩
  show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, compLitK, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8,
    ik.publicKey.bytes.toList_length]

private theorem fig8_exprOps_optBytesEq {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (.base (.bytes 32))))
    (hx : ExprOps fig8OpPred x) (hy : ExprOps fig8OpPred y) :
    ExprOps fig8OpPred
      (Computational.Proofs.ReductionDsl.Fig8Atomic.optBytesEqExpr ℓ Pt C Dh encPt encT lam x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, trivial, trivial⟩⟩⟩

private theorem fig8_exprOps_lPubOf {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ wireSaltCtT)
    (hc : ExprOps fig8OpPred cV) :
    ExprOps fig8OpPred
      (Computational.Proofs.ReductionDsl.Fig8Atomic.lPubOfExpr ℓ Pt C Dh encPt encT lam cV) := by
  dsimp only [Computational.Proofs.ReductionDsl.Fig8Atomic.lPubOfExpr,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opPure, ExprOps]
  refine ⟨hc, ⟨rfl, rfl, trivial, ?_, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  show compMFOpB (.bytesLit 8 (List.replicate 8 0#8)) = true
  simp [compMFOpB, compLitK]

private theorem fig8_exprOps_chainGen {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ BV256)
    (hck : ExprOps fig8OpPred ck) :
    ExprOps fig8OpPred
      (Computational.Proofs.ReductionDsl.Fig8Atomic.chainGenExpr ℓ Pt C Dh encPt encT lam ck) := by
  dsimp only [Computational.Proofs.ReductionDsl.Fig8Atomic.chainGenExpr,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opPure,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opSym, ExprOps]
  refine ⟨hck, ⟨rfl, trivial, ?_, trivial⟩, ⟨rfl, trivial, ?_, trivial⟩⟩
  · show compMFOpB (.bytesLit 1 _) = true
    simp [compMFOpB, compLitK]
  · show compMFOpB (.bytesLit 1 _) = true
    simp [compMFOpB, compLitK]

private theorem fig8_exprOps_aeadEnc :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (aeadEncExpr ℓ Pt C Dh encPt encT lam) := by
  dsimp only [aeadEncExpr, Computational.Proofs.ReductionDsl.Fig8Atomic.opPure,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opSym,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opPtEncPk, ExprOps]
  repeat' first
    | exact fig8_exprOps_pkLit _
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fig8_exprOps_aeadDec :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (aeadDecExpr ℓ Pt C Dh encPt encT lam) := by
  dsimp only [aeadDecExpr, Computational.Proofs.ReductionDsl.Fig8Atomic.opPure,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opSym,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opPtEncPk, ExprOps]
  have hlit8 : fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) (.inl (.inl (.bytesLit 8 (List.replicate 8 0#8)))) := by
    show compMFOpB (.bytesLit 8 (List.replicate 8 0#8)) = true
    simp [compMFOpB, compLitK]
  repeat' first
    | exact fig8_exprOps_pkLit _
    | exact fig8_exprOps_optBytesEq _ _ trivial trivial
    | exact hlit8
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fig8_exprOps_appAux {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b : Ty (atomicSig ℓ Pt)}
    (f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [a, .prod IdKey IdKey] b)
    (arg : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a)
    (vAux : Var Γ (.prod IdKey IdKey))
    (hf : ExprOps fig8OpPred f) (harg : ExprOps fig8OpPred arg) :
    ExprOps fig8OpPred (appAux ℓ Pt C Dh encPt encT lam f arg vAux) :=
  ⟨harg, (exprOps_renameM f _).2 hf⟩

private theorem fig8_exprOps_unitsPow :
    ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))},
      ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam))
        (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k)
  | 0, _ => ⟨trivial, trivial⟩
  | k + 1, _ => ⟨fig8_exprOps_unitsPow k, trivial, trivial⟩

private theorem fig8_exprOps_fsSend :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (fsSendExpr ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fsSendExpr, ExprOps]
  repeat' first
    | exact fig8_exprOps_chainGen _ trivial
    | refine fig8_exprOps_appAux _ _ _ fig8_exprOps_aeadEnc ?_
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fig8_exprOps_fsRecv (B0 B : ℕ) :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B) := by
  dsimp only [fsRecvExpr, ExprOps]
  repeat' first
    | exact fig8_exprOps_lPubOf _ trivial
    | exact fig8_exprOps_unitsPow 15
    | exact fig8_exprOps_chainGen _ trivial
    | refine fig8_exprOps_appAux _ _ _ fig8_exprOps_aeadDec ?_
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem fig8_exprOps_defaultE :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (defaultEExpr ℓ Pt C Dh encPt encT lam) := by
  refine ⟨trivial, ⟨⟨?_, trivial⟩, ⟨rfl, trivial⟩⟩, ⟨rfl, trivial⟩⟩
  show compMFOpB (.bytesLit 32 []) = true
  simp [compMFOpB, compLitK]

private theorem fig8_exprOps_eqM :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (eqMExpr ℓ Pt C Dh encPt encT lam) :=
  ⟨⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    fig8_exprOps_optBytesEq _ _ trivial trivial, ⟨rfl, trivial, trivial⟩⟩

private theorem fig8_exprOps_lctEqBody {Γ : List (Ty (atomicSig ℓ Pt))}
    (c1 c2 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.lctT)
    (hc1 : ExprOps fig8OpPred c1) (hc2 : ExprOps fig8OpPred c2) :
    ExprOps fig8OpPred (lctEqBody ℓ Pt C Dh encPt encT lam c1 c2) :=
  ⟨⟨hc1, hc2⟩, ⟨rfl, hc1, hc2⟩, ⟨rfl, hc1, hc2⟩, ⟨rfl, hc1, hc2⟩⟩

private theorem fig8_exprOps_eqE :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (eqEExpr ℓ Pt C Dh encPt encT lam) :=
  fig8_exprOps_lctEqBody (.fst (.var .zero)) (.snd (.var .zero)) trivial trivial

theorem exprOps_smOpMacro (o : SMOp) :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (smOpMacro ℓ Pt C Dh encPt encT lam o) :=
  Computational.Proofs.WordRAM.Session.OuterDFReachWFOps.exprOps_smOpMacro o

theorem exprOps_ckaOpMacro (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) :=
  Computational.Proofs.WordRAM.Session.OuterDFReachWFOps.exprOps_ckaOpMacro (idOf := idOf) B0 o

private theorem exprOps_ckaOpMacro_compilers [SampleableType Pt]
    (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (Computational.Proofs.SessionCostedFig8.BundlesCompilers.ckaOpMacro
        ℓ Pt C Dh encPt encT idOf lam B0 o) := by
  cases o with
  | ckaInitA => exact ⟨rfl, trivial, rfl, trivial⟩
  | ckaInitB => trivial
  | ckaSend =>
      exact ⟨trivial,
        ⟨trivial, ⟨rfl, trivial, rfl, trivial⟩, rfl, trivial, trivial⟩,
        ⟨trivial, ⟨rfl, trivial, rfl, trivial⟩, rfl, trivial⟩⟩
  | ckaReceive => exact ⟨trivial, ⟨trivial, rfl, trivial⟩, ⟨trivial, rfl, trivial, trivial⟩⟩
  | prngInit => trivial
  | prngUp => exact ⟨rfl, rfl, trivial⟩
  | fsInitSender => exact ⟨trivial, trivial⟩
  | fsInitReceiver => exact ⟨trivial, trivial, trivial⟩
  | fsSend => exact fig8_exprOps_fsSend
  | fsReceive B => exact fig8_exprOps_fsRecv B0 B
  | eqT | eqI => exact ⟨rfl, trivial⟩
  | eqM => exact fig8_exprOps_eqM
  | eqE => exact fig8_exprOps_eqE
  | lamI => exact ⟨rfl, trivial⟩
  | defaultE => exact fig8_exprOps_defaultE

theorem exprOps_fig8SplitIn (idOf : Party → IdentityKey) :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) :=
  ⟨trivial, fig8_exprOps_idKeyLit _, fig8_exprOps_idKeyLit _⟩

private theorem exprOps_fig8SplitIn_adapters (idOf : Party → IdentityKey) :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8SplitIn
        ℓ Pt C Dh encPt encT idOf lam) :=
  ⟨trivial, fig8_exprOps_idKeyLit _, fig8_exprOps_idKeyLit _⟩

theorem exprOps_fig8AdaptQ :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (fig8AdaptQ ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fig8AdaptQ, ExprOps]
  repeat' first | refine ⟨?_, ?_⟩ | trivial

theorem exprOps_fig8AdaptR :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (fig8AdaptR ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fig8AdaptR, ExprOps]
  repeat' first | refine ⟨?_, ?_⟩ | trivial


private theorem exprOps_fig8AdaptQ_adapters :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptQ
        ℓ Pt C Dh encPt encT lam) := by
  dsimp only [Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptQ, ExprOps]
  repeat' first | refine ⟨?_, ?_⟩ | trivial

private theorem exprOps_fig8AdaptR_adapters :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptR
        ℓ Pt C Dh encPt encT lam) := by
  dsimp only [Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptR, ExprOps]
  repeat' first | refine ⟨?_, ?_⟩ | trivial

section SingleSessCompilers

variable [SampleableType Pt]

theorem redOps_compileSmAtomic (idOf : Party → IdentityKey) (R) :
    RedOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (compileSmAtomic ℓ Pt C Dh encPt encT idOf lam R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R
      exprOps_smOpMacro
      (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn idOf) trivial exprOps_fig8AdaptQ exprOps_fig8AdaptR trivial trivial)
    trivial trivial trivial

theorem redOps_compileSmDFAtomic (idOf : Party → IdentityKey) (R) :
    RedOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R) :=
  Computational.Proofs.WordRAM.Session.OuterDFReachWFOps.redOps_compileSmDFAtomic (idOf := idOf) R

theorem redOps_compileCkaAtomic (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R
      (exprOps_ckaOpMacro idOf B0)
      (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn idOf) trivial exprOps_fig8AdaptQ exprOps_fig8AdaptR trivial trivial)
    trivial trivial trivial

theorem redOps_compileCkaDFAtomic (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  Computational.Proofs.WordRAM.Session.OuterDFReachWFOps.redOps_compileCkaDFAtomic (idOf := idOf) B0 R

theorem redOps_compilePrngAtomic (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R
      (exprOps_ckaOpMacro idOf B0)
      (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn idOf) trivial exprOps_fig8AdaptQ exprOps_fig8AdaptR trivial trivial)
    trivial trivial trivial

theorem redOps_compilePrngDFAtomic (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  Computational.Proofs.WordRAM.Session.OuterDFReachWFOps.redOps_compilePrngDFAtomic (idOf := idOf) B0 R

theorem redOps_compileFsAtomic (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R
      (exprOps_ckaOpMacro idOf B0)
      (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn idOf) trivial exprOps_fig8AdaptQ exprOps_fig8AdaptR trivial trivial)
    trivial trivial trivial

theorem redOps_compileFsDFAtomic (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  Computational.Proofs.WordRAM.Session.OuterDFReachWFOps.redOps_compileFsDFAtomic (idOf := idOf) B0 R

omit [SampleableType Pt] in
private theorem exprOps_initHybSessStExpr (idOf : Party → IdentityKey) :
    ExprOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (initHybSessStExpr ℓ Pt C Dh encPt encT idOf lam) :=
  exprOps_liftFsExpr _ (exprOps_compilePureExpr _ (fs_exprOps_hybOpMacro idOf) _)

private theorem compOps_slotOtccaImpl (idOf : Party → IdentityKey) (nf : Bool) (qSim : ℕ)
    (g : OTCCATag) :
    CompOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (slotOtccaImpl ℓ Pt C Dh encPt encT idOf lam nf qSim g) := by
  cases g <;>
    exact ⟨⟨trivial, trivial⟩,
      (compOps_renameM _ _).2
        (compOps_liftNoQuerySlotComp .none .none (by trivial) (by trivial) _
          (compOps_compilePureComp _ (fs_exprOps_swOpMacro idOf)
            (compOps_slotSwSamp idOf) (fun g' => by cases g' <;> trivial) _)),
      trivial, trivial, trivial, trivial⟩

private theorem compOps_liftSlotHybStep (idOf : Party → IdentityKey) {qTy rTy : Ty (atomicSig ℓ Pt)}
    (nf : Bool) (qSim : ℕ)
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt)))
    (hc : CompOps fsOpPred c) :
    CompOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (liftSlotHybStep ℓ Pt C Dh encPt encT idOf lam nf qSim c) :=
  ⟨compOps_substQueryComp
      (fun s _ e he => compOps_liftBaseSamp s e he)
      (compOps_slotOtccaImpl idOf nf qSim) (.snd (.var (.succ .zero)))
      (fun ⦃_⦄ v => by
        cases v with
        | zero => trivial
        | succ w => cases w with | zero => trivial | succ w' => nomatch w')
      (by trivial) _ (compOps_liftFsSlotComp c hc),
    trivial, trivial, trivial⟩

private theorem compOps_ensureSessInit {sTy : Ty (atomicSig ℓ Pt)}
    {mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy}
    (hInit : CompOps fig8OpPred mkInit) :
    CompOps fig8OpPred (ensureSessInit ℓ Pt C Dh encPt encT lam mkInit) :=
  ⟨trivial, (compOps_renameM mkInit _).2 hInit, trivial⟩

omit [SampleableType Pt] in
private theorem exprOps_mapRrWithPub {Γ : List (Ty (atomicSig ℓ Pt))}
    {optRrE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (ReductionDsl.fsRrT PlainT))}
    {pubE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ lpubT}
    (h1 : ExprOps fig8OpPred optRrE) (h2 : ExprOps fig8OpPred pubE) :
    ExprOps fig8OpPred (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam optRrE pubE) :=
  ⟨h1, trivial, trivial, trivial, trivial, trivial, trivial,
    exprOps_exprWk1 (exprOps_exprWk1 (exprOps_exprWk1 h2)), trivial⟩

private theorem compOps_runLazyPubSess {sTy : Ty (atomicSig ℓ Pt)}
    {mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy}
    {trS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod ReductionDsl.fig8PubAdT PlainT, sTy] (.prod (.opt ReductionDsl.lctT) sTy)}
    {chS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod ReductionDsl.fig8PubAdT (.prod PlainT PlainT), sTy]
      (.prod (.opt ReductionDsl.lctT) sTy)}
    {csS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.unit, sTy] (.prod (.opt ReductionDsl.fsSendStT) sTy)}
    {crS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.unit, sTy] (.prod (.opt (.prod ReductionDsl.fsSendStT ReductionDsl.fsRecvStT)) sTy)}
    {dlS ijS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      [.prod ReductionDsl.fig8PubAdT ReductionDsl.lctT, sTy]
      (.prod (.opt (ReductionDsl.fsRrT PlainT)) sTy)}
    (hInit : CompOps fig8OpPred mkInit)
    (htr : CompOps fig8OpPred trS) (hch : CompOps fig8OpPred chS)
    (hcs : CompOps fig8OpPred csS) (hcr : CompOps fig8OpPred crS)
    (hdl : CompOps fig8OpPred dlS) (hij : CompOps fig8OpPred ijS)
    (g : FSAEADTag) :
    CompOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g) := by
  have hens : ∀ {Δ} (ξ : ∀ ⦃u⦄, Var [.opt sTy] u → Var Δ u),
      CompOps fig8OpPred ((ensureSessInit ℓ Pt C Dh encPt encT lam mkInit).renameM ξ) :=
    fun ξ => (compOps_renameM _ ξ).2 (compOps_ensureSessInit hInit)
  cases g with
  | tr =>
      exact ⟨trivial, hens _, ⟨⟨trivial, trivial⟩, trivial⟩, (compOps_renameM trS _).2 htr,
        trivial, trivial, trivial⟩
  | ch =>
      exact ⟨trivial, hens _, ⟨⟨trivial, trivial⟩, trivial, trivial⟩,
        (compOps_renameM chS _).2 hch, trivial, trivial, trivial⟩
  | cs =>
      exact ⟨trivial, hens _, (compOps_renameM csS _).2 hcs, trivial, trivial, trivial⟩
  | cr =>
      exact ⟨trivial, hens _, (compOps_renameM crS _).2 hcr, trivial,
        ⟨trivial, trivial, trivial⟩, trivial⟩
  | dl =>
      exact ⟨exprOps_liftFsExpr _ (fs_exprOps_lPubOf _ trivial), ⟨trivial, trivial⟩,
        trivial, hens _, ⟨⟨trivial, trivial⟩, trivial⟩, (compOps_renameM dlS _).2 hdl,
        trivial, exprOps_mapRrWithPub trivial trivial, trivial, trivial⟩
  | ij =>
      exact ⟨exprOps_liftFsExpr _ (fs_exprOps_lPubOf _ trivial),
        ⟨⟨trivial, trivial, trivial⟩, trivial⟩,
        trivial, hens _, ⟨⟨trivial, trivial⟩, trivial⟩, (compOps_renameM ijS _).2 hij,
        trivial, exprOps_mapRrWithPub trivial trivial, trivial, trivial⟩

private theorem compOps_routerQueryMacro (idOf : Party → IdentityKey)
    (stage la : Bool) (j qR : ℕ) (g : FSHdrTag) :
    CompOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR g) := by
  have hPrgComp : ∀ {Γ t} (c : Comp _ _ Γ t),
      CompOps fig8OpPred
        (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam)
          (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) c)) :=
    fun c => compOps_liftFsCoinComp _
      (compOps_compilePureComp _ (fs_exprOps_hybOpMacro idOf)
        (compOps_prgZeroSamp idOf) (fun g' => nomatch g') c)
  have hMultiPure : ∀ {Γ t} (c : Comp _ _ Γ t),
      CompOps (fsOpPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
        (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) c) :=
    fun c => compOps_compilePureComp _ (fs_exprOps_hybOpMacro idOf)
      (compOps_multiSamp idOf) (fun g' => by cases g' <;> trivial) c
  have hInitR : CompOps fig8OpPred (initRealSessComp ℓ Pt C Dh encPt encT idOf lam) :=
    ⟨trivial, exprOps_initHybSessStExpr idOf⟩
  have hCrR : CompOps fig8OpPred (realCrStep ℓ Pt C Dh encPt encT lam) := ⟨trivial, trivial⟩
  have hInitS : CompOps fig8OpPred (initSlotSessComp ℓ Pt C Dh encPt encT idOf lam) :=
    ⟨trivial, exprOps_initHybSessStExpr idOf, trivial, trivial⟩
  have hCrS : CompOps fig8OpPred (slotCrStep ℓ Pt C Dh encPt encT lam) := ⟨trivial, trivial⟩
  have hRealTr : ∀ jPos mSlot, CompOps fig8OpPred
      (realTrStep ℓ Pt C Dh encPt encT idOf lam jPos mSlot) := fun _ _ => hPrgComp _
  have hRealCh : ∀ jPos mSlot, CompOps fig8OpPred
      (realChStep ℓ Pt C Dh encPt encT idOf lam jPos mSlot) := fun _ _ => hPrgComp _
  have hRealCs : ∀ (qSim : ℕ), CompOps fig8OpPred
      (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la) := fun _ => hPrgComp _
  have hRealDl : ∀ qSim jPos mSlot, CompOps fig8OpPred
      (realDlStep ℓ Pt C Dh encPt encT idOf lam qSim jPos mSlot la) := fun _ _ _ => hPrgComp _
  have hRealIj : ∀ qSim jPos mSlot, CompOps fig8OpPred
      (realIjStep ℓ Pt C Dh encPt encT idOf lam qSim jPos mSlot la) := fun _ _ _ => hPrgComp _
  have hSlotTr : ∀ qSim N, CompOps fig8OpPred
      (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N) :=
    fun qSim _ => compOps_liftSlotHybStep idOf stage qSim _ (hMultiPure _)
  have hSlotCh : ∀ qSim N, CompOps fig8OpPred
      (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N) :=
    fun qSim _ => compOps_liftSlotHybStep idOf stage qSim _ (hMultiPure _)
  have hSlotCs : ∀ qSim, CompOps fig8OpPred
      (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la) := fun qSim =>
    ⟨trivial, (compOps_renameM _ _).2 (hRealCs qSim), trivial, trivial, trivial⟩
  have hSlotDl : ∀ qSim N, CompOps fig8OpPred
      (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la) :=
    fun qSim _ => compOps_liftSlotHybStep idOf stage qSim _ (hMultiPure _)
  have hSlotIj : ∀ qSim N, CompOps fig8OpPred
      (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la) :=
    fun qSim _ => compOps_liftSlotHybStep idOf stage qSim _ (hMultiPure _)
  have hRealStep : ∀ jPosR mSlotR qSim g₀, CompOps fig8OpPred
      (runLazyPubSess ℓ Pt C Dh encPt encT lam
        (initRealSessComp ℓ Pt C Dh encPt encT idOf lam)
        (realTrStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR)
        (realChStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR)
        (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la)
        (realCrStep ℓ Pt C Dh encPt encT lam)
        (realDlStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la)
        (realIjStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la) g₀) :=
    fun jPosR mSlotR qSim g₀ => compOps_runLazyPubSess
      hInitR (hRealTr jPosR mSlotR) (hRealCh jPosR mSlotR) (hRealCs qSim) hCrR
      (hRealDl qSim jPosR mSlotR) (hRealIj qSim jPosR mSlotR) g₀
  have hSlotStep : ∀ qSim N g₀, CompOps fig8OpPred
      (runLazyPubSess ℓ Pt C Dh encPt encT lam
        (initSlotSessComp ℓ Pt C Dh encPt encT idOf lam)
        (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
        (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
        (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la)
        (slotCrStep ℓ Pt C Dh encPt encT lam)
        (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la)
        (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la) g₀) :=
    fun qSim N g₀ => compOps_runLazyPubSess
      hInitS (hSlotTr qSim N) (hSlotCh qSim N) (hSlotCs qSim) hCrS
      (hSlotDl qSim N) (hSlotIj qSim N) g₀
  unfold routerQueryMacro
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, ?_, ?_⟩
  · cases stage
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hSlotStep _ _ _),
        trivial, trivial, ⟨trivial, trivial, trivial⟩⟩
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hRealStep _ _ _ _),
        trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  · cases stage
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hRealStep _ _ _ _),
        trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hSlotStep _ _ _),
        trivial, trivial, ⟨trivial, trivial, trivial⟩⟩

theorem redOps_compileFsMultiAtomic (idOf : Party → IdentityKey)
    (stage la : Bool) (j qep qR B0 : ℕ) (R) :
    RedOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R) := by
  unfold compileFsMultiAtomic
  split_ifs
  · exact redOps_substQueryRed _ _ _ _
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
      (fun _ _ _ he => he)
      (compOps_routerQueryMacro idOf stage la j qR)
      (redOps_compilePureAuxRed _ _ R
        (exprOps_ckaOpMacro_compilers idOf B0)
        (fun s => by cases s <;> trivial)
        (fun g => by cases g <;> trivial)
        (exprOps_fig8SplitIn_adapters idOf) trivial
        exprOps_fig8AdaptQ_adapters exprOps_fig8AdaptR_adapters trivial trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem redOps_compileFsMultiDFAtomic (idOf : Party → IdentityKey)
    (stage la : Bool) (j qep qR B0 : ℕ) (R) :
    RedOps (fig8OpPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam))
      (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R) :=
  Computational.Proofs.WordRAM.Session.OuterDFReachWFOps.redOps_compileFsMultiDFAtomic (idOf := idOf) stage la j qep qR B0 R

end SingleSessCompilers

end Fig8MacroOps

/-! ### All 10 `fig8RedsInst` fields and all 17 `v1SessionRedsHaltedClamped` Figure 8 / DF fields -/

section ConcreteRedOps

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

theorem fig8RedsInst_challSim_redOps (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).challSim :=
  redOps_compileSmAtomic idOf _

theorem fig8RedsInst_privRedB_redOps (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q i : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).privRedB i) :=
  redOps_compileSmAtomic idOf _

theorem fig8RedsInst_redCKAAuth_redOps (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAAuth tL) :=
  redOps_compileCkaAtomic idOf _ _

theorem fig8RedsInst_redPRNGAuth_redOps (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redPRNGAuth tL t) :=
  redOps_compilePrngAtomic idOf _ _

theorem fig8RedsInst_redFSAuth_redOps (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSAuth stage la j tL t) :=
  redOps_compileFsMultiAtomic idOf stage la _ _ _ _ _

theorem fig8RedsInst_redCKAPriv_redOps (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAPriv tL t) :=
  redOps_compileCkaAtomic idOf _ _

theorem fig8RedsInst_redCKAPrivU_redOps (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAPrivU tL t) :=
  redOps_compileCkaAtomic idOf _ _

theorem fig8RedsInst_redPRNGPriv_redOps (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redPRNGPriv tL t) :=
  redOps_compilePrngAtomic idOf _ _

theorem fig8RedsInst_redFSPriv_redOps (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q i : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSPriv i) :=
  redOps_compileFsAtomic idOf _ _

theorem fig8RedsInst_redFSPrivCoin_redOps (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q i : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSPrivCoin i) :=
  redOps_compileFsAtomic idOf _ _

/-! ### Clamped `(v1SessionRedsHaltedClamped …).fig8` `RedOps` (all 10 fields) -/

theorem clamped_fig8_challSim_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.challSim := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds]
    exact fig8RedsInst_challSim_redOps Dh encPt C _ ℓ encT _ lam _ q
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds]
    exact fig8RedsInst_challSim_redOps Dh encPt C _ ℓ encT _ lam _ q

theorem clamped_fig8_privRedB_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.privRedB i) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact fig8RedsInst_privRedB_redOps Dh encPt C _ ℓ encT _ lam _ q i
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact fig8RedsInst_privRedB_redOps Dh encPt C _ ℓ encT _ lam _ q i
    · exact redOps_dummyFig8SmRed ℓ C Dh encPt encT lam _ _

theorem clamped_fig8_redCKAAuth_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAAuth tL) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact fig8RedsInst_redCKAAuth_redOps Dh encPt C _ ℓ encT _ lam _ q tL
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact fig8RedsInst_redCKAAuth_redOps Dh encPt C _ ℓ encT _ lam _ q tL
    · exact redOps_dummyFig8SmRed ℓ C Dh encPt encT lam _ _

theorem clamped_fig8_redPRNGAuth_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGAuth tL t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact fig8RedsInst_redPRNGAuth_redOps Dh encPt C _ ℓ encT _ lam _ q tL t
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact fig8RedsInst_redPRNGAuth_redOps Dh encPt C _ ℓ encT _ lam _ q tL t
    · exact redOps_dummyFig8SmRed ℓ C Dh encPt encT lam _ _

theorem clamped_fig8_redFSAuth_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact fig8RedsInst_redFSAuth_redOps Dh encPt C _ ℓ encT _ lam _ q stage la j tL t
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact fig8RedsInst_redFSAuth_redOps Dh encPt C _ ℓ encT _ lam _ q stage la j tL t
    · exact redOps_dummyFig8SmRed ℓ C Dh encPt encT lam _ _

theorem clamped_fig8_redCKAPriv_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPriv tL t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact fig8RedsInst_redCKAPriv_redOps Dh encPt C _ ℓ encT _ lam _ q tL t
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact fig8RedsInst_redCKAPriv_redOps Dh encPt C _ ℓ encT _ lam _ q tL t
    · exact redOps_dummyFig8SmRed ℓ C Dh encPt encT lam _ _

theorem clamped_fig8_redCKAPrivU_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPrivU tL t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact fig8RedsInst_redCKAPrivU_redOps Dh encPt C _ ℓ encT _ lam _ q tL t
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact fig8RedsInst_redCKAPrivU_redOps Dh encPt C _ ℓ encT _ lam _ q tL t
    · exact redOps_dummyFig8SmRed ℓ C Dh encPt encT lam _ _

theorem clamped_fig8_redPRNGPriv_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGPriv tL t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact fig8RedsInst_redPRNGPriv_redOps Dh encPt C _ ℓ encT _ lam _ q tL t
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact fig8RedsInst_redPRNGPriv_redOps Dh encPt C _ ℓ encT _ lam _ q tL t
    · exact redOps_dummyFig8SmRed ℓ C Dh encPt encT lam _ _

theorem clamped_fig8_redFSPriv_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPriv i) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact fig8RedsInst_redFSPriv_redOps Dh encPt C _ ℓ encT _ lam _ q i
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact fig8RedsInst_redFSPriv_redOps Dh encPt C _ ℓ encT _ lam _ q i
    · exact redOps_dummyFig8SmRed ℓ C Dh encPt encT lam _ _

theorem clamped_fig8_redFSPrivCoin_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPrivCoin i) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact fig8RedsInst_redFSPrivCoin_redOps Dh encPt C _ ℓ encT _ lam _ q i
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact fig8RedsInst_redFSPrivCoin_redOps Dh encPt C _ ℓ encT _ lam _ q i
    · exact redOps_dummyFig8SmRed ℓ C Dh encPt encT lam _ _

/-! ### Clamped `DeliverForge` fields (`challSimDF`, `B_cka`, `B_prng`, `B_fs`, `B_*_u`) `RedOps` -/


private theorem redOps_redPRNGAuthDFPaperBucketHybrid {ℓ : ℕ} {C : Crypto}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    (idOf : Party → IdentityKey) {lam : Pt}
    (qep q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (redPRNGAuthDFPaperBucketHybridAtomicProg Dh encPt C ℓ encT idOf lam qep q tL par t) := by
  dsimp only [redPRNGAuthDFPaperBucketHybridAtomicProg, dummyPrngStage2AtomicProg]
  split_ifs <;> exact redOps_compilePrngDFAtomic (Pt := Pt) idOf _ _

theorem clamped_challSimDF_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redOps_compileSmDFAtomic (Pt := Pt) _ _
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redOps_compileSmDFAtomic (Pt := Pt) _ _

theorem clamped_B_cka_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka tL t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redOps_compileCkaDFAtomic (Pt := Pt) _ _ _
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampDFRed]
    split_ifs
    · exact redOps_compileCkaDFAtomic (Pt := Pt) _ _ _
    · exact redOps_dummyFig8SmDFRed ℓ C Dh encPt encT lam _ _

theorem clamped_B_prng_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng tL t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redOps_compilePrngDFAtomic (Pt := Pt) _ _ _
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampDFRed]
    split_ifs
    · exact redOps_compilePrngDFAtomic (Pt := Pt) _ _ _
    · exact redOps_dummyFig8SmDFRed ℓ C Dh encPt encT lam _ _


theorem clamped_B_cka_u_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redOps_compileCkaDFAtomic (Pt := Pt) _ _ _
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions]
    split_ifs
    · exact redOps_compileCkaDFAtomic (Pt := Pt) _ _ _
    · exact redOps_dummyFig8SmDFRed ℓ C Dh encPt encT lam _ _

theorem clamped_B_prng_u_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng_u
        tL par t) := by
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redOps_redPRNGAuthDFPaperBucketHybrid (Pt := Pt) _ _ q tL par t
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions]
    split_ifs
    · exact redOps_redPRNGAuthDFPaperBucketHybrid (Pt := Pt) _ _ q tL par t
    · exact redOps_dummyFig8SmDFRed ℓ C Dh encPt encT lam _ _


end ConcreteRedOps

/-! ## 4. Closed `RedGenOK1 35` Corollaries for CKA and PRNG Fields -/

section ClosedRedGenOK1

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]









end ClosedRedGenOK1

/-! ## §5. `OpsSizeHonest`, `SampSizeHonest`, `SizeSide`, and `GsuppFiniteAll` -/

section SizeHonestAndGsupp

open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (UnifBaseRand unifSamplersR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessCod lawful_ckaG_sigma
  lawful_prngG_sigma lawful_fsG_sigma)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseWireBij)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits ckaG_sigma_split
  prngG_sigma_split fsG_sigma_split)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.HolesOfBounded (SizeSide)

/-- `OpsSizeHonest` for `atomicFig8Ops`. -/
theorem fig8Ops_sizeHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) :
    OpsSizeHonest (atomicFig8Ops ℓ Pt C Dh encPt encT lam) :=
  ReductionDsl.atomicFig8Ops_sizeHonest ℓ Pt C Dh encPt encT lam

/-- `OpsSizeHonest` for `atomicSessionOps`. -/
theorem sessOps_sizeHonest (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    OpsSizeHonest (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  ReductionDsl.atomicSessionOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam

/-- `SampSizeHonest` for any word-by-word base sampler table `unifSamplersR AtomicBaseUnif.cost R`
on `atomicSig ℓ Pt`. -/
theorem unifSamplersR_atomic_sizeHonest {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (R : UnifBaseRand (S := atomicSig ℓ Pt) AtomicBaseUnif.sort w) :
    SampSizeHonest (unifSamplersR AtomicBaseUnif.cost R)
  | .bool, _, _, _, _, _ => trivial
  | .index N, _, B₀, _, y, hy =>
      (ReductionDsl.atomicBaseSamplers_sizeHonest ℓ Pt) (.index N) () B₀ trivial y hy
  | .base b, _, B₀, _, _, _ => by
      cases b <;>
        (dsimp only [unifSamplersR, AtomicBaseUnif.sort, AtomicBaseUnif.cost, Ty.Fits, atomicSig,
           ReductionDsl.AtomicSort.blocks];
         omega)


/-- `SampSizeHonest` for `(reSampI (sessBaseIface …) (sessReSampFn … w hw0)).smp`. -/
theorem sessReSampI_sampSizeHonest (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {w : ℕ} (hw0 : 0 < w) :
    SampSizeHonest
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp :=
  unifSamplersR_atomic_sizeHonest (atomicBaseRand ℓ Pt w hw0)


/-- **`GsuppFiniteAll` on `reSampI (sessBaseIface …) f` for any answer predicate `A` bounded by
`sessWireAnsA hI cap` and injective on `primAddAnsBits` over `{y | A g x y}`** (covers all games,
including `Fig8G` and `Fig8DFG` once `A` normalizes `PartyState.vR` outside `0 … tcur`). -/
theorem gsuppFiniteAll_of_injOn_sessWireAnsA {ℓ cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (hCap : ∀ g x y, A g x y → sessWireAnsA hI cap g x y)
    (hInj : ∀ g x,
      let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
      Set.InjOn (fun y => primAddAnsBits (B.toQ g x) (B.ansFwd g x y)) {y | A g x y}) :
    GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) A := by
  refine gsupp_finite_of_ansFinite
    (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) A fun g x => ?_
  let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
  let encY : {y // A g x y} → List Bool :=
    fun y => primAddAnsBits (B.toQ g x) (B.ansFwd g x y.1)
  have hencInj : Function.Injective encY := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ h =>
    Subtype.ext (hInj g x hy₁ hy₂ h)
  have hSubFin : (Set.univ : Set {y // A g x y}).Finite :=
    ((List.finite_length_le Bool cap).preimage hencInj.injOn).subset
      (fun ⟨y, hy⟩ _ => hCap g x y hy)
  refine (hSubFin.image Subtype.val).subset ?_
  intro y hy
  exact ⟨⟨y, hy⟩, trivial, rfl⟩

/-- **`GsuppFiniteAll` on `reSampI (sessBaseIface …) f` whenever `W`'s sigma codec is lawful**
(`CkaG`, `PrngG`, `FsG`, `PtPrfG`, `SaltPrfG`, etc.) and `A` implies `sessWireAnsA hI cap`. -/
theorem gsuppFiniteAll_of_lawfulSigma_sessWireAnsA {ℓ cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [OracleRangeCodec W]
    (hLawfulW : LawfulBitCodec (Σ q : W.Domain, W.Range q))
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (hCap : ∀ g x y, A g x y → sessWireAnsA hI cap g x y) :
    GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) A := by
  refine gsuppFiniteAll_of_injOn_sessWireAnsA hI f hCap fun g x => ?_
  let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
  have hAnsInj : ∀ (q : (sessPrimSpec ℓ Pt + W).Domain),
      Function.Injective (primAddAnsBits (ℓ := ℓ) (Pt := Pt) q) := by
    rintro (p | w) a₁ a₂ heq
    · have hC := lawful_sessCod ℓ Pt hLawfulPt p.1
      have h1 := hC a₁ []
      have h2 := hC a₂ []
      dsimp only [primAddAnsBits] at heq
      change @BitCodec.decode _ (instBitCodecSessCod ℓ Pt p.1)
          (@BitCodec.encode _ (instBitCodecSessCod ℓ Pt p.1) a₁ ++ []) = some (a₁, []) at h1
      change @BitCodec.decode _ (instBitCodecSessCod ℓ Pt p.1)
          (@BitCodec.encode _ (instBitCodecSessCod ℓ Pt p.1) a₂ ++ []) = some (a₂, []) at h2
      rw [heq, h2] at h1
      exact (Prod.mk.inj (Option.some.inj h1)).1.symm
    · dsimp only [primAddAnsBits] at heq
      have henc : BitCodec.encode (⟨w, a₁⟩ : Σ q : W.Domain, W.Range q) =
          BitCodec.encode (⟨w, a₂⟩ : Σ q : W.Domain, W.Range q) := by
        rw [hSplitW w a₁, hSplitW w a₂, heq]
      have h1 := hLawfulW ⟨w, a₁⟩ []
      have h2 := hLawfulW ⟨w, a₂⟩ []
      rw [henc, h2] at h1
      exact eq_of_heq (Sigma.mk.inj (Prod.mk.inj (Option.some.inj h1)).1).2.symm
  refine Function.Injective.injOn fun y₁ y₂ heq => ?_
  have hfwd := hAnsInj (B.toQ g x) heq
  have hb1 := B.back_fwd g x y₁
  have hb2 := B.back_fwd g x y₂
  rw [← hb1, ← hb2, hfwd]

/-- Closed `GsuppFiniteAll` for `sessWireAnsA (ckaWireBij ℓ Pt) cap` on `CkaG Pt`. -/
theorem cka_gsuppFiniteAll {ℓ cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f)
      (sessWireAnsA (ckaWireBij ℓ Pt) cap) :=
  gsuppFiniteAll_of_lawfulSigma_sessWireAnsA hLawfulPt (lawful_ckaG_sigma Pt hLawfulPt)
    ckaG_sigma_split (ckaWireBij ℓ Pt) f (fun _ _ _ h => h)

/-- Closed `GsuppFiniteAll` for `sessWireAnsA (prngWireBij ℓ Pt) cap` on `PrngG Pt`. -/
theorem prng_gsuppFiniteAll {ℓ cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f)
      (sessWireAnsA (prngWireBij ℓ Pt) cap) :=
  gsuppFiniteAll_of_lawfulSigma_sessWireAnsA hLawfulPt (lawful_prngG_sigma Pt hLawfulPt)
    prngG_sigma_split (prngWireBij ℓ Pt) f (fun _ _ _ h => h)


end SizeHonestAndGsupp

/-! ## §6. `DynKit`, `sessPureOpSz ≤ ioW`, and Concrete Polynomial `CompXB` Fuel Bounds -/

section DynKitAndFuelBounds

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll exprWork_le_honest_static)
open Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest (OpTableOKHonestOn)
open Computational.Proofs.ReductionDsl.CostAlg.RedHonest (runWidth phaseWidth_le)
open Computational.Proofs.ReductionDsl.CostAlg.RunCalls (exprCalls_ioCapped io_le_ioCap)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (dsl_phase_cost_le_totalCost)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK exactX exprExtra_eq_exprWork
  exactX_le_compSumRQ)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.MacroReach (FitsReach reachW le_reachW
  reachW_le_runWidth comp_nq_le_cost reachInit_fits reachStep_fits)
open Computational.Proofs.WordRAM.Compile.ReSamp (totalCost_reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand)
open Computational.Proofs.WordRAM.Session.AtomicT1 (DynKit HioD)
open Computational.Proofs.WordRAM.Session.Fig8Compile (withAtomicSmp fig8ToSessOps_totalCost
  liftSessBaseRed_totalCost)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessPureOpB sessPureOpSz
  sessPureExtCode_opTableOKSize reSampEC_sessBaseExtCodeC_eq reSamp_liftSessBaseRed_redOps
  reSamp_liftFig8_redOps sessUnliftedOpB sessFlatTag reSamp_liftFig8_queriesIn_flat)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (liftRed_sessTblL_totalCost_le20)

/-- At `64 ≤ w`, `compSz ℓ Pt w` never exceeds the honest 256-bit word size `ioW`. -/
theorem compSz_le_ioW {ℓ w : ℕ} {Pt : Type} (hw64 : 64 ≤ w)
    (o : AtomicPureOp) (x : ((atomicPureOps ℓ Pt).dom o).denote) :
    compSz ℓ Pt w o x ≤ (atomicPureOps ℓ Pt).ioW o x := by
  cases o with
  | bytesEq m n =>
      rcases x with ⟨a, b⟩
      have h1 : min a.length b.length / w ≤ a.length / 64 :=
        (Nat.div_le_div_right (Nat.min_le_left _ _)).trans (Nat.div_le_div_left hw64 (by norm_num))
      change min a.length b.length / w + 1 ≤
        (1 + ((a.length + 31) / 32 + 1) + ((b.length + 31) / 32 + 1)) + 1
      omega
  | pbytesEq m n =>
      rcases x with ⟨a, b⟩
      have h1 : min a.length b.length / w ≤ a.length / 64 :=
        (Nat.div_le_div_right (Nat.min_le_left _ _)).trans (Nat.div_le_div_left hw64 (by norm_num))
      change min a.length b.length / w + 1 ≤
        (1 + ((a.length + 31) / 32 + 1) + ((b.length + 31) / 32 + 1)) + 1
      omega
  | _ => exact le_rfl

/-- At `64 ≤ w`, `sessPureOpSz ℓ Pt w` never exceeds `(atomicSessionOps …).ioW`. -/
theorem sessPureOpSz_le_ioW {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (hw64 : 64 ≤ w)
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (x : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).denote) :
    sessPureOpSz ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w o x ≤
      (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).ioW o x := by
  rcases o with (((o₁ | _) | _) | _) | _
  · exact compSz_le_ioW hw64 o₁ x
  all_goals exact Nat.zero_le _


private theorem foldrAll_const {α β : Type} (step : α → β → β) {Q : α → β → Prop}
    (hQ : ∀ x acc, Q x acc) : ∀ (xs : List α) (z : β), foldrAll step Q xs z
  | [], _ => trivial
  | _ :: xs, z => ⟨hQ _ _, foldrAll_const step hQ xs z⟩

private theorem workExprOps_of_exprOps {S : Sig} {O : Ops S} {P : O.Op → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ExprOps P e → Computational.Proofs.ReductionDsl.CostAlg.Work.ExprOps P e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op _ a, h => ⟨h.1, workExprOps_of_exprOps a h.2⟩
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h => workExprOps_of_exprOps a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h
  | _, _, .tget a b, h | _, _, .letE a b, h =>
      ⟨workExprOps_of_exprOps a h.1, workExprOps_of_exprOps b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h =>
      ⟨workExprOps_of_exprOps a h.1, workExprOps_of_exprOps b h.2.1,
        workExprOps_of_exprOps c h.2.2⟩

/-- Static `ExprOps P e` implies dynamic `ExprCalls (fun o _ => P o) e ρ` at every environment `ρ`. -/
theorem exprCalls_of_exprOps {S : Sig} {O : Ops S} {P : O.Op → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      ExprOps P e → ExprCalls (fun o _ => P o) e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => trivial
  | _, _, .op _ a, ρ, h => ⟨exprCalls_of_exprOps a ρ h.2, h.1⟩
  | _, _, .mulK _ a, ρ, h | _, _, .divK _ a, ρ, h | _, _, .modK _ a, ρ, h | _, _, .not a, ρ, h
  | _, _, .fst a, ρ, h | _, _, .snd a, ρ, h | _, _, .inl a, ρ, h | _, _, .inr a, ρ, h
  | _, _, .some a, ρ, h | _, _, .len a, ρ, h | _, _, .tconst a, ρ, h =>
      exprCalls_of_exprOps a ρ h
  | _, _, .add a b, ρ, h | _, _, .sub a b, ρ, h | _, _, .lt a b, ρ, h | _, _, .eqN a b, ρ, h
  | _, _, .and a b, ρ, h | _, _, .pair a b, ρ, h | _, _, .cons a b, ρ, h | _, _, .take a b, ρ, h
  | _, _, .appendL _ a b, ρ, h | _, _, .tget a b, ρ, h =>
      ⟨exprCalls_of_exprOps a ρ h.1, exprCalls_of_exprOps b ρ h.2⟩
  | _, _, .letE a b, ρ, h =>
      ⟨exprCalls_of_exprOps a ρ h.1, exprCalls_of_exprOps b (.cons (a.eval ρ) ρ) h.2⟩
  | _, _, .ite c a b, ρ, h | _, _, .tset c a b, ρ, h =>
      ⟨exprCalls_of_exprOps c ρ h.1, exprCalls_of_exprOps a ρ h.2.1, exprCalls_of_exprOps b ρ h.2.2⟩
  | _, _, .caseOpt e n s, ρ, h => by
      refine ⟨exprCalls_of_exprOps e ρ h.1, ?_⟩
      cases e.eval ρ with
      | none => exact exprCalls_of_exprOps n ρ h.2.1
      | some v => exact exprCalls_of_exprOps s (.cons v ρ) h.2.2
  | _, _, .caseSum e l r, ρ, h => by
      refine ⟨exprCalls_of_exprOps e ρ h.1, ?_⟩
      cases e.eval ρ with
      | inl va => exact exprCalls_of_exprOps l (.cons va ρ) h.2.1
      | inr vb => exact exprCalls_of_exprOps r (.cons vb ρ) h.2.2
  | _, _, .findB _ l q, ρ, h | _, _, .anyB _ l q, ρ, h | _, _, .mapB _ l q, ρ, h =>
      ⟨exprCalls_of_exprOps l ρ h.1, fun x _ => exprCalls_of_exprOps q (.cons x ρ) h.2⟩
  | _, _, .foldrB _ l z f, ρ, h =>
      ⟨exprCalls_of_exprOps l ρ h.1, exprCalls_of_exprOps z ρ h.2.1,
        foldrAll_const _ (fun x acc => exprCalls_of_exprOps f (.cons x (.cons acc ρ)) h.2.2) _ _⟩

/-- Static `CompOps P cm` implies `SitesOK A (fun e _ => ExprOps P e) cm ρ` at every environment `ρ`. -/
theorem sitesOK_of_compOps {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {P : O.Op → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      CompOps P cm → SitesOK A (fun e _ => ExprOps P e) cm ρ
  | _, _, .ret _, _, h | _, _, .sample _ _, _, h | _, _, .query _ _, _, h => h
  | _, _, .bind c k, ρ, h =>
      ⟨sitesOK_of_compOps A c ρ h.1, fun x _ => sitesOK_of_compOps A k (.cons x ρ) h.2⟩
  | _, _, .ite _ c d, ρ, h =>
      ⟨h.1, fun _ => sitesOK_of_compOps A c ρ h.2.1, fun _ => sitesOK_of_compOps A d ρ h.2.2⟩
  | _, _, .caseOpt e n s, ρ, h => by
      refine ⟨h.1, ?_⟩
      cases e.eval ρ with
      | none => exact sitesOK_of_compOps A n ρ h.2.1
      | some v => exact sitesOK_of_compOps A s (.cons v ρ) h.2.2
  | _, _, .caseSum e l r, ρ, h => by
      refine ⟨h.1, ?_⟩
      cases e.eval ρ with
      | inl va => exact sitesOK_of_compOps A l (.cons va ρ) h.2.1
      | inr vb => exact sitesOK_of_compOps A r (.cons vb ρ) h.2.2
  | _, _, .iter _ _ body, ρ, h =>
      ⟨h.1, fun _ _ a _ => sitesOK_of_compOps A body (.cons a ρ) h.2⟩
  | _, _, .findM _ _ p, ρ, h | _, _, .anyM _ _ p, ρ, h | _, _, .mapM _ _ p, ρ, h =>
      ⟨h.1, fun x _ => sitesOK_of_compOps A p (.cons x ρ) h.2⟩
  | _, _, .consumeFirstM _ _ p _, ρ, h =>
      ⟨h.1, fun x _ => ⟨sitesOK_of_compOps A p (.cons x ρ) h.2.1, h.2.2⟩⟩
  | _, _, .foldM _ _ _ f, ρ, h =>
      ⟨h.1, h.2.1, fun _ _ x _ acc _ => sitesOK_of_compOps A f (.cons x (.cons acc ρ)) h.2.2⟩

/-- **Concrete `AtomicT1.DynKit` for `sessPureExtCode` and `reSampEC f (sessBaseExtCodeC w hw0 qc)`**
(`64 ≤ w ≤ 192`, any `M : RAMMacros`), constructed via `AtomicT1.DynKit.ofSize` with guard
`Pe e _ := ExprOps sessPureOpB e`, sampler extra `6`, and query extra `qc.XQ g x + 6`. -/
@[expose] noncomputable def sessDynKit {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (_hw192 : w ≤ 192)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (M : RAMMacros)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) A)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) :
    DynKit w M (aEnc ℓ Pt) A
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)) :=
  DynKit.ofSize
    (sessPureExtCode_extOKOn_false_of_hB (by omega) M)
    hfin
    (sessPureExtCode_opTableOKSize ℓ Pt C K Dh encPt encT decT lam w hw64)
    (fun _ _ => 6)
    (fun g x => qc.XQ g x + 6)
    (fun e _ => ExprOps sessPureOpB e)
    (fun e ρ he => exprCalls_of_exprOps e ρ he)
    (fun s' _ e ρ _ => by
      let hw0 : 0 < w := by omega
      rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
      change (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampCodeR w hw0 rfl).XS
        s' (e.eval ρ) + 6 ≤ 6
      have h0 :
          (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampCodeR
            (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) w hw0 rfl).XS
            s' (e.eval ρ) = 0 :=
        unifSampCodeR_XS (atomicBaseRand ℓ Pt w hw0) rfl s' (e.eval ρ)
      omega)
    (fun g _ _ _ _ => by
      let hw0 : 0 < w := by omega
      rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
      exact le_rfl)

/-- Concrete polynomial upper bound on `dynX` (and `exactX`) of a phase `cm` at width cap `W_cap`
when every reachable query extra satisfies `qc.XQ g x + 6 ≤ qSlope * J_re.qCost g + qBase`. -/
@[expose] def sessCompFuelPoly (W_cap qSlope qBase cmCost : ℕ) : ℕ :=
  (1377 * (1 + 4 * ioM W_cap) + 6 + qSlope + qBase) * cmCost

private theorem dynX_congr_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (W₁ W₂ : SiteD O I) (hf : W₁.f = W₂.f) (hs : W₁.s = W₂.s)
    {U : I.Tag → Prop} (hq : ∀ g, U g → ∀ x, W₁.q g x = W₂.q g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      QueriesIn U cm → dynX A W₁ cm ρ = dynX A W₂ cm ρ
  | _, _, .ret _, _, _ => by simp only [dynX, hf]
  | _, _, .sample _ _, _, _ => by simp only [dynX, hf, hs]
  | _, _, .query g e, ρ, hU => by simp only [dynX, hf, hq g hU (e.eval ρ)]
  | _, _, .bind c k, ρ, hU => by
      have ihc := dynX_congr_queriesIn A W₁ W₂ hf hs hq c ρ hU.1
      have ihk : ∀ x, dynX A W₁ k (.cons x ρ) = dynX A W₂ k (.cons x ρ) :=
        fun x => dynX_congr_queriesIn A W₁ W₂ hf hs hq k (.cons x ρ) hU.2
      simp only [dynX, ihc, ihk]
  | _, _, .ite _ c d, ρ, hU => by
      have ihc := dynX_congr_queriesIn A W₁ W₂ hf hs hq c ρ hU.1
      have ihd := dynX_congr_queriesIn A W₁ W₂ hf hs hq d ρ hU.2
      simp only [dynX, hf, ihc, ihd]
  | _, _, .caseOpt _ n s, ρ, hU => by
      have ihn := dynX_congr_queriesIn A W₁ W₂ hf hs hq n ρ hU.1
      have ihs : ∀ v, dynX A W₁ s (.cons v ρ) = dynX A W₂ s (.cons v ρ) :=
        fun v => dynX_congr_queriesIn A W₁ W₂ hf hs hq s (.cons v ρ) hU.2
      simp only [dynX, hf, ihn, ihs]
  | _, _, .caseSum _ l r, ρ, hU => by
      have ihl : ∀ a, dynX A W₁ l (.cons a ρ) = dynX A W₂ l (.cons a ρ) :=
        fun a => dynX_congr_queriesIn A W₁ W₂ hf hs hq l (.cons a ρ) hU.1
      have ihr : ∀ b, dynX A W₁ r (.cons b ρ) = dynX A W₂ r (.cons b ρ) :=
        fun b => dynX_congr_queriesIn A W₁ W₂ hf hs hq r (.cons b ρ) hU.2
      simp only [dynX, hf, ihl, ihr]
  | _, _, .iter _ _ body, ρ, hU => by
      have ihb : ∀ a, dynX A W₁ body (.cons a ρ) = dynX A W₂ body (.cons a ρ) :=
        fun a => dynX_congr_queriesIn A W₁ W₂ hf hs hq body (.cons a ρ) hU
      simp only [dynX, hf, ihb]
  | _, _, .findM _ _ p, ρ, hU | _, _, .anyM _ _ p, ρ, hU | _, _, .mapM _ _ p, ρ, hU => by
      have ihp : ∀ x, dynX A W₁ p (.cons x ρ) = dynX A W₂ p (.cons x ρ) :=
        fun x => dynX_congr_queriesIn A W₁ W₂ hf hs hq p (.cons x ρ) hU
      simp only [dynX, hf, ihp]
  | _, _, .consumeFirstM _ _ p _, ρ, hU => by
      have ihp : ∀ x, dynX A W₁ p (.cons x ρ) = dynX A W₂ p (.cons x ρ) :=
        fun x => dynX_congr_queriesIn A W₁ W₂ hf hs hq p (.cons x ρ) hU
      simp only [dynX, hf, ihp]
  | _, _, .foldM _ _ _ f, ρ, hU => by
      have ihf : ∀ x acc, dynX A W₁ f (.cons x (.cons acc ρ)) =
          dynX A W₂ f (.cons x (.cons acc ρ)) :=
        fun x acc => dynX_congr_queriesIn A W₁ W₂ hf hs hq f (.cons x (.cons acc ρ)) hU
      simp only [dynX, hf, ihf]

private theorem dynX_eq_exactX {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E₀ : ExtCode O) (EC₀ : ExtCodeC O I) (W : SiteD O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      dynX A W cm ρ =
        exactX A { E₀ with opX := W.f } { EC₀ with sampX := W.s, queryX := W.q } cm ρ
  | _, _, .ret e, ρ => (exprExtra_eq_exprWork { E₀ with opX := W.f } e ρ).symm
  | _, _, .sample _ e, ρ => by
      simp only [dynX, exactX, exprExtra_eq_exprWork]
  | _, _, .query _ e, ρ => by
      simp only [dynX, exactX, exprExtra_eq_exprWork]
  | _, _, .bind c k, ρ => by
      have ihc := dynX_eq_exactX A E₀ EC₀ W c ρ
      have ihk : ∀ x, dynX A W k (.cons x ρ) =
          exactX A { E₀ with opX := W.f } { EC₀ with sampX := W.s, queryX := W.q } k (.cons x ρ) :=
        fun x => dynX_eq_exactX A E₀ EC₀ W k (.cons x ρ)
      simp only [dynX, exactX, ihc, ihk]
  | _, _, .ite _ c d, ρ => by
      have ihc := dynX_eq_exactX A E₀ EC₀ W c ρ
      have ihd := dynX_eq_exactX A E₀ EC₀ W d ρ
      simp only [dynX, exactX, exprExtra_eq_exprWork, ihc, ihd]
  | _, _, .caseOpt _ n s, ρ => by
      have ihn := dynX_eq_exactX A E₀ EC₀ W n ρ
      have ihs : ∀ v, dynX A W s (.cons v ρ) =
          exactX A { E₀ with opX := W.f } { EC₀ with sampX := W.s, queryX := W.q } s (.cons v ρ) :=
        fun v => dynX_eq_exactX A E₀ EC₀ W s (.cons v ρ)
      simp only [dynX, exactX, exprExtra_eq_exprWork, ihn, ihs]
  | _, _, .caseSum _ l r, ρ => by
      have ihl : ∀ a, dynX A W l (.cons a ρ) =
          exactX A { E₀ with opX := W.f } { EC₀ with sampX := W.s, queryX := W.q } l (.cons a ρ) :=
        fun a => dynX_eq_exactX A E₀ EC₀ W l (.cons a ρ)
      have ihr : ∀ b, dynX A W r (.cons b ρ) =
          exactX A { E₀ with opX := W.f } { EC₀ with sampX := W.s, queryX := W.q } r (.cons b ρ) :=
        fun b => dynX_eq_exactX A E₀ EC₀ W r (.cons b ρ)
      simp only [dynX, exactX, exprExtra_eq_exprWork, ihl, ihr]
  | _, _, .iter _ _ body, ρ => by
      have ihb : ∀ a, dynX A W body (.cons a ρ) =
          exactX A { E₀ with opX := W.f } { EC₀ with sampX := W.s, queryX := W.q }
            body (.cons a ρ) :=
        fun a => dynX_eq_exactX A E₀ EC₀ W body (.cons a ρ)
      simp only [dynX, exactX, exprExtra_eq_exprWork, ihb]
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ => by
      have ihp : ∀ x, dynX A W p (.cons x ρ) =
          exactX A { E₀ with opX := W.f } { EC₀ with sampX := W.s, queryX := W.q } p (.cons x ρ) :=
        fun x => dynX_eq_exactX A E₀ EC₀ W p (.cons x ρ)
      simp only [dynX, exactX, exprExtra_eq_exprWork, ihp]
  | _, _, .consumeFirstM _ _ p _, ρ => by
      have ihp : ∀ x, dynX A W p (.cons x ρ) =
          exactX A { E₀ with opX := W.f } { EC₀ with sampX := W.s, queryX := W.q } p (.cons x ρ) :=
        fun x => dynX_eq_exactX A E₀ EC₀ W p (.cons x ρ)
      simp only [dynX, exactX, exprExtra_eq_exprWork, ihp]
  | _, _, .foldM _ _ _ f, ρ => by
      have ihf : ∀ x acc, dynX A W f (.cons x (.cons acc ρ)) =
          exactX A { E₀ with opX := W.f } { EC₀ with sampX := W.s, queryX := W.q }
            f (.cons x (.cons acc ρ)) :=
        fun x acc => dynX_eq_exactX A E₀ EC₀ W f (.cons x (.cons acc ρ))
      simp only [dynX, exactX, exprExtra_eq_exprWork, ihf]

private theorem compSum_affine_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (K_e K_s qSlope qBase : ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compSum ⟨fun e => K_e * e.cost, fun _ => K_s, fun g => qSlope * I.qCost g + qBase⟩ cm ≤
        (K_e + K_s + qSlope + qBase) * cm.cost
  | _, _, .ret e => by
      dsimp only [compSum, Comp.cost]
      exact (Nat.mul_le_mul_right e.cost (show K_e ≤ K_e + K_s + qSlope + qBase by omega)).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _))
  | _, _, .bind c k => by
      have ihc := compSum_affine_le K_e K_s qSlope qBase c
      have ihk := compSum_affine_le K_e K_s qSlope qBase k
      simp only [compSum, Comp.cost, Nat.mul_add]
      omega
  | _, _, .ite b c d => by
      have ihc := compSum_affine_le K_e K_s qSlope qBase c
      have ihd := compSum_affine_le K_e K_s qSlope qBase d
      have hm1 : (K_e + K_s + qSlope + qBase) * c.cost ≤
          (K_e + K_s + qSlope + qBase) * max c.cost d.cost :=
        Nat.mul_le_mul_left _ (le_max_left _ _)
      have hm2 : (K_e + K_s + qSlope + qBase) * d.cost ≤
          (K_e + K_s + qSlope + qBase) * max c.cost d.cost :=
        Nat.mul_le_mul_left _ (le_max_right _ _)
      have hb : K_e * b.cost ≤ (K_e + K_s + qSlope + qBase) * b.cost :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [compSum, Comp.cost, Nat.mul_add, Nat.mul_one]
      omega
  | _, _, .caseOpt e n s => by
      have ihn := compSum_affine_le K_e K_s qSlope qBase n
      have ihs := compSum_affine_le K_e K_s qSlope qBase s
      have hm1 : (K_e + K_s + qSlope + qBase) * n.cost ≤
          (K_e + K_s + qSlope + qBase) * max n.cost s.cost :=
        Nat.mul_le_mul_left _ (le_max_left _ _)
      have hm2 : (K_e + K_s + qSlope + qBase) * s.cost ≤
          (K_e + K_s + qSlope + qBase) * max n.cost s.cost :=
        Nat.mul_le_mul_left _ (le_max_right _ _)
      have he : K_e * e.cost ≤ (K_e + K_s + qSlope + qBase) * e.cost :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [compSum, Comp.cost, Nat.mul_add, Nat.mul_one]
      omega
  | _, _, .caseSum e l r => by
      have ihl := compSum_affine_le K_e K_s qSlope qBase l
      have ihr := compSum_affine_le K_e K_s qSlope qBase r
      have hm1 : (K_e + K_s + qSlope + qBase) * l.cost ≤
          (K_e + K_s + qSlope + qBase) * max l.cost r.cost :=
        Nat.mul_le_mul_left _ (le_max_left _ _)
      have hm2 : (K_e + K_s + qSlope + qBase) * r.cost ≤
          (K_e + K_s + qSlope + qBase) * max l.cost r.cost :=
        Nat.mul_le_mul_left _ (le_max_right _ _)
      have he : K_e * e.cost ≤ (K_e + K_s + qSlope + qBase) * e.cost :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [compSum, Comp.cost, Nat.mul_add, Nat.mul_one]
      omega
  | _, _, .sample s e => by
      have he1 := ReductionDsl.Expr.one_le_cost e
      have h1 : K_e * e.cost + K_s ≤ (K_e + K_s) * e.cost := by
        rw [Nat.add_mul]
        have : K_s * 1 ≤ K_s * e.cost := Nat.mul_le_mul_left K_s he1
        omega
      have h2 : (K_e + K_s) * e.cost ≤ (K_e + K_s + qSlope + qBase) * (e.cost + I.smp.sCost s) :=
        Nat.mul_le_mul (by omega) (by omega)
      simp only [compSum, Comp.cost]
      omega
  | _, _, .query g e => by
      have he1 := ReductionDsl.Expr.one_le_cost e
      have h1 : K_e * e.cost + qBase ≤ (K_e + K_s + qSlope + qBase) * e.cost := by
        have : (K_e + qBase) * e.cost ≤ (K_e + K_s + qSlope + qBase) * e.cost :=
          Nat.mul_le_mul_right _ (by omega)
        have hq1 : qBase * 1 ≤ qBase * e.cost := Nat.mul_le_mul_left qBase he1
        rw [Nat.add_mul] at this
        omega
      have h2 : qSlope * I.qCost g ≤ (K_e + K_s + qSlope + qBase) * I.qCost g :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [compSum, Comp.cost, Nat.mul_add]
      omega
  | _, _, .iter n e body => by
      have ihb := compSum_affine_le K_e K_s qSlope qBase body
      have hm := Nat.mul_le_mul_left n ihb
      have he : K_e * e.cost ≤ (K_e + K_s + qSlope + qBase) * e.cost :=
        Nat.mul_le_mul_right _ (by omega)
      have hring : (K_e + K_s + qSlope + qBase) * (e.cost + n * (body.cost + 1) + 1) =
          (K_e + K_s + qSlope + qBase) * e.cost +
            n * ((K_e + K_s + qSlope + qBase) * body.cost) +
            (K_e + K_s + qSlope + qBase) * n + (K_e + K_s + qSlope + qBase) := by ring
      simp only [compSum, Comp.cost]
      omega
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p => by
      have ihp := compSum_affine_le K_e K_s qSlope qBase p
      have hm := Nat.mul_le_mul_left K ihp
      have hl : K_e * l.cost ≤ (K_e + K_s + qSlope + qBase) * l.cost :=
        Nat.mul_le_mul_right _ (by omega)
      have hring : (K_e + K_s + qSlope + qBase) * (l.cost + K * (p.cost + 1) + 1) =
          (K_e + K_s + qSlope + qBase) * l.cost +
            K * ((K_e + K_s + qSlope + qBase) * p.cost) +
            (K_e + K_s + qSlope + qBase) * K + (K_e + K_s + qSlope + qBase) := by ring
      simp only [compSum, Comp.cost]
      omega
  | _, _, .consumeFirstM K l p mk => by
      have ihp := compSum_affine_le K_e K_s qSlope qBase p
      have hmk : K_e * mk.cost ≤ (K_e + K_s + qSlope + qBase) * mk.cost :=
        Nat.mul_le_mul_right _ (by omega)
      have hm := Nat.mul_le_mul_left K (Nat.add_le_add ihp hmk)
      have hl : K_e * l.cost ≤ (K_e + K_s + qSlope + qBase) * l.cost :=
        Nat.mul_le_mul_right _ (by omega)
      have hring : (K_e + K_s + qSlope + qBase) * (l.cost + K * (p.cost + mk.cost + 1) + 1) =
          (K_e + K_s + qSlope + qBase) * l.cost +
            K * ((K_e + K_s + qSlope + qBase) * p.cost + (K_e + K_s + qSlope + qBase) * mk.cost) +
            (K_e + K_s + qSlope + qBase) * K + (K_e + K_s + qSlope + qBase) := by ring
      simp only [compSum, Comp.cost]
      omega
  | _, _, .foldM K l z f => by
      have ihf := compSum_affine_le K_e K_s qSlope qBase f
      have hm := Nat.mul_le_mul_left K ihf
      have hl : K_e * l.cost ≤ (K_e + K_s + qSlope + qBase) * l.cost :=
        Nat.mul_le_mul_right _ (by omega)
      have hz : K_e * z.cost ≤ (K_e + K_s + qSlope + qBase) * z.cost :=
        Nat.mul_le_mul_right _ (by omega)
      have hring : (K_e + K_s + qSlope + qBase) * (l.cost + z.cost + K * (f.cost + 1) + 1) =
          (K_e + K_s + qSlope + qBase) * l.cost + (K_e + K_s + qSlope + qBase) * z.cost +
            K * ((K_e + K_s + qSlope + qBase) * f.cost) +
            (K_e + K_s + qSlope + qBase) * K + (K_e + K_s + qSlope + qBase) := by ring
      simp only [compSum, Comp.cost]
      omega

/-- **Run-local `dynX` bound by `sessCompFuelPoly W_cap qSlope qBase cm.cost`** on any environment
`Env.Fits B ρ` with `B + cm.cost + cm.nq * aB ≤ W_cap`, `CompOps sessPureOpB cm`, `QueriesIn U cm`,
and `qc.XQ g x + 6 ≤ qSlope * J_re.qCost g + qBase` on `U`-tags. -/
theorem dynX_sessDynKit_le_poly {ℓ w aB W_cap qSlope qBase : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (M : RAMMacros)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) A)
    (hA : ∀ g qv y, A g qv y →
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).Fits aB y)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {U : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Prop}
    (hQ : ∀ g, U g →
      ∀ x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote,
        ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).Fits W_cap x →
        qc.XQ g x + 6 ≤
          qSlope * (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).qCost g + qBase)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Γ t)
    (hOps : CompOps sessPureOpB cm)
    (hU : QueriesIn
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) U cm)
    {B : ℕ} (ρ : Env Γ) (hρ : Env.Fits B ρ) (hB : B + cm.cost + cm.nq * aB ≤ W_cap) :
    dynX A (sessDynKit hw64 hw192 M hfin qc).W cm ρ ≤
      sessCompFuelPoly W_cap qSlope qBase cm.cost := by
  classical
  let hw0 : 0 < w := by omega
  let O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
  let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
  let kit := sessDynKit hw64 hw192 M hfin qc
  let W_clamp : SiteD O J_re :=
    { f := kit.W.f
      s := kit.W.s
      q := fun g x => if U g then kit.W.q g x else 0 }
  have hcongr : dynX A kit.W cm ρ = dynX A W_clamp cm ρ :=
    dynX_congr_queriesIn A kit.W W_clamp rfl rfl
      (fun g hg x => by
        dsimp only [W_clamp]
        split
        · rfl
        · rename_i hneg; exact absurd hg hneg) cm ρ hU
  rw [hcongr, dynX_eq_exactX A (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
    (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (sessBaseExtCodeC w hw0 qc)) W_clamp cm ρ]
  let K_e : ℕ := 1377 * (1 + 4 * ioM W_cap)
  let sw : SiteW O J_re := ⟨fun e => K_e * e.cost, fun _ => 6,
    fun g => qSlope * J_re.qCost g + qBase⟩
  have hfHonest : OpTableOKHonestOn kit.W.f sessPureOpB 1377 := by
    intro o _ x
    have hio := sessPureOpSz_le_ioW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw64 o x
    change 1377 * (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost o +
        1377 * sessPureOpSz ℓ Pt w o x ≤
      1377 * ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost o +
        (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).ioW o x)
    omega
  have hOpsCap : ReductionDsl.OpsIoCapped (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      W_cap (ioM W_cap) :=
    ReductionDsl.OpsIoCapped.of_poly (ReductionDsl.atomicSig_ioPoly ℓ Pt)
      (ReductionDsl.atomicSessionOps_ioPoly ℓ Pt C K Dh encPt encT decT lam) W_cap
  have hle1 := exactX_le_compSumRQ A
    { sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w with opX := W_clamp.f }
    { reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (sessBaseExtCodeC w hw0 qc) with sampX := W_clamp.s, queryX := W_clamp.q }
    (sessOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam)
    (sessReSampI_sampSizeHonest ℓ Pt W C K Dh encPt encT decT lam I hw0)
    aB hA sw (fun e _ => ExprOps sessPureOpB e)
    (fun e B' ρ' hρ' hB' he => by
      rw [exprExtra_eq_exprWork]
      change exprWork kit.W.f e ρ' ≤ K_e * e.cost
      have hIo := exprCalls_ioCapped (ReductionDsl.atomicSig_ioCapSound ℓ Pt)
        (sessOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam) e hB' ρ' hρ'
      have hst := exprWork_le_honest_static hfHonest W_cap e (workExprOps_of_exprOps e he) ρ' hIo
      have hch := ReductionDsl.Expr.ioCharge_le hOpsCap (ReductionDsl.succ_le_ioM W_cap) e
      have hch' : e.ioCharge W_cap ≤ 4 * ioM W_cap * e.cost :=
        le_trans (Nat.le_add_right _ _) hch
      have hm : 1377 * e.ioCharge W_cap ≤ 1377 * (4 * ioM W_cap * e.cost) :=
        Nat.mul_le_mul_left 1377 hch'
      dsimp only [K_e]
      have hring : 1377 * (1 + 4 * ioM W_cap) * e.cost =
          1377 * e.cost + 1377 * (4 * ioM W_cap * e.cost) := by ring
      rw [hring]
      omega)
    (fun _ _ _ _ _ _ => le_rfl)
    (fun g _ e' ρ' _ hfx => by
      dsimp only [W_clamp, sw]
      split
      · rename_i hg; exact hQ g hg (e'.eval ρ') hfx
      · exact Nat.zero_le _)
    cm B ρ hρ (sitesOK_of_compOps A cm ρ hOps) hB
  exact hle1.trans (compSum_affine_le K_e 6 qSlope qBase cm)


end DynKitAndFuelBounds

/-! ## §7. `ExtRC`/`ExtLC`/`ExtWC`, `compReq`/`compLen`, `compilePhase`, and `descBits` Bounds -/

section CodeSizeAndDescBits

open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes compNodes_le wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall CodecLayoutOK)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC ExtLC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (dslCompSize dslRedSize
  compSize_le_two_dslCompSize compOpW redOpW compilePhase_caps_op compileCodec_descBits_le_op
  compileCodec_descBits_op_lt_two_pow_63_192 compileCodec_descBits_op_lt_two_pow_64_192)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes
  bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode compileCodec)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase compileRed
  ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryW QueryL QueryR
  asmExtWC asmExtLC asmExtRC concreteCompMapCfmCode concreteCompMapCfmCode_W
  concreteCompMapCfmCode_L concreteCompMapCfmCode_R)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs compSize)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessPureOpW sessPureExtCode_extR
  sessPureExtCode_extL sessPureExtCode_extWOp sessBaseSampCode_W sessBaseSampCode_L
  sessBaseSampCode_R reSampEC_sessBaseExtCodeC_eq mkSessQueryCodeOfChal)

/-- `ExtRC C_R` for `reSampEC f (sessBaseExtCodeC w hw0 qc)` (`0 < w`, `7 ≤ C_R`). -/
theorem sessBaseExtCodeC_extRC {ℓ w C_R : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (hC : 7 ≤ C_R)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqc : QueryR C_R
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) qc)) :
    ExtRC C_R
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (sessBaseExtCodeC w hw0 qc)) := by
  rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
  exact asmExtRC _ _ concreteCompMapCfmCode (by omega)
    (sessBaseSampCode_R hw0 (by omega)) hqc (concreteCompMapCfmCode_R hC)

/-- `ExtLC C_L` for `reSampEC f (sessBaseExtCodeC w hw0 qc)` (`35 ≤ w`, `104 ≤ C_L`). -/
theorem sessBaseExtCodeC_extLC {ℓ w C_L : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw35 : 35 ≤ w) (hC : 104 ≤ C_L)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqc : QueryL C_L
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)) qc)) :
    ExtLC C_L
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)) := by
  let hw0 : 0 < w := by omega
  rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
  exact asmExtLC _ _ concreteCompMapCfmCode (by omega)
    (sessBaseSampCode_L hw35 (by omega)) hqc (concreteCompMapCfmCode_L hC)

/-- `ExtWC N` for `reSampEC f (sessBaseExtCodeC w hw0 qc)` (`0 < w`, `512 ≤ N`, `wordCap w ≤ N`). -/
theorem sessBaseExtCodeC_extWC {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) (hN : 512 ≤ N) (hcap : wordCap w ≤ N)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqc : QueryW N
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) qc)) :
    ExtWC N
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (sessBaseExtCodeC w hw0 qc)) := by
  rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
  exact asmExtWC _ _ concreteCompMapCfmCode (by omega)
    (sessBaseSampCode_W hw0 (by omega) hcap hN) hqc (concreteCompMapCfmCode_W (by omega))

/-- Every primitive tag in `mkSessQueryCodeOfChal` has `rQ = 1`, so `QueryR C_R` (`3 ≤ C_R`)
reduces purely to the challenger tags `∀ g₀, chalQC.rQ g₀ + 2 ≤ C_R`. -/
theorem mkSessQueryCodeOfChal_queryR {ℓ w cap C_R : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hC : 3 ≤ C_R)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I) (hChal : ∀ g₀ : I.Tag, chalQC.rQ g₀ + 2 ≤ C_R) :
    QueryR C_R
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (mkSessQueryCodeOfChal hI w hw0 cap chalQC)) where
  req_le g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
    · exact nomatch h
    · show 1 + 2 ≤ C_R; omega
    · show 1 + 2 ≤ C_R; omega
    · show 1 + 2 ≤ C_R; omega
    · show 1 + 2 ≤ C_R; omega
    · cases o <;> (show 1 + 2 ≤ C_R; omega)
    · dsimp only [reSampQC, mkSessQueryCodeOfChal]
      split_ifs <;> (show 1 + 2 ≤ C_R; omega)
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · show 1 + 2 ≤ C_R; omega
    · exact hChal g₀


private theorem extR_mono {S : Sig} {O : Ops S} {C₁ C₂ : ℕ} {E : ExtCode O}
    (h : ExtR C₁ E) (hle : C₁ ≤ C₂) : ExtR C₂ E where
  findB K ra rb := (h.findB K ra rb).trans (by omega)
  anyB K ra rb := (h.anyB K ra rb).trans (by omega)
  mapB K ra rb := (h.mapB K ra rb).trans (by omega)
  foldrB K ra rb rc := (h.foldrB K ra rb rc).trans (by omega)
  op o ra := (h.op o ra).trans (by omega)

/-- **Frame-window (`compReq`) upper bounds** for `sessPureExtCode` + `sessBaseExtCodeC`
(`64 ≤ w`, `7 ≤ C_R`): `compReq ≤ C_R * compNodes cm ≤ C_R * compSize cm ≤ 2 * C_R * dslCompSize cm`
(discharging `RedHolesRB.reqInit` / `reqStep` / `reqFin`). -/
theorem sess_compReq_le_nodes {ℓ w C_R : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hC : 7 ≤ C_R)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqc : QueryR C_R
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)) qc))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Γ t) :
    compReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)) cm ≤ C_R * compNodes cm :=
  compReq_le_nodes _ _ (by omega)
    (extR_mono (sessPureExtCode_extR ℓ Pt C K Dh encPt encT decT lam w hw64) hC)
    (sessBaseExtCodeC_extRC (by omega) hC qc hqc) cm


/-- **Instruction-length and wide-bit caps of `compilePhase`** for `sessPureExtCode` +
`sessBaseExtCodeC` (`64 ≤ w ≤ N`, `512 ≤ N`, `wordCap w ≤ N`, `4225 ≤ C_L`). -/
theorem sess_compilePhase_caps {ℓ w N C_L : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hwN : w ≤ N) (hN : 512 ≤ N) (hcap : wordCap w ≤ N)
    (hC : 4225 ≤ C_L)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqcW : QueryW N
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)) qc))
    (hqcL : QueryL C_L
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)) qc))
    (pc : PhaseCode) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Γ t)
    (ho : ∀ k ∈ pc.offs, k ≤ N)
    (hd : pc.dst + compReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)) cm ≤ N)
    (hl : pc.pre.length + compLen (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)) cm ≤ N) :
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
      (sessBaseExtCodeC w (by omega) qc)
    (compilePhase w E_sess EC_re pc cm).length ≤
        pc.pre.length + pc.suf.length + C_L * compSize cm + 1 ∧
      wideSum N (compilePhase w E_sess EC_re pc cm) ≤
        wideSum N pc.pre + wideSum N pc.suf + 2 * compSize cm +
          compOpW (sessPureOpW ℓ Pt) cm :=
  compilePhase_caps_op _ _ (by omega) hwN (by omega)
    (sessPureExtCode_extWOp ℓ Pt C K Dh encPt encT decT lam w hw64 (by omega) hwN)
    (sessBaseExtCodeC_extWC (by omega) hN hcap qc hqcW)
    (sessPureExtCode_extL ℓ Pt C K Dh encPt encT decT lam w hw64 hC)
    (sessBaseExtCodeC_extLC (by omega) (by omega) qc hqcL)
    pc cm ho hd hl

/-- **Closed-form `ramProgramBits` upper bound on `compilePhase`** for `sessPureExtCode` +
`sessBaseExtCodeC`. -/
theorem sess_compilePhase_ramProgramBits_le {ℓ w N C_L cP Wp K_sz : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hwN : w ≤ N) (hN : 512 ≤ N) (hcap : wordCap w ≤ N) (hC : 4225 ≤ C_L)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqcW : QueryW N
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)) qc))
    (hqcL : QueryL C_L
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)) qc))
    (pc : PhaseCode) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Γ t)
    (hpcLen : pc.pre.length + pc.suf.length ≤ cP)
    (hpcWide : wideSum N pc.pre + wideSum N pc.suf ≤ Wp)
    (ho : ∀ k ∈ pc.offs, k ≤ N)
    (hK : compSize cm ≤ K_sz)
    (hd : pc.dst + compReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)) cm ≤ N)
    (hl : pc.pre.length + compLen (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)) cm ≤ N) :
    ramProgramBits
      (compilePhase w (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
          (sessBaseExtCodeC w (by omega) qc)) pc cm) ≤
      28 * (cP + C_L * K_sz + 1 + 2) * bits (cP + C_L * K_sz + 1 + numRegs + N) +
        5 * (Wp + 2 * K_sz + compOpW (sessPureOpW ℓ Pt) cm) := by
  obtain ⟨hL, hW⟩ := sess_compilePhase_caps hw64 hwN hN hcap hC qc hqcW hqcL pc cm ho hd hl
  have hCK : C_L * compSize cm ≤ C_L * K_sz := Nat.mul_le_mul_left C_L hK
  exact ramProgramBits_le_caps (by omega) (by omega)


/-- **Whole-transducer `(compileRedB …).descBits` upper bound** for arbitrary `rc : RedCode` on
`sessPureExtCode` + `sessBaseExtCodeC`. -/
theorem sess_compileRedB_descBits_le {ℓ B w N C_L cP Wp K_sz : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hwN : w ≤ N) (hN : 512 ≤ N) (hcap : wordCap w ≤ N) (hC : 4225 ≤ C_L)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqcW : QueryW N
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)) qc))
    (hqcL : QueryL C_L
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)) qc))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) G Cd rIn aIn aOut out)
    (rc : RedCode)
    (hpre : ∀ pc ∈ [rc.init, rc.step, rc.fin],
      pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ Wp ∧
        ∀ k ∈ pc.offs, k ≤ N)
    (hK : compSize R_re.init ≤ K_sz ∧ compSize R_re.handle ≤ K_sz ∧ compSize R_re.finish ≤ K_sz)
    (hfr :
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)
      rc.init.dst + compReq E_sess EC_re R_re.init ≤ N ∧
      rc.init.pre.length + compLen E_sess EC_re R_re.init ≤ N ∧
      rc.step.dst + compReq E_sess EC_re R_re.handle ≤ N ∧
      rc.step.pre.length + compLen E_sess EC_re R_re.handle ≤ N ∧
      rc.fin.dst + compReq E_sess EC_re R_re.finish ≤ N ∧
      rc.fin.pre.length + compLen E_sess EC_re R_re.finish ≤ N) :
    (compileRedB B w (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)) R_re rc).descBits ≤
      3 * (28 * (cP + C_L * K_sz + 1 + 2) * bits (cP + C_L * K_sz + 1 + numRegs + N) +
        5 * (Wp + 2 * K_sz)) + 5 * redOpW (sessPureOpW ℓ Pt) R_re := by
  obtain ⟨d1, l1, d2, l2, d3, l3⟩ := hfr
  obtain ⟨hi1, hi2, hi3⟩ := hpre rc.init (by simp)
  obtain ⟨hs1, hs2, hs3⟩ := hpre rc.step (by simp)
  obtain ⟨hf1, hf2, hf3⟩ := hpre rc.fin (by simp)
  have b1 := sess_compilePhase_ramProgramBits_le hw64 hwN hN hcap hC qc hqcW hqcL rc.init
    R_re.init hi1 hi2 hi3 hK.1 d1 l1
  have b2 := sess_compilePhase_ramProgramBits_le hw64 hwN hN hcap hC qc hqcW hqcL rc.step
    R_re.handle hs1 hs2 hs3 hK.2.1 d2 l2
  have b3 := sess_compilePhase_ramProgramBits_le hw64 hwN hN hcap hC qc hqcW hqcL rc.fin
    R_re.finish hf1 hf2 hf3 hK.2.2 d3 l3
  dsimp only [OracleRAMTransducer.descBits, compileRedB, mkTransducer, redOpW]
  omega

/-- **Concrete `< 2 ^ 48` closure for `(compileRedB …).descBits`** whenever
`cP + C_L * K_sz + 17 + N < 2 ^ 193`, `cP + C_L * K_sz ≤ 2 ^ 32`, and
`3 * Wp + 6 * K_sz + redOpW (sessPureOpW ℓ Pt) R_re ≤ 2 ^ 44` (satisfied at `N = wordCap w`
for all `64 ≤ w ≤ 192`). -/
theorem sess_compileRedB_descBits_lt_two_pow_48 {ℓ B w N C_L cP Wp K_sz : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hwN : w ≤ N) (hN : 512 ≤ N) (hcap : wordCap w ≤ N) (hC : 4225 ≤ C_L)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqcW : QueryW N
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)) qc))
    (hqcL : QueryL C_L
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)) qc))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) G Cd rIn aIn aOut out)
    (rc : RedCode)
    (hpre : ∀ pc ∈ [rc.init, rc.step, rc.fin],
      pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ Wp ∧
        ∀ k ∈ pc.offs, k ≤ N)
    (hK : compSize R_re.init ≤ K_sz ∧ compSize R_re.handle ≤ K_sz ∧ compSize R_re.finish ≤ K_sz)
    (hfr :
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)
      rc.init.dst + compReq E_sess EC_re R_re.init ≤ N ∧
      rc.init.pre.length + compLen E_sess EC_re R_re.init ≤ N ∧
      rc.step.dst + compReq E_sess EC_re R_re.handle ≤ N ∧
      rc.step.pre.length + compLen E_sess EC_re R_re.handle ≤ N ∧
      rc.fin.dst + compReq E_sess EC_re R_re.finish ≤ N ∧
      rc.fin.pre.length + compLen E_sess EC_re R_re.finish ≤ N)
    (hBits193 : cP + C_L * K_sz + 17 + N < 2 ^ 193)
    (hLen32 : cP + C_L * K_sz ≤ 2 ^ 32)
    (hWide44 : 3 * Wp + 6 * K_sz + redOpW (sessPureOpW ℓ Pt) R_re ≤ 2 ^ 44) :
    (compileRedB B w (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)) R_re rc).descBits < 2 ^ 48 := by
  have hD := sess_compileRedB_descBits_le (B := B) hw64 hwN hN hcap hC qc hqcW hqcL R_re rc hpre hK
    hfr
  simp only [numRegs] at hD
  have hb193 : bits (cP + C_L * K_sz + 1 + 16 + N) ≤ 193 :=
    bits_le_of_lt_two_pow (by omega) (by omega)
  have hm : 28 * (cP + C_L * K_sz + 1 + 2) * bits (cP + C_L * K_sz + 1 + 16 + N) ≤
      28 * (2 ^ 32 + 3) * 193 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 28 (by omega)) hb193
  have e32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have e44 : (2 : ℕ) ^ 44 = 17592186044416 := by norm_num
  have e48 : (2 : ℕ) ^ 48 = 281474976710656 := by norm_num
  omega


end CodeSizeAndDescBits

end Computational.Proofs.WordRAM.Session.Fig8AstOps
