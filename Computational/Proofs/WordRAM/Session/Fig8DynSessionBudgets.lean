/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.TransducerLink2  -- proof-setup: allow-public-import advQuerySitesAux appears in Fig8TransducerCodeCaps
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported code-cap theorems
public import Computational.Proofs.WordRAM.Session.BankedCodeCapsBase
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import compileDynFig8Red, dynFig8CompiledReds, and dynSessionRAMReds appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore  -- proof-setup: allow-public-import §0–§2 declarations are re-exported by Fig8DynSessionBudgets
public import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps  -- proof-setup: allow-public-import pureCodeCapB, fsCodeCapOpB, and fig8CodeCapOpB appear in exported theorems
public import Computational.Proofs.WordRAM.Session.PrependConstIds  -- proof-setup: allow-public-import prependDescBitsCap appears in Fig8TransducerCodeCaps.descBits_prepend_lt
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.SessOpAnsCap

/-!
# Dynamic `Fig8` Session Budgets, Query Bounds, Transducer Code Caps, & Regime Witnesses (`Session/Fig8DynSessionBudgets`, C7C)

**Not trusted.** Complete barrel & code-cap surface for C7C's slice of `#22` (`TCH-2` Session `s3`
`Fig8` slice):

* Re-exports all **55** public declarations from `Fig8DynSessionBudgetsCore` (`§0` Regime A/B
  satisfiability witnesses, `§1` `fig8SrcCap` lifted phase-cost bounds & `660`-slope / `930`-slope
  `SessAdv1Spec` total-fuel inequalities, and `§2` syntactic `qPrim`/`qGame` + semantic `qOut`
  bounds across all 10 dynamic `Fig8` reductions).
* `§3` **`Fig8TransducerCodeCaps` across all 10 dynamic `Fig8` reductions** (valid for **all**
  `xS : ℕ`, covering both `fig8XSTight ℓ n_red q` on `#40/#41` and `dynFig8XS ℓ n_red q` on
  `dynFig8CompiledReds` / `(dynSessionRAMReds …).fig8`):
  `T.r = 16`, `6 ≤ T.r ∧ T.r ≤ 256`, `T.initP.length + T.handleP.length + T.finishP.length ≤ 2 ^ 42`,
  `T.descBits ≤ 2 ^ 55`, `6 * T.descBits + prependDescBitsCap < 2 ^ 64`, and
  `(advQuerySitesAux 0 p).length < 2 ^ 64` on all 3 phases.
* `§4` **End-to-end Regime A (`ℓ = 64` & `ℓ = 999999`, including 8-hop `sessionTimeH`) & Regime B
  (`w = 192, ℓ = 999999, n_red = 2 ^ 130, q = 2 ^ 30`, zero `ramWireMax`) witnesses** at concrete
  `Pt := BitVec 256` instantiating `§0` + `§1` + `§2` + `§3` jointly.

LEAVES: `#22` (`TCH-2` Session `s3`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (CKAOp CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessageProtoCodec
  maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (lIds)
open CryptoGames.SM (SMOp admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes idsOf ratchetCostBudgetN sessionCostedReductionsBounded toU8
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq vecU8)
open CryptoVerification.E2E.Abstract (sessionIOBound sessionTimeH)
open CryptoVerification.E2E.RAM (CkaG Fig8G Fig8RAMReds FsG PrngG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (GRedBounded ratchetCostBudget)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits OracleRAMTransducer RAMInstr RAMWidthOK RAMWordWindow
  ramProgramBits)
open ReductionDsl (AtomicBaseUnif AtomicCurveCheckOp AtomicPureOp AtomicPtDecOp AtomicSort
  AtomicSpqrKemOp BV256 Comp CostedReduction Expr FSAEADTag GameCodec IdKey Iface OTCCATag Ops
  PlainT SMTag Sig Ty UniformSamplerTag Var atomicFig8Ops atomicFsOps atomicPtDecOps atomicPureOps
  atomicCurveCheckOps atomicSessionOps atomicSig atomicSpqrKemOps bits ckaTargetIface
  coinOnlyBaseIface fig8SmCodec fig8SmIface fsaeadHeaderIface liftRen lpubT prngTargetIface
  reductionSizeBudget slotOtccaTargetIface top2Ren wireSaltCtT)
open SessionPrim (SessOp sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets

export Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (
  fig8DynBudgets_regimeA_params
  fig8DynBudgets_regimeA_maxℓ_params
  fig8DynBudgets_regimeA_timeH_maxℓ_params
  fig8DynBudgets_regimeB_maxℓ_params
)
export Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (
  fig8InitTD
  fig8FinTD
  fig8XSTight
  fig8XSTight_le_dynFig8XS
  q_lt_two_pow_192_of_hq32
)
export Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (
  fig8SrcCap_le_linear
  fig8SrcCap_le_linear_of_hq32
  fig8SrcCap_le_linear_of_slice
  dynFig8SingleRed_lifted_phaseLe
  dynSinglePair_compileCkaAtomic
)
export Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (
  dynSinglePairSelf_compileSmAtomic
  dynSinglePairSelf_compileCkaAtomic
  dynSinglePairSelf_compilePrngAtomic
  dynSinglePairSelf_compileFsAtomic
)
export Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (
  dynSinglePairSelf_redCKAAuth
  dynSinglePairSelf_redPRNGAuth
  dynSinglePairSelf_redCKAPriv
  dynSinglePairSelf_redCKAPrivU
  dynSinglePairSelf_redPRNGPriv
)
export Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (
  dynSinglePairSelf_redFSPriv
  dynSinglePairSelf_redFSPrivCoin
  dynFig8ChallSim_lifted_phaseLe
  dynFig8PrivRedB_lifted_phaseLe
  dynFig8RedCKAAuth_lifted_phaseLe
)
export Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (
  dynFig8RedPRNGAuth_lifted_phaseLe
  dynFig8RedFSAuth_lifted_phaseLe
  dynFig8RedCKAPriv_lifted_phaseLe
  dynFig8RedCKAPrivU_lifted_phaseLe
  dynFig8RedPRNGPriv_lifted_phaseLe
)
export Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (
  dynFig8RedFSPriv_lifted_phaseLe
  dynFig8RedFSPrivCoin_lifted_phaseLe
  fig8_fuel_sum_660
  compileDynFig8Red_fuel_sum_660
  fig8_tight_step_le_compileDynFig8Red
)
export Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (
  compileDynFig8Red_fuel_sum_930
  compileDynFig8Red_fuel_sum_930_of_slice
  wFig8Prim
  wFig8Game
  Fig8SyntacticQueryPkg
)
export Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (
  dynFig8ChallSim_queryPkg
  dynFig8PrivRedB_queryPkg
  dynFig8RedCKAAuth_queryPkg
  dynFig8RedPRNGAuth_queryPkg
  dynFig8RedFSAuth_queryPkg
)
export Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (
  dynFig8RedCKAPriv_queryPkg
  dynFig8RedCKAPrivU_queryPkg
  dynFig8RedPRNGPriv_queryPkg
  dynFig8RedFSPriv_queryPkg
  dynFig8RedFSPrivCoin_queryPkg
)
export Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (
  DynFig8SemanticQOutPkg
  dynFig8_semanticQOut_clamped
)
export Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (
  pureCodeCapB
  fsCodeCapOpB
  fig8CodeCapOpB
)
export Computational.Proofs.WordRAM.Session.BankedCodeCapsBase (
  Fig8BaseQCCaps
  sessPureOpWK
)

open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr aeadEncExpr appAux eqMExpr fsRecvExpr
  fsSendExpr unitsPowExpr)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybOpMacro multiMacroBundle
  prgZeroMacroBundle slotSwMacroBundle swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureComp)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr chainGenExpr eqFig8PubAdExpr eqWireSignalHdrExpr idKeyLitExpr lHeaderExpr lPubOfExpr
  optBytesEqExpr pkLitExpr saltOfSlotAdExpr sampleIdealComp signalEncodeSerOnlyExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro compileCkaAtomic compileFsAtomic
  compilePrngAtomic compileSmAtomic fig8AdaptQ fig8AdaptR fig8RedsInst fig8SplitIn smOpMacro)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiAtomic
  ensureSessInit hybSessStTy initHybSessStExpr initRealSessComp initSlotSessComp liftBaseSamp
  liftFsCoinComp liftFsExpr liftFsSlotComp liftNoQuerySlotComp liftSlotHybStep mapRrWithPubExpr
  realChStep realCrStep realCsStep realDlStep realIjStep realTrStep routerQueryMacro runLazyPubSess
  slotChStep slotCrStep slotCsStep slotDlStep slotIjStep slotTrStep)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compLitK)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.BankedCodeCapsBase (capAt_le_192 ckaQC_caps
  compileDynFig8Base_staticCaps dynFig8SingleRed_lifted_sums elimDynRed_lifted_sums
  fig8_hWidth_consequences fsQC_caps mkBaseQCCaps_of_pointwise prngQC_caps qc_width_bounds
  redOps_fig8Cap_elimDynRed_of_inst)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT defaultIdKey dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8ChallSim dynFig8PrivRedB
  dynFig8RedCKAAuth dynFig8RedCKAPriv dynFig8RedCKAPrivU dynFig8RedFSPriv dynFig8RedFSPrivCoin
  dynFig8RedPRNGAuth dynFig8RedPRNGPriv redOps_dynFig8SingleRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFig8RedFSAuth dynFig8RedFSAuthExt_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynFig8Red dynFig8CompiledReds
  dynFig8Dst dynFig8FB dynFig8HB dynFig8SmCodecCode dynFig8XF dynFig8XI dynFig8XS)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (compOps_substQueryComp
  redOps_compilePureAuxRed redOps_dummyFig8SmRed redOps_guardRed redOps_substQueryRed)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed sessBaseIface
  sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen fig8SmCodecCode_small
  fig8SmDesLen_le fig8SmQDesCode fig8SmQDesLen fig8SmSerLen_le phaseDesLen sLayPtDesLen_eq
  sLayPtPlainLen sp_fig8SmQDesCode sp_phaseDesCode)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8QC fsQC prngQC)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (fig8StepTD fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (f8SessQueryCode_tight
  f8SessQueryCode_tight_queryL f8SessQueryCode_tight_queryR f8SessQueryCode_tight_queryW)
open Computational.Proofs.WordRAM.Session.FsExtCode (compOps_compilePureComp exprOps_compilePureExpr)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap)
open Computational.Proofs.WordRAM.Session.PrependConstIds (prependDescBitsCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (sessOpAnsCap sessOpOfBaseTag)

/-! ## §3. Transducer Code-Size, `descBits`, & Query-Site Caps (`Fig8TransducerCodeCaps`) -/

/-- Complete structural `SessAdv1Spec` code-size, description-bit, register, and query-site caps
for a compiled dynamic `Fig8` `OracleRAMTransducer`. -/
structure Fig8TransducerCodeCaps (T : OracleRAMTransducer) : Prop where
  r_eq : T.r = 16
  r_bounds : 6 ≤ T.r ∧ T.r ≤ 256
  progLen_le : T.initP.length + T.handleP.length + T.finishP.length ≤ 2 ^ 42
  descBits_le : T.descBits ≤ 2 ^ 55
  querySites_lt :
    (advQuerySitesAux 0 T.initP).length < 2 ^ 64 ∧
    (advQuerySitesAux 0 T.handleP).length < 2 ^ 64 ∧
    (advQuerySitesAux 0 T.finishP).length < 2 ^ 64

/-- `6 * T.descBits + prependDescBitsCap < 2 ^ 64` corollary for `prependConstIds` / `SessAdv1Spec`. -/
theorem Fig8TransducerCodeCaps.descBits_prepend_lt {T : OracleRAMTransducer}
    (h : Fig8TransducerCodeCaps T) :
    6 * T.descBits + prependDescBitsCap < 2 ^ 64 := by
  have hd := h.descBits_le
  have hp : prependDescBitsCap = 65536 := rfl
  rw [hp]
  omega

/-- `advQuerySitesAux` never exceeds the instruction count of `xs`. -/
theorem advQuerySitesAux_length_le {r : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r)), (advQuerySitesAux pc xs).length ≤ xs.length :=
  BankedCodeCapsBase.advQuerySitesAux_length_le

/-! ### §3.1 Syntactic Pure-Cost + Small-HMAC Operator Predicate across All 10 Dynamic `Fig8` Reductions -/

section CodeCapMacroOps

variable {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}

private abbrev fsCapPred : (atomicFsOps ℓ Pt C encT).Op → Prop := fun o => fsCodeCapOpB o = true
private abbrev fig8CapPred {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → Prop := fun o => fig8CodeCapOpB o = true

section LiftFsCapOps
variable [DecidableEq Pt] [Zero Pt] {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {lam : Pt}

private theorem exprOps_liftFsExpr_cap {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) (h : ExprOps fsCapPred e) :
    ExprOps fig8CapPred (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e) := by
  induction e with
  | op o _ ih =>
      rcases o with _ | (_ | symOp)
      · exact ⟨h.1, ih h.2⟩
      · exact ⟨rfl, ih h.2⟩
      · exact ⟨by cases symOp <;> exact h.1, ih h.2⟩
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2 | pair _ _ ih1 ih2
  | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2
  | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩

private theorem compOps_liftBaseSamp_cap [SampleableType Pt] {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : UniformSamplerTag AtomicBaseUnif) (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ((ReductionDsl.atomicBaseSamplers ℓ Pt).sDom s))
    (he : ExprOps fig8CapPred e) : CompOps fig8CapPred (liftBaseSamp s e) := by
  rcases s with _ | _ | (_ | _ | _) <;> exact he

private theorem compOps_liftFsCoinComp_cap [SampleableType Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t),
      CompOps fsCapPred c → CompOps fig8CapPred (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) c)
  | _, _, .ret e, h => exprOps_liftFsExpr_cap e h
  | _, _, .bind c k, h => ⟨compOps_liftFsCoinComp_cap c h.1, compOps_liftFsCoinComp_cap k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h => ⟨exprOps_liftFsExpr_cap b h.1, compOps_liftFsCoinComp_cap c h.2.1, compOps_liftFsCoinComp_cap d h.2.2⟩
  | _, _, .sample s e, h => compOps_liftBaseSamp_cap s _ (exprOps_liftFsExpr_cap e h)
  | _, _, .query g _, _ => nomatch g
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h => ⟨exprOps_liftFsExpr_cap e h.1, compOps_liftFsCoinComp_cap b h.2⟩
  | _, _, .consumeFirstM _ l p mk, h => ⟨exprOps_liftFsExpr_cap l h.1, compOps_liftFsCoinComp_cap p h.2.1, exprOps_liftFsExpr_cap mk h.2.2⟩
  | _, _, .foldM _ l z f, h => ⟨exprOps_liftFsExpr_cap l h.1, exprOps_liftFsExpr_cap z h.2.1, compOps_liftFsCoinComp_cap f h.2.2⟩

private theorem compOps_liftFsSlotComp_cap [SampleableType Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t),
      CompOps fsCapPred c → CompOps fig8CapPred (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c)
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => exprOps_liftFsExpr_cap e h
  | _, _, .bind c k, h => ⟨compOps_liftFsSlotComp_cap c h.1, compOps_liftFsSlotComp_cap k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h => ⟨exprOps_liftFsExpr_cap b h.1, compOps_liftFsSlotComp_cap c h.2.1, compOps_liftFsSlotComp_cap d h.2.2⟩
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h => ⟨exprOps_liftFsExpr_cap e h.1, compOps_liftFsSlotComp_cap b h.2⟩
  | _, _, .consumeFirstM _ l p mk, h => ⟨exprOps_liftFsExpr_cap l h.1, compOps_liftFsSlotComp_cap p h.2.1, exprOps_liftFsExpr_cap mk h.2.2⟩
  | _, _, .foldM _ l z f, h => ⟨exprOps_liftFsExpr_cap l h.1, exprOps_liftFsExpr_cap z h.2.1, compOps_liftFsSlotComp_cap f h.2.2⟩

private theorem compOps_liftNoQuerySlotComp_cap [SampleableType Pt]
    (dflt : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] (.opt wireSaltCtT))
    (dfltM : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] (.opt PlainT))
    (hd : ExprOps fig8CapPred dflt) (hdM : ExprOps fig8CapPred dfltM) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t),
      CompOps fsCapPred c → CompOps fig8CapPred (liftNoQuerySlotComp dflt dfltM c)
  | _, _, .ret e, h => exprOps_liftFsExpr_cap e h
  | _, _, .bind c k, h => ⟨compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM c h.1, compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_liftFsExpr_cap b h.1, compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM c h.2.1, compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM d h.2.2⟩
  | _, _, .sample s e, h => compOps_liftBaseSamp_cap s _ (exprOps_liftFsExpr_cap e h)
  | _, _, .query OTCCATag.enc _, _ => (exprOps_renameM dflt _).2 hd
  | _, _, .query OTCCATag.dec _, _ => (exprOps_renameM dfltM _).2 hdM
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h => ⟨exprOps_liftFsExpr_cap e h.1, compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM b h.2⟩
  | _, _, .consumeFirstM _ l p mk, h => ⟨exprOps_liftFsExpr_cap l h.1, compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM p h.2.1, exprOps_liftFsExpr_cap mk h.2.2⟩
  | _, _, .foldM _ l z f, h => ⟨exprOps_liftFsExpr_cap l h.1, exprOps_liftFsExpr_cap z h.2.1, compOps_liftNoQuerySlotComp_cap dflt dfltM hd hdM f h.2.2⟩

end LiftFsCapOps

private theorem fs_exprOps_pkLit_cap {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) :=
  ⟨rfl, by show pureCodeCapB (.pbytesLit 32 _) = true; simp [pureCodeCapB, compLitK, vecU8, toU8, pk.bytes.toList_length], trivial⟩

private theorem fs_exprOps_idKeyLit_cap {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) :=
  ⟨rfl, by show pureCodeCapB (.pbytesLit 32 _) = true; simp [pureCodeCapB, compLitK, vecU8, toU8, ik.publicKey.bytes.toList_length], trivial⟩

private theorem fs_exprOps_optBytesEq_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base (.bytes 32)))) (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) :
    ExprOps fsCapPred (optBytesEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, trivial, trivial⟩⟩⟩

private theorem fs_exprOps_eqFig8PubAd_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.fig8PubAdT) (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) :
    ExprOps fsCapPred (eqFig8PubAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩,
   ⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, ⟨rfl, ⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩⟩⟩⟩,
   ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, fs_exprOps_optBytesEq_cap _ _ trivial trivial⟩⟩

private theorem fs_exprOps_lPubOf_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) (hc : ExprOps fsCapPred cV) :
    ExprOps fsCapPred (lPubOfExpr ℓ Pt C encT cV) := by
  dsimp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, ExprOps]
  exact ⟨hc, ⟨rfl, rfl, trivial, by show pureCodeCapB (.bytesLit 8 (List.replicate 8 0#8)) = true; simp [pureCodeCapB, compLitK], trivial⟩, trivial, trivial, trivial, trivial, trivial⟩

private theorem fs_exprOps_lHeader_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.slotAdT) (ha : ExprOps fsCapPred aE) :
    ExprOps fsCapPred (lHeaderExpr ℓ Pt C encT aE) := by
  dsimp only [lHeaderExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk, ExprOps]
  refine ⟨ha, ?_⟩; repeat' first | exact fs_exprOps_pkLit_cap _ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fs_exprOps_eqWireSignalHdr_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.wireSignalHdrT) (hx : ExprOps fsCapPred x) (hy : ExprOps fsCapPred y) :
    ExprOps fsCapPred (eqWireSignalHdrExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, fs_exprOps_optBytesEq_cap _ _ trivial trivial⟩

private theorem fs_exprOps_aeadKEnc_cap (idOf : Party → IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (aeadKEncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKEncExpr, saltOfSlotAdExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk, ExprOps]
  repeat' first | exact fs_exprOps_pkLit_cap _ | exact fs_exprOps_idKeyLit_cap _ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fs_exprOps_aeadKDec_cap (idOf : Party → IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (aeadKDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKDecExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  have hlit8 : pureCodeCapB (.bytesLit 8 (List.replicate 8 0#8)) = true := by simp [pureCodeCapB, compLitK]
  repeat' first | exact fs_exprOps_idKeyLit_cap _ | exact fs_exprOps_eqWireSignalHdr_cap _ _ trivial (fs_exprOps_lHeader_cap _ trivial) | exact hlit8 | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fs_compOps_sampleIdeal_cap {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif), Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif), CompOps fsCapPred (sampU (Γ := Γ) b)) :
    CompOps fsCapPred (sampleIdealComp ℓ Pt C encT sampU) := by
  have hSer : ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (signalEncodeSerOnlyExpr ℓ Pt C encT) := by
    dsimp only [signalEncodeSerOnlyExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
    repeat' first | exact fs_exprOps_idKeyLit_cap _ | refine ⟨?_, ?_⟩ | rfl | trivial
  dsimp only [sampleIdealComp, Computational.Proofs.ReductionDsl.FsAtomicOps.sampleU64Comp, saltOfSlotAdExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, CompOps, ExprOps]
  repeat' first | exact hU _ | exact fs_exprOps_lHeader_cap _ trivial | exact (exprOps_renameM (signalEncodeSerOnlyExpr ℓ Pt C encT) _).2 hSer | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fs_exprOps_aeadREnc_cap (idOf : Party → IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (aeadREncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadREncExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first | exact (exprOps_renameM (aeadKEncExpr ℓ Pt C encT idOf) _).2 (fs_exprOps_aeadKEnc_cap idOf) | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fs_exprOps_aeadRDec_cap (idOf : Party → IdentityKey) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (aeadRDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadRDecExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
  repeat' first | exact (exprOps_renameM (aeadKDecExpr ℓ Pt C encT idOf) _).2 (fs_exprOps_aeadKDec_cap idOf) | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fs_exprOps_hybOpMacro_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (o) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (hybOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · dsimp only [hybOpMacro, chainGenExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, ExprOps]
    exact ⟨trivial, ⟨rfl, trivial, by show pureCodeCapB (.bytesLit 1 _) = true; simp [pureCodeCapB, compLitK], trivial⟩, ⟨rfl, trivial, by show pureCodeCapB (.bytesLit 1 _) = true; simp [pureCodeCapB, compLitK], trivial⟩⟩
  · exact fs_exprOps_aeadREnc_cap idOf
  · exact fs_exprOps_aeadRDec_cap idOf
  · trivial
  · exact fs_exprOps_eqFig8PubAd_cap _ _ trivial trivial
  · exact ⟨rfl, trivial, trivial⟩
  · exact ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩
  · trivial

private theorem fs_exprOps_swOpMacro_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (o) :
    ExprOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (swOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · exact fs_exprOps_aeadKEnc_cap idOf
  · exact fs_exprOps_aeadKDec_cap idOf
  · exact trivial
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, fs_exprOps_eqFig8PubAd_cap _ _ trivial trivial⟩
  · exact ⟨rfl, trivial, trivial⟩
  · exact ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩
  · exact ⟨rfl, trivial, trivial⟩
  · exact fs_exprOps_aeadREnc_cap idOf
  · exact fs_exprOps_aeadRDec_cap idOf
  · exact trivial
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, fs_exprOps_eqFig8PubAd_cap _ _ trivial trivial⟩
  · exact ⟨rfl, trivial, trivial⟩
  · exact ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩
  · exact ⟨rfl, trivial, trivial⟩
  · exact ⟨⟨trivial, trivial⟩, ⟨by show pureCodeCapB (.bytesLit 66 (lIds idOf 1).toList) = true; simp [pureCodeCapB, compLitK, (lIds idOf 1).toList_length], trivial⟩,
      ⟨by show pureCodeCapB (.bytesLit 66 (lIds idOf 0).toList) = true; simp [pureCodeCapB, compLitK, (lIds idOf 0).toList_length], trivial⟩⟩
  · exact fs_exprOps_lHeader_cap _ trivial
  · exact fs_exprOps_eqWireSignalHdr_cap _ _ trivial trivial
  · exact ⟨rfl, trivial⟩

private theorem compOps_prgZeroSamp_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (s) :
    CompOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) := by
  rcases s with (_ | ⟨⟩) | (_ | _ | (_ | _))
  · exact nomatch ‹_›
  · dsimp only [prgZeroMacroBundle]; refine fs_compOps_sampleIdeal_cap _ ?_; intro _ _; trivial
  all_goals trivial

private theorem compOps_multiSamp_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (s) :
    CompOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) := by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · dsimp only [multiMacroBundle]; refine fs_compOps_sampleIdeal_cap _ ?_; intro _ _; trivial
  all_goals trivial

private theorem compOps_slotSwSamp_cap [DecidableEq Pt] (idOf : Party → IdentityKey) (s) :
    CompOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) := by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · dsimp only [slotSwMacroBundle]; refine fs_compOps_sampleIdeal_cap _ ?_; intro _ _; trivial
  · trivial
  · trivial
  · exact ⟨trivial, trivial, trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩
  · trivial

end CodeCapMacroOps

section Fig8CodeCapMacroOps

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

private theorem fig8_exprOps_pkLit_cap {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (Computational.Proofs.ReductionDsl.Fig8Atomic.pkLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) pk) :=
  ⟨rfl, by show pureCodeCapB (.pbytesLit 32 _) = true; simp [pureCodeCapB, compLitK, vecU8, toU8, pk.bytes.toList_length], trivial⟩

private theorem fig8_exprOps_idKeyLit_cap {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (Computational.Proofs.ReductionDsl.Fig8Atomic.idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik) :=
  ⟨rfl, by show pureCodeCapB (.pbytesLit 32 _) = true; simp [pureCodeCapB, compLitK, vecU8, toU8, ik.publicKey.bytes.toList_length], trivial⟩

private theorem fig8_exprOps_optBytesEq_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (.base (.bytes 32)))) (hx : ExprOps fig8CapPred x) (hy : ExprOps fig8CapPred y) :
    ExprOps fig8CapPred (Computational.Proofs.ReductionDsl.Fig8Atomic.optBytesEqExpr ℓ Pt C Dh encPt encT lam x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, trivial, trivial⟩⟩⟩

private theorem fig8_exprOps_chainGen_cap {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ BV256) (hck : ExprOps fig8CapPred ck) :
    ExprOps fig8CapPred (Computational.Proofs.ReductionDsl.Fig8Atomic.chainGenExpr ℓ Pt C Dh encPt encT lam ck) := by
  dsimp only [Computational.Proofs.ReductionDsl.Fig8Atomic.chainGenExpr, Computational.Proofs.ReductionDsl.Fig8Atomic.opPure,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opSym, ExprOps]
  exact ⟨hck, ⟨rfl, trivial, by show pureCodeCapB (.bytesLit 1 _) = true; simp [pureCodeCapB, compLitK], trivial⟩,
    ⟨rfl, trivial, by show pureCodeCapB (.bytesLit 1 _) = true; simp [pureCodeCapB, compLitK], trivial⟩⟩

private theorem fig8_exprOps_appAux_cap {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [a, .prod IdKey IdKey] b) (arg : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a)
    (vAux : Var Γ (.prod IdKey IdKey)) (hf : ExprOps fig8CapPred f) (harg : ExprOps fig8CapPred arg) :
    ExprOps fig8CapPred (appAux ℓ Pt C Dh encPt encT lam f arg vAux) := ⟨harg, (exprOps_renameM f _).2 hf⟩

private theorem fig8_exprOps_unitsPow_cap : ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))},
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k)
  | 0, _ => ⟨trivial, trivial⟩
  | k + 1, _ => ⟨fig8_exprOps_unitsPow_cap k, trivial, trivial⟩

private theorem fig8_exprOps_fsSend_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (fsSendExpr ℓ Pt C Dh encPt encT lam) := by
  have hEnc : ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (aeadEncExpr ℓ Pt C Dh encPt encT lam) := by
    dsimp only [aeadEncExpr, Computational.Proofs.ReductionDsl.Fig8Atomic.opPure, Computational.Proofs.ReductionDsl.Fig8Atomic.opSym,
      Computational.Proofs.ReductionDsl.Fig8Atomic.opPtEncPk, ExprOps]
    repeat' first | exact fig8_exprOps_pkLit_cap _ | refine ⟨?_, ?_⟩ | rfl | trivial
  dsimp only [fsSendExpr, ExprOps]
  repeat' first | exact fig8_exprOps_chainGen_cap _ trivial | refine fig8_exprOps_appAux_cap _ _ _ hEnc ?_ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fig8_exprOps_fsRecv_cap (B0 B : ℕ) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B) := by
  have hlit8 : pureCodeCapB (.bytesLit 8 (List.replicate 8 0#8)) = true := by simp [pureCodeCapB, compLitK]
  have hPub : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ wireSaltCtT),
      ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) e →
      ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (Computational.Proofs.ReductionDsl.Fig8Atomic.lPubOfExpr ℓ Pt C Dh encPt encT lam e) := fun _ he => by
    dsimp only [Computational.Proofs.ReductionDsl.Fig8Atomic.lPubOfExpr, Computational.Proofs.ReductionDsl.Fig8Atomic.opPure, ExprOps]
    exact ⟨he, ⟨rfl, rfl, trivial, hlit8, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  have hDec : ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (aeadDecExpr ℓ Pt C Dh encPt encT lam) := by
    dsimp only [aeadDecExpr, Computational.Proofs.ReductionDsl.Fig8Atomic.opPure, Computational.Proofs.ReductionDsl.Fig8Atomic.opSym,
      Computational.Proofs.ReductionDsl.Fig8Atomic.opPtEncPk, ExprOps]
    have h8 : fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (.inl (.inl (.bytesLit 8 (List.replicate 8 0#8)))) := hlit8
    repeat' first | exact fig8_exprOps_pkLit_cap _ | exact fig8_exprOps_optBytesEq_cap _ _ trivial trivial | exact h8 | refine ⟨?_, ?_⟩ | rfl | trivial
  dsimp only [fsRecvExpr, ExprOps]
  repeat' first | exact hPub _ trivial | exact fig8_exprOps_unitsPow_cap 15 | exact fig8_exprOps_chainGen_cap _ trivial | refine fig8_exprOps_appAux_cap _ _ _ hDec ?_ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fig8_exprOps_eqM_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (eqMExpr ℓ Pt C Dh encPt encT lam) :=
  ⟨⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, fig8_exprOps_optBytesEq_cap _ _ trivial trivial, ⟨rfl, trivial, trivial⟩⟩

private theorem exprOps_smOpMacro_cap (o : SMOp) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (smOpMacro ℓ Pt C Dh encPt encT lam o) := by
  cases o with
  | eqMsg => exact fig8_exprOps_eqM_cap
  | eqCt => exact ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, ⟨rfl, trivial, trivial⟩⟩⟩, ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩⟩
  | blank => exact ⟨trivial, rfl, trivial⟩
  | _ => trivial

private theorem exprOps_ckaOpMacro_cap (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) := by
  cases o with
  | ckaInitA => exact ⟨rfl, trivial, rfl, trivial⟩
  | ckaSend => exact ⟨trivial, ⟨trivial, ⟨rfl, trivial, rfl, trivial⟩, rfl, trivial, trivial⟩, ⟨trivial, ⟨rfl, trivial, rfl, trivial⟩, rfl, trivial⟩⟩
  | ckaReceive => exact ⟨trivial, ⟨trivial, rfl, trivial⟩, ⟨trivial, rfl, trivial, trivial⟩⟩
  | prngUp => exact ⟨rfl, rfl, trivial⟩
  | fsInitSender => exact ⟨trivial, trivial⟩
  | fsInitReceiver => exact ⟨trivial, trivial, trivial⟩
  | fsSend => exact fig8_exprOps_fsSend_cap
  | fsReceive B => exact fig8_exprOps_fsRecv_cap B0 B
  | eqT | eqI | lamI => exact ⟨rfl, trivial⟩
  | eqM => exact fig8_exprOps_eqM_cap
  | eqE => exact ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩
  | defaultE => exact ⟨trivial, ⟨⟨by show pureCodeCapB (.bytesLit 32 []) = true; simp [pureCodeCapB, compLitK], trivial⟩, ⟨rfl, trivial⟩⟩, ⟨rfl, trivial⟩⟩
  | _ => trivial

private theorem exprOps_fig8SplitIn_cap (idOf : Party → IdentityKey) :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) :=
  ⟨trivial, fig8_exprOps_idKeyLit_cap _, fig8_exprOps_idKeyLit_cap _⟩

private theorem exprOps_fig8AdaptQ_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (fig8AdaptQ ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fig8AdaptQ, ExprOps]; repeat' first | refine ⟨?_, ?_⟩ | trivial

private theorem exprOps_fig8AdaptR_cap :
    ExprOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (fig8AdaptR ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fig8AdaptR, ExprOps]; repeat' first | refine ⟨?_, ?_⟩ | trivial

section SingleAndMultiCompilers
variable [SampleableType Pt]

private theorem redOps_compileSmAtomic_cap (idOf : Party → IdentityKey) (R) :
    RedOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (compileSmAtomic ℓ Pt C Dh encPt encT idOf lam R) :=
  redOps_guardRed _ _ _ _ _ (redOps_compilePureAuxRed _ _ R exprOps_smOpMacro_cap (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial) (exprOps_fig8SplitIn_cap idOf) trivial exprOps_fig8AdaptQ_cap exprOps_fig8AdaptR_cap trivial trivial) trivial trivial trivial

private theorem redOps_compileCkaAtomic_cap (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _ (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro_cap idOf B0) (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial) (exprOps_fig8SplitIn_cap idOf) trivial exprOps_fig8AdaptQ_cap exprOps_fig8AdaptR_cap trivial trivial) trivial trivial trivial

private theorem redOps_compilePrngAtomic_cap (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _ (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro_cap idOf B0) (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial) (exprOps_fig8SplitIn_cap idOf) trivial exprOps_fig8AdaptQ_cap exprOps_fig8AdaptR_cap trivial trivial) trivial trivial trivial

private theorem redOps_compileFsAtomic_cap (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _ (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro_cap idOf B0) (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial) (exprOps_fig8SplitIn_cap idOf) trivial exprOps_fig8AdaptQ_cap exprOps_fig8AdaptR_cap trivial trivial) trivial trivial trivial

private theorem compOps_runLazyPubSess_cap {sTy : Ty (atomicSig ℓ Pt)}
    {mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy}
    {trS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [.prod ReductionDsl.fig8PubAdT PlainT, sTy] (.prod (.opt ReductionDsl.lctT) sTy)}
    {chS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [.prod ReductionDsl.fig8PubAdT (.prod PlainT PlainT), sTy] (.prod (.opt ReductionDsl.lctT) sTy)}
    {csS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [.unit, sTy] (.prod (.opt ReductionDsl.fsSendStT) sTy)}
    {crS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [.unit, sTy] (.prod (.opt (.prod ReductionDsl.fsSendStT ReductionDsl.fsRecvStT)) sTy)}
    {dlS ijS : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [.prod ReductionDsl.fig8PubAdT ReductionDsl.lctT, sTy] (.prod (.opt (ReductionDsl.fsRrT PlainT)) sTy)}
    (hInit : CompOps fig8CapPred mkInit) (htr : CompOps fig8CapPred trS) (hch : CompOps fig8CapPred chS)
    (hcs : CompOps fig8CapPred csS) (hcr : CompOps fig8CapPred crS) (hdl : CompOps fig8CapPred dlS) (hij : CompOps fig8CapPred ijS) (g : FSAEADTag) :
    CompOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g) := by
  have hens : ∀ {Δ} (ξ : ∀ ⦃u⦄, Var [.opt sTy] u → Var Δ u), CompOps fig8CapPred ((ensureSessInit ℓ Pt C Dh encPt encT lam mkInit).renameM ξ) :=
    fun ξ => (compOps_renameM _ ξ).2 ⟨trivial, (compOps_renameM mkInit _).2 hInit, trivial⟩
  have hmap : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {o : Expr _ Γ (.opt (ReductionDsl.fsRrT PlainT))} {p : Expr _ Γ lpubT},
      ExprOps fig8CapPred o → ExprOps fig8CapPred p → ExprOps fig8CapPred (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam o p) :=
    fun h1 h2 => ⟨h1, trivial, trivial, trivial, trivial, trivial, trivial, (exprOps_renameM _ _).2 ((exprOps_renameM _ _).2 ((exprOps_renameM _ _).2 h2)), trivial⟩
  cases g with
  | tr => exact ⟨trivial, hens _, ⟨⟨trivial, trivial⟩, trivial⟩, (compOps_renameM trS _).2 htr, trivial, trivial, trivial⟩
  | ch => exact ⟨trivial, hens _, ⟨⟨trivial, trivial⟩, trivial, trivial⟩, (compOps_renameM chS _).2 hch, trivial, trivial, trivial⟩
  | cs => exact ⟨trivial, hens _, (compOps_renameM csS _).2 hcs, trivial, trivial, trivial⟩
  | cr => exact ⟨trivial, hens _, (compOps_renameM crS _).2 hcr, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  | dl => exact ⟨exprOps_liftFsExpr_cap _ (fs_exprOps_lPubOf_cap _ trivial), ⟨trivial, trivial⟩, trivial, hens _, ⟨⟨trivial, trivial⟩, trivial⟩, (compOps_renameM dlS _).2 hdl, trivial, hmap trivial trivial, trivial, trivial⟩
  | ij => exact ⟨exprOps_liftFsExpr_cap _ (fs_exprOps_lPubOf_cap _ trivial), ⟨⟨trivial, trivial, trivial⟩, trivial⟩, trivial, hens _, ⟨⟨trivial, trivial⟩, trivial⟩, (compOps_renameM ijS _).2 hij, trivial, hmap trivial trivial, trivial, trivial⟩

private theorem redOps_compileFsMultiAtomic_cap (idOf : Party → IdentityKey) (stage la : Bool) (j qep qR B0 : ℕ) (R) :
    RedOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R) := by
  have hRouter : ∀ g : FSHdrTag, CompOps (fig8CapPred (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (routerQueryMacro ℓ Pt C Dh encPt encT idOf lam stage la j qR g) := fun g => by
    have hPrg : ∀ {Γ t} (c : Comp _ _ Γ t), CompOps fig8CapPred (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) c)) :=
      fun c => compOps_liftFsCoinComp_cap _ (compOps_compilePureComp _ (fs_exprOps_hybOpMacro_cap idOf) (compOps_prgZeroSamp_cap idOf) (fun g' => nomatch g') c)
    have hMulti : ∀ {Γ t} (c : Comp _ _ Γ t), CompOps (fsCapPred (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) c) :=
      fun c => compOps_compilePureComp _ (fs_exprOps_hybOpMacro_cap idOf) (compOps_multiSamp_cap idOf) (fun g' => by cases g' <;> trivial) c
    have hSlot : ∀ {qTy rTy} (qSim : ℕ) (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt))),
        CompOps fsCapPred c → CompOps fig8CapPred (liftSlotHybStep ℓ Pt C Dh encPt encT idOf lam stage qSim c) := fun qSim c hc =>
      ⟨compOps_substQueryComp (fun s _ e he => compOps_liftBaseSamp_cap s e he)
        (fun g' => by cases g' <;> exact ⟨⟨trivial, trivial⟩, (compOps_renameM _ _).2 (compOps_liftNoQuerySlotComp_cap .none .none (by trivial) (by trivial) _ (compOps_compilePureComp _ (fs_exprOps_swOpMacro_cap idOf) (compOps_slotSwSamp_cap idOf) (fun g'' => by cases g'' <;> trivial) _)), trivial, trivial, trivial, trivial⟩)
        (.snd (.var (.succ .zero))) (fun ⦃_⦄ v => by cases v with | zero => trivial | succ w => cases w with | zero => trivial | succ w' => nomatch w') (by trivial) _ (compOps_liftFsSlotComp_cap c hc), trivial, trivial, trivial⟩
    have hInitE : ExprOps fig8CapPred (initHybSessStExpr ℓ Pt C Dh encPt encT idOf lam) := exprOps_liftFsExpr_cap _ (exprOps_compilePureExpr _ (fs_exprOps_hybOpMacro_cap idOf) _)
    have hInitR : CompOps fig8CapPred (initRealSessComp ℓ Pt C Dh encPt encT idOf lam) := ⟨trivial, hInitE⟩
    have hCrR : CompOps fig8CapPred (realCrStep ℓ Pt C Dh encPt encT lam) := ⟨trivial, trivial⟩
    have hInitS : CompOps fig8CapPred (initSlotSessComp ℓ Pt C Dh encPt encT idOf lam) := ⟨trivial, hInitE, trivial, trivial⟩
    have hSlotCs : ∀ qSim, CompOps fig8CapPred (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la) := fun _ => ⟨trivial, (compOps_renameM _ _).2 (hPrg _), trivial, trivial, trivial⟩
    have hCrS : CompOps fig8CapPred (slotCrStep ℓ Pt C Dh encPt encT lam) := ⟨trivial, trivial⟩
    have hRStep : ∀ jPosR mSlotR qSim g₀, CompOps fig8CapPred (runLazyPubSess ℓ Pt C Dh encPt encT lam (initRealSessComp ℓ Pt C Dh encPt encT idOf lam) (realTrStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR) (realChStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR) (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la) (realCrStep ℓ Pt C Dh encPt encT lam) (realDlStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la) (realIjStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la) g₀) :=
      fun _ _ _ g₀ => compOps_runLazyPubSess_cap hInitR (hPrg _) (hPrg _) (hPrg _) hCrR (hPrg _) (hPrg _) g₀
    have hSStep : ∀ qSim N g₀, CompOps fig8CapPred (runLazyPubSess ℓ Pt C Dh encPt encT lam (initSlotSessComp ℓ Pt C Dh encPt encT idOf lam) (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N) (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N) (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la) (slotCrStep ℓ Pt C Dh encPt encT lam) (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la) (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la) g₀) :=
      fun qSim _ g₀ => compOps_runLazyPubSess_cap hInitS (hSlot qSim _ (hMulti _)) (hSlot qSim _ (hMulti _)) (hSlotCs qSim) hCrS (hSlot qSim _ (hMulti _)) (hSlot qSim _ (hMulti _)) g₀
    unfold routerQueryMacro
    refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, ?_, ?_⟩ <;> cases stage
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hSStep _ _ _), trivial, trivial, ⟨trivial, trivial, trivial⟩⟩
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hRStep _ _ _ _), trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hRStep _ _ _ _), trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
    · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hSStep _ _ _), trivial, trivial, ⟨trivial, trivial, trivial⟩⟩
  unfold compileFsMultiAtomic; split_ifs
  · exact redOps_substQueryRed _ _ _ _ ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ (fun _ _ _ he => he) hRouter
      (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro_cap idOf B0) (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial)
        (exprOps_fig8SplitIn_cap idOf) trivial exprOps_fig8AdaptQ_cap exprOps_fig8AdaptR_cap trivial trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

end SingleAndMultiCompilers
end Fig8CodeCapMacroOps

local macro "clamped_cap_tac " pf:term : tactic => `(tactic|
  (rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily;
   split_ifs <;> rw [v1SessionRedsHaltedRaw_eq];
   · exact $pf;
   · dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds];
     split_ifs <;> [exact $pf; exact redOps_dummyFig8SmRed _ _ _ _ _ _ _ _]))

section ConcreteCodeCapRedOps
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)

private theorem clamped_fig8_challSim_capOps : RedOps (fun o => fig8CodeCapOpB o = true) (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.challSim := by
  rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
  split_ifs <;> (rw [v1SessionRedsHaltedRaw_eq]; dsimp only [clampSessionCostedReductions, clampFig8CostedReds, fig8RedsInst]; exact redOps_compileSmAtomic_cap _ _)

private theorem clamped_fig8_privRedB_capOps (i : ℕ) : RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.privRedB i) := by
  clamped_cap_tac (redOps_compileSmAtomic_cap _ _)

private theorem clamped_fig8_redCKAAuth_capOps (tL : Option ℕ) : RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAAuth tL) := by
  clamped_cap_tac (redOps_compileCkaAtomic_cap _ _ _)

private theorem clamped_fig8_redPRNGAuth_capOps (tL : Option ℕ) (t : ℕ) : RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGAuth tL t) := by
  clamped_cap_tac (redOps_compilePrngAtomic_cap _ _ _)

private theorem clamped_fig8_redFSAuth_capOps (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) : RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth stage la j tL t) := by
  clamped_cap_tac (redOps_compileFsMultiAtomic_cap _ stage la _ _ _ _ _)

private theorem clamped_fig8_redCKAPriv_capOps (tL : Option ℕ) (i : ℕ) : RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPriv tL i) := by
  clamped_cap_tac (redOps_compileCkaAtomic_cap _ _ _)

private theorem clamped_fig8_redCKAPrivU_capOps (tL : Option ℕ) (i : ℕ) : RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPrivU tL i) := by
  clamped_cap_tac (redOps_compileCkaAtomic_cap _ _ _)

private theorem clamped_fig8_redPRNGPriv_capOps (tL : Option ℕ) (i : ℕ) : RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGPriv tL i) := by
  clamped_cap_tac (redOps_compilePrngAtomic_cap _ _ _)

private theorem clamped_fig8_redFSPriv_capOps (i : ℕ) : RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPriv i) := by
  clamped_cap_tac (redOps_compileFsAtomic_cap _ _ _)

private theorem clamped_fig8_redFSPrivCoin_capOps (i : ℕ) : RedOps (fun o => fig8CodeCapOpB o = true) ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPrivCoin i) := by
  clamped_cap_tac (redOps_compileFsAtomic_cap _ _ _)

end ConcreteCodeCapRedOps

private theorem dynFig8RedFSAuth_capOps {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true) (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  refine redOps_fig8Cap_elimDynRed_of_inst ?_
  rw [dynFig8RedFSAuthExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL t]
  exact clamped_fig8_redFSAuth_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q stage la j tL t

/-! ### §3.2 `CodecSmall` & `desLen ≤ 2200` for `dynFig8SmCodecCode`, plus `fig8QC_caps` -/

private theorem dynFig8SmCodecCode_des_cases {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    (t = .unit ∧ cc.des t = Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial ∧ cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial) ∨
    (t = .bool ∧ cc.des t = Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ∧ cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial) ∨
    (t = dynInTy .unit ∧ cc.des t = Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ ∧ cc.desLen t = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) ∨
    (cc.des t = fig8SmQDesCode (ℓ := ℓ) (Pt := Pt) w hw0 ∧ cc.desLen t = fig8SmQDesLen (ℓ := ℓ) (Pt := Pt) w hw0) := by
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

private theorem dynFig8SmCodecCode_small {ℓ w tD tS N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS) N := by
  refine ⟨fun t o ho => ?_, (fig8SmCodecCode_small (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN).2⟩
  rcases dynFig8SmCodecCode_des_cases (tD := tD) (tS := tS) hw0 t with ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨_, hd, hl⟩ | ⟨hd, hl⟩ <;> (rw [hd]; rw [hl] at ho)
  · exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
  · exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
  · exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
  · exact sp_fig8SmQDesCode hw0 hwN h512 hPtN hℓN o ho

private theorem dynFig8SmCodecCode_desLen_le {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS).desLen t ≤ 2200 := by
  rcases dynFig8SmCodecCode_des_cases (tD := tD) (tS := tS) hw0 t with ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, hl⟩
  · refine hl.le.trans ((congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .unit trivial)).le.trans (by dsimp only [sLayPtPlainLen]; omega))
  · refine hl.le.trans ((congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .bool trivial)).le.trans (by dsimp only [sLayPtPlainLen]; omega))
  · refine hl.le.trans ((congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩)).le.trans (by dsimp only [dynInTy, IdsT, IdKey, sLayPtPlainLen, aSortDesLen]; omega))
  · rw [hl]; exact fig8SmDesLen_le (ℓ := ℓ) (Pt := Pt) hw0 (.sum .unit .unit)

section QCCaps
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

include hℓ hPt in
private theorem fig8QC_caps [Inhabited Pt] {n qep q : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin) (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := qc_width_bounds hWin hℓ hPt
  have hf8Cap : fig8CapNat ≤ 2 ^ 192 := by dsimp only [fig8CapNat]; norm_num
  obtain ⟨_, _, _, hf8Ans⟩ := fig8_hWidth_consequences hWin hℓ hW
  have hEq : ∀ g,
      (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q).gQ g =
        (f8SessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) (fig8AnsCap ℓ q n) fig8CapNat).gQ g ∧
      (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q).lQ g =
        (f8SessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) (fig8AnsCap ℓ q n) fig8CapNat).lQ g ∧
      (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q).rQ g =
        (f8SessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) (fig8AnsCap ℓ q n) fig8CapNat).rQ g := by
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
    · exact nomatch hh
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · cases o <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _) <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  exact mkBaseQCCaps_of_pointwise hWin C K Dh encPt encT decT lam _
    (fun g => f8SessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) (fig8AnsCap ℓ q n) fig8CapNat)
    hEq
    (fun g => f8SessQueryCode_tight_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN (capAt_le_192 hℓ C K Dh encPt encT decT lam g) hf8Ans hf8Cap)
    (fun g => f8SessQueryCode_tight_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capPrim := _) (capTag := fig8AnsCap ℓ q n) (capNat := fig8CapNat) hw0 le_rfl)
    ⟨fun g => by
      obtain ⟨_, _, hr⟩ := hEq g
      have h := (f8SessQueryCode_tight_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capPrim := match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) (capTag := fig8AnsCap ℓ q n) (capNat := fig8CapNat) hw0 le_rfl).req_le g
      dsimp only [reSampQC] at h ⊢
      rwa [hr]⟩

end QCCaps

/-! ### §3.3 Master Generic `compileDynFig8Red_codeCaps` & All `10 / 10` Concrete Instances -/

/-- **Generic `Fig8TransducerCodeCaps` theorem for `compileDynFig8Red`** (valid for **all**
`xS : ℕ`). -/
theorem compileDynFig8Red_codeCaps {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (xS : ℕ) (hOps : RedOps (fun o => fig8CodeCapOpB o = true) R₀)
    (hSums : let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 32 * (fig8SrcNodes + 9) ∧
      compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ 12 * fig8SrcNodes) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc →
    Fig8TransducerCodeCaps (compileDynFig8Red C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n_red q qc R₀ xS) := by
  intro hQC
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hwN, hN512, hPtN, hℓN⟩ := qc_width_bounds hWin hℓ hPt
  obtain ⟨hFB, hHB, _, _⟩ := fig8_hWidth_consequences hWin hℓ hW
  obtain ⟨hR, hLen, hDesc, hqI, hqS, hqF⟩ := compileDynFig8Base_staticCaps hWin hℓ hPt
    C K Dh encPt encT decT lam I qc
    (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n_red) (fig8StepTS ℓ w n_red q))
    (dynFig8FB ℓ n_red) (dynFig8HB ℓ n_red) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF
    (dynFig8SmCodecCode_small hw0 hwN hN512 hPtN hℓN)
    (fun t => (dynFig8SmCodecCode_desLen_le hw0 t).trans (by decide))
    (fun t => fig8SmSerLen_le (ℓ := ℓ) (Pt := Pt) (w := w) t)
    hFB hHB rfl R₀ hOps hSums hQC
  have hR' : (compileDynFig8Red C K Dh encPt encT decT lam I w hw0 n_red q qc R₀ xS).r = 16 := hR
  exact
    { r_eq := hR'
      r_bounds := ⟨by rw [hR']; decide, by rw [hR']; decide⟩
      progLen_le := hLen
      descBits_le := hDesc
      querySites_lt := ⟨hqI, hqS, hqF⟩ }

section ConcreteCodeCaps
variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

include hℓ hW hPt in
/-- **`#40 challSim` `Fig8TransducerCodeCaps`** (valid for all `xS : ℕ`). -/
theorem dynFig8ChallSim_codeCaps (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Fig8TransducerCodeCaps (compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n_red q (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q) (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) xS) :=
  compileDynFig8Red_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _ xS
    (redOps_dynFig8SingleRed (clamped_fig8_challSim_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).2.1.1)
    (fig8QC_caps hWin hℓ hPt C K Dh encPt encT decT lam hW)

include hℓ hW hPt in
/-- **`#41 privRedB` `Fig8TransducerCodeCaps`** (`i < qep + 2`, valid for all `xS : ℕ`). -/
theorem dynFig8PrivRedB_codeCaps (i : ℕ) (hi : i < qep + 2) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Fig8TransducerCodeCaps (compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n_red q (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q) (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS) :=
  compileDynFig8Red_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _ xS
    (redOps_dynFig8SingleRed (clamped_fig8_privRedB_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q i))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).2.1.2.1 i hi))
    (fig8QC_caps hWin hℓ hPt C K Dh encPt encT decT lam hW)

include hℓ hW hPt in
/-- **`#42 redCKAAuth` `Fig8TransducerCodeCaps`** (valid for all `xS : ℕ`). -/
theorem dynFig8RedCKAAuth_codeCaps (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2)) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Fig8TransducerCodeCaps (compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n_red q (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0) (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL) xS) :=
  compileDynFig8Red_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _ xS
    (redOps_dynFig8SingleRed (clamped_fig8_redCKAAuth_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).2.1.2.2.1 tL htL))
    (ckaQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

include hℓ hW hPt in
/-- **`#45 redPRNGAuth` `Fig8TransducerCodeCaps`** (valid for all `xS : ℕ`). -/
theorem dynFig8RedPRNGAuth_codeCaps (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3)) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Fig8TransducerCodeCaps (compileDynFig8Red C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n_red q (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0) (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) xS) :=
  compileDynFig8Red_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _ xS
    (redOps_dynFig8SingleRed (clamped_fig8_redPRNGAuth_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL t))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).2.1.2.2.2.1 tL htL t ht))
    (prngQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

include hℓ hW hPt in
/-- **`#47 redFSAuth` `Fig8TransducerCodeCaps`** (valid for all `xS : ℕ`). -/
theorem dynFig8RedFSAuth_codeCaps (stage la : Bool) (j : ℕ) (hj : j < q + 1)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3)) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Fig8TransducerCodeCaps (compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n_red q (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q) (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) xS) := by
  have hB0 := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).2.1.2.2.2.2.1 tL htL t ht j hj stage la
  rw [← dynFig8RedFSAuthExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL t] at hB0
  exact compileDynFig8Red_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _ xS
    (dynFig8RedFSAuth_capOps ℓ C K Dh encPt encT decT lam qep q stage la j tL t)
    (elimDynRed_lifted_sums le_rfl hWin hW defaultIdKey defaultIdKey hB0)
    (fsQC_caps hWin hℓ hPt C K Dh encPt encT decT lam hW)

include hℓ hW hPt in
/-- **`#43 redCKAPriv` `Fig8TransducerCodeCaps`** (valid for all `xS : ℕ`). -/
theorem dynFig8RedCKAPriv_codeCaps (i : ℕ) (hi : i < qep + 2)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Fig8TransducerCodeCaps (compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n_red q (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0) (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS) :=
  compileDynFig8Red_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _ xS
    (redOps_dynFig8SingleRed (clamped_fig8_redCKAPriv_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL i))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).2.1.2.2.2.2.2.1 i hi tL htL))
    (ckaQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

include hℓ hW hPt in
/-- **`#44 redCKAPrivU` `Fig8TransducerCodeCaps`** (valid for all `xS : ℕ`). -/
theorem dynFig8RedCKAPrivU_codeCaps (i : ℕ) (hi : i < qep + 2)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Fig8TransducerCodeCaps (compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n_red q (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0) (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS) :=
  compileDynFig8Red_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _ xS
    (redOps_dynFig8SingleRed (clamped_fig8_redCKAPrivU_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL i))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).2.1.2.2.2.2.2.2.1 i hi tL htL))
    (ckaQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

include hℓ hW hPt in
/-- **`#46 redPRNGPriv` `Fig8TransducerCodeCaps`** (valid for all `xS : ℕ`). -/
theorem dynFig8RedPRNGPriv_codeCaps (i : ℕ) (hi : i < qep + 2)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Fig8TransducerCodeCaps (compileDynFig8Red C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n_red q (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0) (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS) :=
  compileDynFig8Red_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _ xS
    (redOps_dynFig8SingleRed (clamped_fig8_redPRNGPriv_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL i))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).2.1.2.2.2.2.2.2.2.1 i hi tL htL))
    (prngQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

include hℓ hW hPt in
/-- **`#48 redFSPriv` `Fig8TransducerCodeCaps`** (valid for all `xS : ℕ`). -/
theorem dynFig8RedFSPriv_codeCaps (i : ℕ) (hi : i < qep + 2) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Fig8TransducerCodeCaps (compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n_red q (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q) (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS) :=
  compileDynFig8Red_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _ xS
    (redOps_dynFig8SingleRed (clamped_fig8_redFSPriv_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q i))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).2.1.2.2.2.2.2.2.2.2.1 i hi))
    (fsQC_caps hWin hℓ hPt C K Dh encPt encT decT lam hW)

include hℓ hW hPt in
/-- **`#49 redFSPrivCoin` `Fig8TransducerCodeCaps`** (valid for all `xS : ℕ`). -/
theorem dynFig8RedFSPrivCoin_codeCaps (i : ℕ) (hi : i < qep + 2) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Fig8TransducerCodeCaps (compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n_red q (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q) (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS) :=
  compileDynFig8Red_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _ xS
    (redOps_dynFig8SingleRed (clamped_fig8_redFSPrivCoin_capOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q i))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).2.1.2.2.2.2.2.2.2.2.2.1 i hi))
    (fsQC_caps hWin hℓ hPt C K Dh encPt encT decT lam hW)

/-- Record packaging `Fig8TransducerCodeCaps` across all 10 fields of `D : Fig8RAMReds`. -/
structure DynFig8CodeCapsPkg (qep q : ℕ) (D : Fig8RAMReds) : Prop where
  challSim : Fig8TransducerCodeCaps D.challSim
  privRedB : ∀ i < qep + 2, Fig8TransducerCodeCaps (D.privRedB i)
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2), Fig8TransducerCodeCaps (D.redCKAAuth tL)
  redPRNGAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2), ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 3), Fig8TransducerCodeCaps (D.redPRNGAuth tL t)
  redFSAuth : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 2), ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 3), ∀ j < q + 1, ∀ stage la, Fig8TransducerCodeCaps (D.redFSAuth stage la j tL t)
  redCKAPriv : ∀ i < qep + 2, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, Fig8TransducerCodeCaps (D.redCKAPriv tL i)
  redCKAPrivU : ∀ i < qep + 2, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, Fig8TransducerCodeCaps (D.redCKAPrivU tL i)
  redPRNGPriv : ∀ i < qep + 2, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i, Fig8TransducerCodeCaps (D.redPRNGPriv tL i)
  redFSPriv : ∀ i < qep + 2, Fig8TransducerCodeCaps (D.redFSPriv i)
  redFSPrivCoin : ∀ i < qep + 2, Fig8TransducerCodeCaps (D.redFSPrivCoin i)

include hℓ hW hPt in
/-- **Complete `10 / 10` `DynFig8CodeCapsPkg` for `dynFig8CompiledReds`** (valid for **all**
`xS : ℕ`, including both `fig8XSTight ℓ n_red q` and `dynFig8XS ℓ n_red q`). -/
theorem dynFig8CompiledReds_codeCaps (xS : ℕ := dynFig8XS ℓ n_red q) :
    DynFig8CodeCapsPkg qep q (dynFig8CompiledReds ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q xS) where
  challSim := dynFig8ChallSim_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam xS
  privRedB i hi := dynFig8PrivRedB_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam i hi xS
  redCKAAuth tL htL := dynFig8RedCKAAuth_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam tL htL xS
  redPRNGAuth tL htL t ht := dynFig8RedPRNGAuth_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam tL htL t ht xS
  redFSAuth tL htL t ht j hj stage la := dynFig8RedFSAuth_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam stage la j hj tL htL t ht xS
  redCKAPriv i hi tL htL := dynFig8RedCKAPriv_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam i hi tL htL xS
  redCKAPrivU i hi tL htL := dynFig8RedCKAPrivU_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam i hi tL htL xS
  redPRNGPriv i hi tL htL := dynFig8RedPRNGPriv_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam i hi tL htL xS
  redFSPriv i hi := dynFig8RedFSPriv_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam i hi xS
  redFSPrivCoin i hi := dynFig8RedFSPrivCoin_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam i hi xS

end ConcreteCodeCaps

end Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets
