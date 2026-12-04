/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg  -- proof-setup: allow-public-import spkHop2PrgProgHaltedTier1 and spkHop2PrfProgHaltedTier1 appear in public Tier-1 SPK dynamic-lift theorems
public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg  -- proof-setup: allow-public-import spkLeakRedHaltedTier1 appears in public Tier-1 SPK dynamic-lift theorems
public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in public dynamic-lift theorems
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import canonical IdsT, dynInTy, prependIdsRed, and DynIdOp combinators appear in public definitions
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import clamped Spk/OuterCoin projections appear in public theorems
public import Computational.Proofs.WordRAM.Session.Fig8AstOps  -- proof-setup: allow-public-import fig8UnliftedOpB and clamped Fig8/DF RedOps appear in public theorems
public import Computational.Proofs.SessionCostedFig8.BundlesAdapters  -- proof-setup: allow-public-import PureAuxAdapters and Fig8 adapters appear in public Group-3 combinators
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEReds
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.OpQueryCost
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNG
import Computational.Proofs.ReductionDsl.SM.RedCKA
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.ReductionDsl.SM.RedPRNG
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.SessionCostedDF
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.LiftOpsOn

/-!
# Dynamic-Identity Lifting and Word-RAM Compilation for Session Reductions (`DynIdsCompile`)

**Not trusted.** Lifts and compiles the Session reductions of `v1SessionRedsHaltedClamped` (and the
pure Tier-1 SPK reductions of `ChainLink.v1SpkHaltedTier1`) so that they execute on runtime inputs
`((idA, idB), x) : (IdentityKey × IdentityKey) × rIn` without baking `(idA, idB)` into program
literals (leaving `v1SessionRedsHaltedClamped` itself completely unchanged):

1. **Dynamic input layout lemmas & `init`-only dynamic lifting (`mkInitOnlyDynRed`,
   `elimDynInitOnlyRed`, `dynPatchInitOnlyRed`) (§1)**:
   deduplicates `defaultIdKey`, `defaultIdOf`, `IdsT`, `dynInTy`, and `prependIdsRed` from
   `DynIdBase`, and provides `mkInitOnlyDynRed` + `elimDynInitOnlyRed` + `patchIdsInComp` with
   exact `OracleComp` `.eval` agreement, `totalCost` bounds (`+ 9`), exact `liftRed`
   `totalQueries` preservation, `RedOps`, `RedQueriesIn`, and `ValFitsW` / `adm` / `tyFlat`
   layout properties.
2. **Group 1 (`(idA, idB)`-free reductions: `spkLeakRedU`, `fs.pubRed`) (§2)**:
   lifts `spkLeakRedU` and `fs.pubRed` via `prependIdsRed` with exact `.eval` agreement against
   `v1SessionRedsHaltedClamped`, `totalCost = static + 4`, exact `liftRed` `totalQueries` equality,
   `RedOps`, and `RedQueriesIn`.
3. **Group 2 (`Spk` & `OuterCoin` `init`-only reductions: 4 clamped + `spkLeakRedExplicit` + 3
   pure Tier-1 SPK) (§3)**:
   lifts `spk.hop2PrgRedK`, `spk.hop2PrfRedK`, `epoch0Red`, and `uniformStartRed` on
   `v1SessionRedsHaltedClamped`, `spkLeakRedExplicit`, AND pure Tier-1 `spkLeakRedHaltedTier1`,
   `spkHop2PrgProgHaltedTier1`, `spkHop2PrfProgHaltedTier1` (for `ChainLink.v1SpkHaltedTier1`,
   bridged to `v1SessionRedsHaltedClamped` via `ChainLink.spkDslMaps_v1SpkHaltedTier1_eq_clamped`
   with zero `hTier1`) via `dynPatchInitOnlyRed`, proving unconditional `.eval` agreement for all
   `(idA, idB)`, `ℓ`, `qep`, `q`, `k` (`20/21` clamped + `3/3` `v1SpkHaltedTier1` unconditional),
   plus `totalCost ≤ static + 9`, exact `liftRed` `totalQueries` equality on `sessTbl`, `RedOps`,
   and `RedQueriesIn`.
4. **Group 3 (`compilePureAuxRed` single-session `Fig8` & `DeliverForge` reductions: 14
   reductions) (§4–§5)**:
   provides `dynPureAuxRed`, `dynFig8SingleRed`, and `EngineCast` (`CastRedEq`), lifting all 9
   single-session `Fig8` reductions (`challSim`, `privRedB`, `redCKAAuth`, `redPRNGAuth`,
   `redCKAPriv`, `redCKAPrivU`, `redPRNGPriv`, `redFSPriv`, `redFSPrivCoin`) and all 5
   single-session `DeliverForge` reductions (`challSimDF`, `B_cka`, `B_prng`, `B_cka_u`,
   `B_prng_u`) with unconditional `.eval` agreement, `totalCost ≤ static + 12`, exact `liftRed`
   `totalQueries` equality on `fig8Tbl`, `RedOps`, and `RedQueriesIn`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp DHFun ckaHdrCtTy ckaIface ckaOps ckaSig)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey maxForwardJumps)
open CryptoGames.MACScheme (prfSpec)
open CryptoGames.PRFPRNG (fsaeadHeaderAdIface prngIface)
open CryptoGames.SM.Construction (Header Mode bucketAuthCfgEC bucketParPaperAuthCfgEC ckaRevealC
  fsEsTy hooksCKABucketC hooksCKABucketParPaperC hooksCKAC hooksCKAShiftedC hooksCKAUC hooksFSC
  hooksPRNGBucketSplitPaperC hooksPRNGC implUniEC initPRNGBucketHybridEStateC isHonestHdrPRNGBucketE
  privValidUniE prngBucketHsLc prngBucketRevealSplitC prngBucketStartRecvSplitC
  prngBucketStartSendC redCKAAuthBucketProg redCKAAuthDFPaperBucketProgGen redCKAAuthDFPaperProg
  redCKAAuthDFShiftedPaperGenProg redCKAPrivProg redCKAPrivUProg redFSPrivUniCoinProg
  redFSPrivUniProg redPRNGAuthDFPaperBucketSplitProgGen redPRNGAuthDFPaperProg
  redPRNGAuthDFShiftedPaperGenProg redPRNGPrivProg)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy authOutE cAcceptE cAfterCorrE cAfterCorrShiftedE
  cAuthOKE cChallContainsE cCompContainsE cCorrAllowedE cCorrAllowedPaperE cEpMgmtE cGsB cGsEpoch
  cGsIdx cGsSetStP cGsSetWin cGsSt cGsTy cGsWin cInTransitE cMustBeCorrectE cRecMsg cRecPos cRecTy
  cRecordE cSafeChE cSafeInjE cTrivialB1E cTrivialE challEC commitEC corrDoomE corrEC corrECPaper
  corrECShiftedPaper deliverEC deliverForgeEC deliverForgeECB1 deliverForgeECGen esAbort esG esH
  esMk esSetAbort esSetG esSetH esTy hdrEqE implEC implECDFPaper implECDFShiftedPaperGen implECPaper
  implECShiftedPaperGen injectEC injectECB1 injectECGen leakDoomE modeCfgEC optNatLit privOutC
  privValidE transmitEC vRecvC vRecvStep1C vSendC vSendStep1C vpId vpMk vpRoot vpSetVR vpSetVS
  vpTcur vpTcurNat vpTy vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes idsOf spkSwapHybridCount spkTier1Budget
  spkTier2Budget v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedClamped_fs v1SessionRedsHaltedRaw_eq v1SessionRedsPaper)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp AtomicSort BV256 Comp CostedReduction Env Expr GameCodec IdKey
  Iface Ops Sig Ty Var atomicFig8Ops atomicFsOps atomicSessionOps atomicSig coinOnlyIface
  e2eSessionCodec extractPtPrfBaseIface extractPtPrfIface fsaeadPubCodec fsaeadPubTargetIface
  liftRen)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eLet)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE initFixedSpkGsE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 liftCompCoins
  liftCtx liftExpr liftTy renExpr wk1Comp wk1Expr)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog (epoch0DistinguisherProgHalted
  epoch0DistinguisherProgHaltedReal initEpoch0GsTrackC initEpoch0GsWithPqrE2EC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (hop2GameTrackRed
  spkHop2PrfProgHalted spkHop2PrfProgHaltedReal spkHop2PrfProgHaltedTier1
  spkHop2PrgProgHalted spkHop2PrgProgHaltedReal spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (hop2InitBodyTrackC
  hop2InitPrfTrackC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier2Step (hop2GameTier2TrackRed
  hop2InitBodyTier2TrackC hop2InitPrfTier2TrackC spkHop2PrfProgHaltedTier2
  spkHop2PrfProgHaltedTier2Real spkHop2PrgProgHaltedTier2 spkHop2PrgProgHaltedTier2Real)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHalted spkLeakRedRInProgHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (spkInitHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakTier2Defs (spkFinishTier2C
  spkHaltedTier2StTy spkInitHaltedTier2C spkStepHaltedTier2C)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog (uniformStartRedHalted
  uniformStartRedHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (dummyBoolSessionRed
  idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (compCoinToPrf hop2ChallTy
  hop2InitAliceE2EE hop2InitGsE2EE)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2Tier2Prog (stMkTier2)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (spkInitAliceE2EE
  spkInitGsE2EE)
open Computational.Proofs.ReductionDsl.Fig8Atomic (fsAtomicB idKeyLitExpr opPure)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsPubRedAtomic)
open Computational.Proofs.ReductionDsl.MacroLift (dummyRed guardRed mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE liftRed
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (fig8Tbl sessTbl)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle
  compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaPureAuxBundle
  ckaToFig8Adapters compileCkaAtomic compileCkaDFAtomic compileFsAtomic compileFsDFAtomic
  compilePrngAtomic compilePrngDFAtomic compileSmAtomic compileSmDFAtomic fig8CkaOpsShallow
  fig8RedsInst fig8SplitIn fig8SplitIn_eval fsPureAuxBundle prngPureAuxBundle smDFPureAuxBundle
  smDFToFig8Adapters smPureAuxBundle smToFig8Adapters)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg
  redCKAAuthDFCasePaperAtomicProg redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyPrngDFShallowProg
  dummyPrngStage2AtomicProg redCKAAuthDFPaperBucketAtomicProg
  redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampDFRed clampFig8CostedReds
  clampSessionCostedReductionFamily clampSessionCostedReductionFamily_of_gt
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductions dummyFig8CostedReds
  dummyFig8SmDFRed dummyFig8SmRed mkSpkCostedRedsHalted qepClamp)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (encode_idKey_length)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM exprOps_renameM
  queriesIn_renameM)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessQuerySer (tyFlat)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift compOps_elimDynComp
  defaultIdKey defaultIdOf dynExtOps dynIdKeyE dynInTy elimDynComp
  elimDynComp_cost_le_of_noLIds elimDynComp_eval instDynComp
  instDynComp_cost instDynComp_liftStaticC instDynExpr instDynExpr_liftStaticE
  liftC_elimDynComp_queries_eq liftRed_prependIdsRed_totalQueries liftStaticC liftStaticE noLIdsC
  noLIdsE prependIdsRed prependIdsRed_eval prependIdsRed_totalCost pureOpLiftSession
  queriesIn_elimDynComp redOps_prependIdsRed redQueriesIn_prependIdsRed ren2)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (clamped_B_cka_redOps
  clamped_B_cka_u_redOps clamped_B_prng_redOps clamped_B_prng_u_redOps clamped_challSimDF_redOps
  clamped_fig8_challSim_redOps clamped_fig8_privRedB_redOps clamped_fig8_redCKAAuth_redOps
  clamped_fig8_redCKAPrivU_redOps clamped_fig8_redCKAPriv_redOps clamped_fig8_redFSPrivCoin_redOps
  clamped_fig8_redFSPriv_redOps clamped_fig8_redPRNGAuth_redOps clamped_fig8_redPRNGPriv_redOps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB)
open Computational.Proofs.WordRAM.Session.SpkExtCode (v1SessionRedsHaltedClamped_epoch0Red
  v1SessionRedsHaltedClamped_spkLeakRed v1SessionRedsHaltedClamped_spkLeakRedU
  v1SessionRedsHaltedClamped_uniformStartRed)

namespace Computational.Proofs.WordRAM.Session.DynIdsCompile

/-! ## 1. Dynamic input layout lemmas, `mkInitOnlyDynRed`, and `elimDynInitOnlyRed` -/


theorem adm_dynInTy {ℓ : ℕ} {Pt : Type} {rIn : Ty (atomicSig ℓ Pt)}
    (h : adm ℓ Pt rIn = true) : adm ℓ Pt (dynInTy rIn) = true := by
  simp only [adm, Bool.and_eq_true]
  exact ⟨⟨rfl, rfl⟩, h⟩


theorem valFitsW_idKey {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ} (hw : 9 ≤ w)
    (ik : IdentityKey) :
    ValFitsW w (aEnc ℓ Pt) (IdKey (ℓ := ℓ) (Pt := Pt)) ik := by
  change Fits w (BitCodec.encode ik).length
  rw [encode_idKey_length ik]
  unfold Fits
  exact lt_of_lt_of_le (by decide : 256 < 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

theorem valFitsW_idsT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ} (hw : 9 ≤ w)
    (idA idB : IdentityKey) :
    ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) :=
  ⟨valFitsW_idKey hw idA, valFitsW_idKey hw idB⟩

section RenameQueries

private theorem qFree_renameM_eq {S : Sig} {O' : Ops S} {ι : Type} {T : OracleSpec ι}
    (tbl : OpQTbl O' T) {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (e : Expr O' Γ t) :
    qFree tbl (e.renameM ξ) = qFree tbl e := by
  induction e generalizing Δ <;> simp only [Expr.renameM, qFree, *]

private theorem guardQ_queries_congr {S : Sig} {O' : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I' : Iface S T'} (tbl : OpQTbl O' T)
    (w : I'.Tag → ℕ) (ws : I'.smp.Samp → ℕ)
    {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (e₁ : Expr O' Γ₁ t) (e₂ : Expr O' Γ₂ t)
    (c₁ : Comp O' I' Γ₁ t) (c₂ : Comp O' I' Γ₂ t)
    (hq : qFree tbl e₁ = qFree tbl e₂)
    (hc : c₁.queries w ws = c₂.queries w ws) :
    (guardQ tbl e₁ c₁).queries w ws = (guardQ tbl e₂ c₂).queries w ws := by
  unfold guardQ
  rw [hq]
  cases qFree tbl e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries, hc]

private theorem liftE_qFree_queries_zero {S : Sig} {O' : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O' T') (stbl : SampQTbl I T')
    (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O' Γ t) (hq : qFree tbl e = true) :
    (liftE I Emb tbl stbl e).queries w ws = 0 := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a =>
    have ho : (tbl o).isSome = false := by
      simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1
    simp only [liftE, ho, Bool.false_eq_true, ↓reduceDIte, guardQ, hq, ↓reduceIte, Comp.queries]
  | _ => simp only [liftE, guardQ, hq, ↓reduceIte, Comp.queries]

private theorem liftE_renameM_queries_eq {S : Sig} {O' : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O' T') (stbl : SampQTbl I T')
    (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O' Γ t) :
    (liftE I Emb tbl stbl (e.renameM ξ)).queries w ws =
      (liftE I Emb tbl stbl e).queries w ws := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih | inr a ih
  | some a ih | len a ih | tconst a ih =>
    simp only [Expr.renameM, liftE]
    refine guardQ_queries_congr tbl w ws _ _ _ _ (by simp only [qFree, qFree_renameM_eq]) ?_
    simp only [Comp.queries, ih]
  | letE a b iha ihb =>
    simp only [Expr.renameM, liftE]
    refine guardQ_queries_congr tbl w ws _ _ _ _ (by simp only [qFree, qFree_renameM_eq]) ?_
    simp only [Comp.queries, iha, ihb]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    simp only [Expr.renameM, liftE]
    refine guardQ_queries_congr tbl w ws _ _ _ _ (by simp only [qFree, qFree_renameM_eq]) ?_
    simp only [Comp.queries, Comp.wk1, Comp.renameM_queries, iha, ihb]
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb =>
    simp only [Expr.renameM, liftE]
    refine guardQ_queries_congr tbl w ws _ _ _ _ (by simp only [qFree, qFree_renameM_eq]) ?_
    simp only [Comp.queries, Comp.wk1, Comp.renameM_queries, ihc, iha, ihb]
  | caseSum c a b ihc iha ihb =>
    simp only [Expr.renameM, liftE]
    refine guardQ_queries_congr tbl w ws _ _ _ _ (by simp only [qFree, qFree_renameM_eq]) ?_
    simp only [Comp.queries, Comp.renameM_queries, ihc, iha, ihb]
  | foldrB _ c a b ihc iha ihb =>
    simp only [Expr.renameM, liftE]
    refine guardQ_queries_congr tbl w ws _ _ _ _ (by simp only [qFree, qFree_renameM_eq]) ?_
    simp only [Comp.queries, Comp.wk2, Comp.renameM_queries, ihc, iha, ihb]
  | tset c a b ihc iha ihb =>
    simp only [Expr.renameM, liftE]
    refine guardQ_queries_congr tbl w ws _ _ _ _ (by simp only [qFree, qFree_renameM_eq]) ?_
    simp only [Comp.queries, Comp.wk1, Comp.wk2, Comp.renameM_queries, ihc, iha, ihb]
  | findB _ l p ihl ihp | anyB _ l p ihl ihp | mapB _ l p ihl ihp =>
    simp only [Expr.renameM, liftE]
    refine guardQ_queries_congr tbl w ws _ _ _ _ (by simp only [qFree, qFree_renameM_eq]) ?_
    simp only [Comp.queries, Comp.renameM_queries, ihl, ihp]
  | op o a ih =>
    cases h : (tbl o).isSome
    · simp only [Expr.renameM, liftE, h, Bool.false_eq_true, ↓reduceDIte]
      refine guardQ_queries_congr tbl w ws _ _ _ _ (by simp only [qFree, h, qFree_renameM_eq]) ?_
      simp only [Comp.queries, ih]
    · simp only [Expr.renameM, liftE, h, ↓reduceDIte, Comp.queries, ih]

private theorem liftC_renameM_queries_eq {S : Sig} {O' : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O' T') (stbl : SampQTbl I T')
    (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O' I Γ t) :
    (liftC I Emb tbl stbl (c.renameM ξ)).queries w ws =
      (liftC I Emb tbl stbl c).queries w ws := by
  induction c generalizing Δ with
  | ret e =>
    exact liftE_renameM_queries_eq I Emb tbl stbl w ws ξ e
  | bind c k ihc ihk =>
    simp only [Comp.renameM, liftC, Comp.queries, ihc, ihk]
  | ite b c d ihc ihd | caseOpt b c d ihc ihd =>
    simp only [Comp.renameM, liftC, qFree_renameM_eq]
    cases qFree tbl b <;> simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.wk1,
      Comp.renameM_queries, liftE_renameM_queries_eq, ihc, ihd]
  | caseSum b c d ihc ihd =>
    simp only [Comp.renameM, liftC, qFree_renameM_eq]
    cases qFree tbl b <;> simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries,
      Comp.renameM_queries, liftE_renameM_queries_eq, ihc, ihd]
  | sample s e =>
    simp only [Comp.renameM, liftC, qFree_renameM_eq]
    by_cases h : (stbl s).isSome
    · simp only [h, ↓reduceDIte]
      cases qFree tbl e
      · simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries, liftE_renameM_queries_eq]
      · simp only [↓reduceIte, Comp.queries]
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ↓reduceDIte]
      cases qFree tbl e
      · simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries, liftE_renameM_queries_eq]
      · simp only [↓reduceIte, Comp.queries]
  | query g e =>
    simp only [Comp.renameM, liftC, qFree_renameM_eq]
    cases qFree tbl e
    · simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries, liftE_renameM_queries_eq]
    · simp only [↓reduceIte, Comp.queries]
  | iter _ e body ih | findM _ e body ih | anyM _ e body ih | mapM _ e body ih =>
    simp only [Comp.renameM, liftC, qFree_renameM_eq]
    cases qFree tbl e <;> simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries,
      Comp.renameM_queries, liftE_renameM_queries_eq, ih]
  | consumeFirstM _ l p mk ih =>
    simp only [Comp.renameM, liftC, qFree_renameM_eq]
    cases qFree tbl l && qFree tbl mk <;> simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries,
      Comp.renameM_queries, liftE_renameM_queries_eq, ih]
  | foldM _ l z f ih =>
    simp only [Comp.renameM, liftC, qFree_renameM_eq]
    cases qFree tbl l && qFree tbl z <;> simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries,
      Comp.wk1, Comp.renameM_queries, liftE_renameM_queries_eq, ih]

end RenameQueries

section InitOnlyCombinators

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}

/-- Build a dynamic-input `CostedReduction` sharing `R₀.σ`, `R₀.handle`, and `R₀.finish` verbatim
while replacing only `init` with `initDyn`. Covers all 21 reductions in Groups 1–3. -/
@[expose, reducible] def mkInitOnlyDynRed {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (initDyn : Comp O I [dynInTy rIn] (.prod aIn R₀.σ)) :
    CostedReduction O I G Cd (dynInTy rIn) aIn aOut out where
  σ := R₀.σ
  init := initDyn
  handle := R₀.handle
  finish := R₀.finish

theorem mkInitOnlyDynRed_eval {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (initDyn : Comp O I [dynInTy rIn] (.prod aIn R₀.σ))
    (R_id : CostedReduction O I G Cd rIn aIn aOut out)
    (hσ : R_id.σ = R₀.σ)
    (idA idB : IdentityKey) (x : rIn.denote)
    (hInit : initDyn.eval (.cons ((idA, idB), x) .nil) =
      (hσ ▸ R_id.init : Comp O I [rIn] (.prod aIn R₀.σ)).eval (.cons x .nil))
    (hHdl : (hσ ▸ R_id.handle : Comp O I [R₀.σ, Cd.Q] (.prod Cd.R R₀.σ)) = R₀.handle)
    (hFin : (hσ ▸ R_id.finish : Comp O I [R₀.σ, aOut] out) = R₀.finish)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) :
    (mkInitOnlyDynRed R₀ initDyn).eval A ((idA, idB), x) = R_id.eval A x := by
  rcases R₀ with ⟨σ₀, init₀, hdl₀, fin₀⟩
  rcases R_id with ⟨σ₁, init₁, hdl₁, fin₁⟩
  dsimp only at hσ
  subst hσ
  dsimp only at hInit hHdl hFin
  subst hHdl
  subst hFin
  simp only [CostedReduction.eval, CostedReduction.impl, mkInitOnlyDynRed, hInit]

/-- Eliminate `DynIdOp` solely in `init` (keeping `R₀.σ`, `R₀.handle`, and `R₀.finish` verbatim). -/
@[expose, reducible] def elimDynInitOnlyRed (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (initExt : Comp (dynExtOps O) I [rIn] (.prod aIn R₀.σ)) :
    CostedReduction O I G Cd (dynInTy rIn) aIn aOut out :=
  mkInitOnlyDynRed R₀
    (.bind (.ret (.fst .v0))
      (.bind (.ret (.snd .v1))
        ((elimDynComp L initExt).renameM ren2)))

theorem elimDynInitOnlyRed_eval (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ R_id : CostedReduction O I G Cd rIn aIn aOut out)
    (initExt : Comp (dynExtOps O) I [rIn] (.prod aIn R₀.σ))
    (hσ : R_id.σ = R₀.σ)
    (idA idB : IdentityKey) (x : rIn.denote)
    (hInst : instDynComp L idA idB initExt = (hσ ▸ R_id.init))
    (hHdl : (hσ ▸ R_id.handle : Comp O I [R₀.σ, Cd.Q] (.prod Cd.R R₀.σ)) = R₀.handle)
    (hFin : (hσ ▸ R_id.finish : Comp O I [R₀.σ, aOut] out) = R₀.finish)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) :
    (elimDynInitOnlyRed L R₀ initExt).eval A ((idA, idB), x) = R_id.eval A x := by
  refine mkInitOnlyDynRed_eval R₀ _ R_id hσ idA idB x ?_ hHdl hFin A
  simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v1, Env.get, pure_bind]
  rw [Comp.renameM_eval (elimDynComp L initExt)
    (ρ₁ := .cons x (.cons (idA, idB) .nil))
    (fun ⦃_⦄ v => by
      cases v with
      | zero => rfl
      | succ v => cases v with | zero => rfl | succ w => nomatch w)]
  rw [← hInst]
  exact elimDynComp_eval L idA idB initExt (.cons x .nil)

theorem elimDynInitOnlyRed_totalCost_le (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (initExt : Comp (dynExtOps O) I [rIn] (.prod aIn R₀.σ))
    (hNoLIds : noLIdsC initExt = true)
    (idA idB : IdentityKey)
    (hInst0 : instDynComp L idA idB initExt = R₀.init) (q : ℕ) :
    (elimDynInitOnlyRed L R₀ initExt).totalCost q ≤ R₀.totalCost q + 9 := by
  have h1 : (elimDynComp L initExt).cost ≤ initExt.cost :=
    elimDynComp_cost_le_of_noLIds L initExt hNoLIds
  have h2 : initExt.cost = R₀.init.cost := by
    rw [← instDynComp_cost L idA idB initExt, hInst0]
  have hInitLe : (elimDynInitOnlyRed L R₀ initExt).init.cost ≤ R₀.init.cost + 9 := by
    simp only [elimDynInitOnlyRed, mkInitOnlyDynRed, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
      Comp.renameM_cost]
    omega
  let cStep := q * max I.uCost (R₀.handle.cost + Cd.codecCost)
  let cFin := R₀.finish.cost
  change (elimDynInitOnlyRed L R₀ initExt).init.cost + cStep + cFin ≤
    (R₀.init.cost + cStep + cFin) + 9
  omega

theorem liftRed_elimDynInitOnlyRed_totalQueries_eq (L : PureOpLift ℓ Pt O)
    {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hPure : ∀ (p : AtomicPureOp), qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (initExt : Comp (dynExtOps O) I [rIn] (.prod aIn R₀.σ))
    (idA idB : IdentityKey)
    (hInst0 : instDynComp L idA idB initExt = R₀.init) (q : ℕ) :
    (liftRed I Emb tbl stbl (elimDynInitOnlyRed L R₀ initExt)).totalQueries w ws q =
      (liftRed I Emb tbl stbl R₀).totalQueries w ws q := by
  have hq1 : (liftE I Emb tbl stbl (Expr.fst (.v0 : Expr O [dynInTy rIn] (dynInTy rIn)))).queries
      w ws = 0 :=
    liftE_qFree_queries_zero I Emb tbl stbl w ws _ rfl
  have hq2 : (liftE I Emb tbl stbl
      (Expr.snd (.v1 : Expr O [IdsT ℓ Pt, dynInTy rIn] (dynInTy rIn)))).queries w ws = 0 :=
    liftE_qFree_queries_zero I Emb tbl stbl w ws _ rfl
  have hInitQ :
      (liftC I Emb tbl stbl (elimDynInitOnlyRed L R₀ initExt).init).queries w ws =
        (liftC I Emb tbl stbl R₀.init).queries w ws := by
    simp only [elimDynInitOnlyRed, mkInitOnlyDynRed, liftC, Comp.queries, hq1, hq2,
      liftC_renameM_queries_eq, Nat.zero_add]
    rw [liftC_elimDynComp_queries_eq L I Emb tbl stbl hPure idA idB w ws initExt, hInst0]
  simp only [CostedReduction.totalQueries, liftRed, elimDynInitOnlyRed, mkInitOnlyDynRed, hInitQ]

theorem redOps_elimDynInitOnlyRed (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} {P : O.Op → Prop}
    (hPure : ∀ (p : AtomicPureOp), (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps P (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)))
    {R₀ : CostedReduction O I G Cd rIn aIn aOut out}
    {initExt : Comp (dynExtOps O) I [rIn] (.prod aIn R₀.σ)}
    (hInit : CompOps (Sum.elim P (fun _ => True)) initExt)
    (hR₀ : RedOps P R₀) :
    RedOps P (elimDynInitOnlyRed L R₀ initExt) :=
  ⟨⟨trivial, trivial,
    (compOps_renameM (elimDynComp L initExt) ren2).2 (compOps_elimDynComp L hPure hInit)⟩,
    hR₀.2.1, hR₀.2.2⟩


end InitOnlyCombinators

/-! ## 2. Group 1 (`(idA, idB)`-free reductions: `spkLeakRedU` and `fs.pubRed`) -/

section Group1

/-- Dynamic-input `spkLeakRedU` (`dynInTy .unit → PtPrfG`). -/
@[expose] def dynSpkLeakRedU {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (ℓ : ℕ) :=
  prependIdsRed (spkLeakRedUAtomicProg (Pt := Pt) ℓ)

/-- Dynamic-input `fs.pubRed` (`dynInTy .unit → FsPubG`), matching `fsCostedRedsInst.pubRed` at
every `ℓ`. -/
@[expose] def dynFsPubRed {Pt : Type} (ℓ : ℕ) (C : Crypto) (encT : Pt → PublicKey) :
    CostedReduction (atomicFsOps ℓ Pt C encT) (fsaeadPubTargetIface ℓ Pt)
      _ (fsaeadPubCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
  prependIdsRed
    (if ℓ < 10 ^ 6 then fsPubRedAtomic (Pt := Pt) C ℓ encT
     else ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩)

theorem dynFsPubRed_redOps {Pt : Type} (ℓ : ℕ) (C : Crypto) (encT : Pt → PublicKey)
    {P : (atomicFsOps ℓ Pt C encT).Op → Prop}
    (hR : RedOps P
      (if ℓ < 10 ^ 6 then fsPubRedAtomic (Pt := Pt) C ℓ encT
       else ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit),
         .ret (.bool false)⟩)) :
    RedOps P (dynFsPubRed (Pt := Pt) ℓ C encT) :=
  redOps_prependIdsRed hR

end Group1

/-! ## 3. Group 2 (`Spk` & `OuterCoin` `init`-only reductions: 5 reductions) -/

section Group2

section PatchIds

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}

/-- If `v₁ = IdKey` and `v₂ = IdKey`, build `some ((dynIdKeyE false, dynIdKeyE true), restE')`. -/
@[expose] def patchIdPairBound :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {v₁ v₂ r : Ty (atomicSig ℓ Pt)} →
    Expr O Γ v₁ → Expr O Γ v₂ → Expr O Γ r →
    Option (Expr (dynExtOps O) Γ (.prod (.prod v₁ v₂) r))
  | _, .base AtomicSort.idKey, .base AtomicSort.idKey, _, _, _, restE =>
      some (.pair (.pair (dynIdKeyE false) (dynIdKeyE true)) (liftStaticE restE))
  | _, _, _, _, _, _, _ => none

/-- Match `.pair k₁ k₂` on the left component of a candidate identity-pair binding. -/
@[expose] def patchIdPairFst :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {p r : Ty (atomicSig ℓ Pt)} →
    Expr O Γ p → Expr O Γ r → Option (Expr (dynExtOps O) Γ (.prod p r))
  | _, _, _, .pair k₁ k₂, restE => patchIdPairBound k₁ k₂ restE
  | _, _, _, _, _ => none

/-- Match `.pair (.pair k₁ k₂) restE` at sort `(IdKey × IdKey) × _` via single-constructor steps. -/
@[expose] def patchIdPairExpr :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {u : Ty (atomicSig ℓ Pt)} →
    Expr O Γ u → Option (Expr (dynExtOps O) Γ u)
  | _, _, .pair p restE => patchIdPairFst p restE
  | _, _, _ => none

/-- Replace top-level `.letE (.pair (idKeyLit, idKeyLit) restE) body` bindings along `.pair` /
`.fst` / `.letE` spines with `(.pair (dynIdKeyE false) (dynIdKeyE true))`. -/
@[expose] def patchIdsInExpr :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Expr O Γ t → Expr (dynExtOps O) Γ t
  | _, _, .pair a b => .pair (patchIdsInExpr a) (patchIdsInExpr b)
  | _, _, .fst a => .fst (patchIdsInExpr a)
  | _, _, .letE a b =>
      match patchIdPairExpr a with
      | some a' => .letE a' (liftStaticE b)
      | none => .letE (patchIdsInExpr a) (patchIdsInExpr b)
  | _, _, e => liftStaticE e

/-- Lift `patchIdsInExpr` across `.bind` / `.ret` initializer spines. -/
@[expose] def patchIdsInComp {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp O I Γ t → Comp (dynExtOps O) I Γ t
  | _, _, .ret e => .ret (patchIdsInExpr e)
  | _, _, .bind c k => .bind (patchIdsInComp c) (patchIdsInComp k)
  | _, _, c => liftStaticC c

/-- Boolean check that `e` contains no `.letE` matching `patchIdPairExpr`. -/
@[expose] def hasNoIdPairLet :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Expr O Γ t → Bool
  | _, _, .pair a b => hasNoIdPairLet a && hasNoIdPairLet b
  | _, _, .fst a => hasNoIdPairLet a
  | _, _, .letE a b => (patchIdPairExpr a).isNone && hasNoIdPairLet a && hasNoIdPairLet b
  | _, _, _ => true

theorem instDynExpr_patchIdsInExpr_of_noIdPairLet (L : PureOpLift ℓ Pt O)
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr O Γ t) (h : hasNoIdPairLet e = true) :
    instDynExpr L idA idB (patchIdsInExpr e) = e := by
  induction e with
  | pair a b iha ihb =>
    simp only [hasNoIdPairLet, Bool.and_eq_true] at h
    simp only [patchIdsInExpr, instDynExpr, iha h.1, ihb h.2]
  | fst a iha =>
    simp only [hasNoIdPairLet] at h
    simp only [patchIdsInExpr, instDynExpr, iha h]
  | letE a b iha ihb =>
    simp only [hasNoIdPairLet, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    simp only [patchIdsInExpr, h.1.1, instDynExpr, iha h.1.2, ihb h.2]
  | _ => exact instDynExpr_liftStaticE L idA idB _

private theorem noLIdsE_liftStaticE {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr O Γ t) : noLIdsE (liftStaticE e) = true := by
  induction e <;> simp only [liftStaticE, noLIdsE, Bool.and_self, *]

private theorem noLIdsC_liftStaticC {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O I Γ t) : noLIdsC (liftStaticC c) = true := by
  induction c <;> simp only [liftStaticC, noLIdsC, noLIdsE_liftStaticE, Bool.and_self, *]

private theorem exprOps_liftStaticE_of {P : O.Op → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr O Γ t} (he : ExprOps P e) :
    ExprOps (Sum.elim P (fun _ => True)) (liftStaticE e) := by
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

private theorem compOps_liftStaticC_of {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {P : O.Op → Prop} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp O I Γ t} (hc : CompOps P c) :
    CompOps (Sum.elim P (fun _ => True)) (liftStaticC c) := by
  induction c with
  | ret _ | sample _ _ | query _ _ => exact exprOps_liftStaticE_of hc
  | bind _ _ ih1 ih2 => exact ⟨ih1 hc.1, ih2 hc.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨exprOps_liftStaticE_of hc.1, ih1 hc.2.1, ih2 hc.2.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    exact ⟨exprOps_liftStaticE_of hc.1, ih hc.2⟩
  | consumeFirstM _ _ _ _ ih =>
    exact ⟨exprOps_liftStaticE_of hc.1, ih hc.2.1, exprOps_liftStaticE_of hc.2.2⟩
  | foldM _ _ _ _ ih =>
    exact ⟨exprOps_liftStaticE_of hc.1, exprOps_liftStaticE_of hc.2.1, ih hc.2.2⟩


private theorem noLIdsE_patchIdPairExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    {u : Ty (atomicSig ℓ Pt)} (a : Expr O Γ u) :
    ∀ a', patchIdPairExpr a = some a' → noLIdsE a' = true := by
  cases a with
  | pair p restE =>
    cases p with
    | pair k₁ k₂ =>
      dsimp only [patchIdPairExpr, patchIdPairFst]
      unfold patchIdPairBound
      split
      · intro a' ha'
        cases ha'
        simp only [noLIdsE, dynIdKeyE, noLIdsE_liftStaticE, Bool.and_self]
      · intro _ h; cases h
    | _ => intro _ h; cases h
  | _ => intro _ h; cases h

theorem noLIdsE_patchIdsInExpr {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr O Γ t) : noLIdsE (patchIdsInExpr e) = true := by
  induction e with
  | pair a b iha ihb =>
    simp only [patchIdsInExpr, noLIdsE, iha, ihb, Bool.and_self]
  | fst a iha =>
    simp only [patchIdsInExpr, noLIdsE, iha]
  | letE a b iha ihb =>
    dsimp only [patchIdsInExpr]
    cases hp : patchIdPairExpr a with
    | some a' =>
      simp only [noLIdsE, noLIdsE_patchIdPairExpr a a' hp, noLIdsE_liftStaticE, Bool.and_self]
    | none =>
      simp only [noLIdsE, iha, ihb, Bool.and_self]
  | _ => exact noLIdsE_liftStaticE _

theorem noLIdsC_patchIdsInComp {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O I Γ t) : noLIdsC (patchIdsInComp c) = true := by
  induction c with
  | ret e => exact noLIdsE_patchIdsInExpr e
  | bind c k ihc ihk => simp only [patchIdsInComp, noLIdsC, ihc, ihk, Bool.and_self]
  | _ => exact noLIdsC_liftStaticC _

private theorem exprOps_patchIdPairExpr {P : O.Op → Prop} {Γ : List (Ty (atomicSig ℓ Pt))}
    {u : Ty (atomicSig ℓ Pt)} {a : Expr O Γ u} (ha : ExprOps P a) :
    ∀ a', patchIdPairExpr a = some a' → ExprOps (Sum.elim P (fun _ => True)) a' := by
  cases a with
  | pair p restE =>
    cases p with
    | pair k₁ k₂ =>
      dsimp only [patchIdPairExpr, patchIdPairFst]
      unfold patchIdPairBound
      split
      · intro a' ha'
        cases ha'
        exact ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, exprOps_liftStaticE_of ha.2⟩
      · intro _ h; cases h
    | _ => intro _ h; cases h
  | _ => intro _ h; cases h

theorem exprOps_patchIdsInExpr {P : O.Op → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr O Γ t} (he : ExprOps P e) :
    ExprOps (Sum.elim P (fun _ => True)) (patchIdsInExpr e) := by
  induction e with
  | pair a b iha ihb => exact ⟨iha he.1, ihb he.2⟩
  | fst a iha => exact iha he
  | letE a b iha ihb =>
    dsimp only [patchIdsInExpr]
    cases hp : patchIdPairExpr a with
    | some a' => exact ⟨exprOps_patchIdPairExpr he.1 a' hp, exprOps_liftStaticE_of he.2⟩
    | none => exact ⟨iha he.1, ihb he.2⟩
  | _ => exact exprOps_liftStaticE_of he

theorem compOps_patchIdsInComp {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {P : O.Op → Prop} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp O I Γ t} (hc : CompOps P c) :
    CompOps (Sum.elim P (fun _ => True)) (patchIdsInComp c) := by
  induction c with
  | ret e => exact exprOps_patchIdsInExpr hc
  | bind c k ihc ihk => exact ⟨ihc hc.1, ihk hc.2⟩
  | _ => exact compOps_liftStaticC_of hc


/-- Syntactic `init`-only dynamic lift via `patchIdsInComp` + `elimDynInitOnlyRed`. -/
@[expose, reducible] def dynPatchInitOnlyRed (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out) :
    CostedReduction O I G Cd (dynInTy rIn) aIn aOut out :=
  elimDynInitOnlyRed L R₀ (patchIdsInComp R₀.init)

theorem dynPatchInitOnlyRed_eval {L : PureOpLift ℓ Pt O}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R₀ R_id : CostedReduction O I G Cd rIn aIn aOut out}
    {idA idB : IdentityKey} {x : rIn.denote}
    {adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote}
    (hσ : R_id.σ = R₀.σ)
    (hInit : instDynComp L idA idB (patchIdsInComp R₀.init) = hσ ▸ R_id.init)
    (hHdl : (hσ ▸ R_id.handle : Comp O I [R₀.σ, Cd.Q] (.prod Cd.R R₀.σ)) = R₀.handle)
    (hFin : (hσ ▸ R_id.finish : Comp O I [R₀.σ, aOut] out) = R₀.finish) :
    (dynPatchInitOnlyRed L R₀).eval adv ((idA, idB), x) = R_id.eval adv x :=
  elimDynInitOnlyRed_eval L R₀ R_id (patchIdsInComp R₀.init) hσ idA idB x hInit hHdl hFin adv

theorem dynPatchInitOnlyRed_totalCost_le (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (idA idB : IdentityKey)
    (hInst0 : instDynComp L idA idB (patchIdsInComp R₀.init) = R₀.init) (q : ℕ) :
    (dynPatchInitOnlyRed L R₀).totalCost q ≤ R₀.totalCost q + 9 :=
  elimDynInitOnlyRed_totalCost_le L R₀ (patchIdsInComp R₀.init)
    (noLIdsC_patchIdsInComp R₀.init) idA idB hInst0 q

theorem liftRed_dynPatchInitOnlyRed_totalQueries_eq (L : PureOpLift ℓ Pt O)
    {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hPure : ∀ (p : AtomicPureOp), qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (idA idB : IdentityKey)
    (hInst0 : instDynComp L idA idB (patchIdsInComp R₀.init) = R₀.init) (q : ℕ) :
    (liftRed I Emb tbl stbl (dynPatchInitOnlyRed L R₀)).totalQueries w ws q =
      (liftRed I Emb tbl stbl R₀).totalQueries w ws q :=
  liftRed_elimDynInitOnlyRed_totalQueries_eq L I Emb tbl stbl hPure w ws R₀
    (patchIdsInComp R₀.init) idA idB hInst0 q

theorem redOps_dynPatchInitOnlyRed (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} {P : O.Op → Prop}
    (hPure : ∀ (p : AtomicPureOp), (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps P (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)))
    {R₀ : CostedReduction O I G Cd rIn aIn aOut out}
    (hR₀ : RedOps P R₀) :
    RedOps P (dynPatchInitOnlyRed L R₀) :=
  redOps_elimDynInitOnlyRed L hPure (compOps_patchIdsInComp hR₀.1) hR₀


end PatchIds

section ConcreteGroup2

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

private theorem instDynComp_patch_spkInitHaltedC (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (idA idB : IdentityKey) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam)) =
      spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam := by
  dsimp only [spkInitHaltedC, atomicDraw256, liftTy, wk1Expr,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
    liftStaticC, liftStaticE, instDynComp, instDynExpr]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet _ idA idB _ rfl]
  dsimp only [spkInitGsE2EE, spkInitAliceE2EE, initFixedSpkBobE, eLet, idKeyPairLitE, idKeyLitE,
    liftExpr, renExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
    instDynExpr, dynIdKeyE]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet _ idA idB _ rfl]
  repeat rw [instDynExpr_liftStaticE]
  rfl


private theorem instDynComp_patch_hop2InitBodyTrackC (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (idA idB : IdentityKey) (k : ℕ) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam k)) =
      hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := by
  cases k <;> {
    dsimp only [hop2InitBodyTrackC,
      Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.drawBoolCoin,
      Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.draw256Coin,
      atomicDraw256, liftTy,
      Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.stMk,
      Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step.hstMk,
      hop2InitGsE2EE, hop2InitAliceE2EE, initFixedSpkBobE, eLet,
      idKeyPairLitE, idKeyLitE, liftExpr, renExpr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      wk1Expr, patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
      liftStaticC, liftStaticE, instDynComp, instDynExpr, dynIdKeyE]
    repeat rw [instDynExpr_patchIdsInExpr_of_noIdPairLet _ idA idB _ rfl]
    repeat rw [instDynExpr_liftStaticE]
    rfl
  }

private theorem instDynComp_patch_hop2InitPrfTrackC (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (idA idB : IdentityKey) (k : ℕ) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam k)) =
      hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := by
  cases k <;> {
    dsimp only [hop2InitPrfTrackC, compCoinToPrf, wk1Comp,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp,
      Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.drawBoolCoin,
      Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.draw256Coin,
      atomicDraw256, liftTy, hop2InitBodyTrackC,
      Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.stMk,
      Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step.hstMk,
      hop2InitGsE2EE, hop2InitAliceE2EE, initFixedSpkBobE, eLet,
      idKeyPairLitE, idKeyLitE, liftExpr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      wk1Expr, Comp.renameM, renExpr, patchIdsInComp, patchIdsInExpr,
      patchIdPairExpr, patchIdPairFst, patchIdPairBound,
      liftStaticC, liftStaticE, instDynComp, instDynExpr, dynIdKeyE]
    repeat rw [instDynExpr_patchIdsInExpr_of_noIdPairLet _ idA idB _ rfl]
    repeat rw [instDynExpr_liftStaticE]
    rfl
  }


private theorem instDynComp_patch_initEpoch0GsTrackC (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (idA idB : IdentityKey) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (initEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          defaultIdKey defaultIdKey)) =
      initEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB := by
  dsimp only [initEpoch0GsTrackC, initEpoch0GsWithPqrE2EC, liftCompCoins,
    initFixedSpkGsE, eLet, idKeyPairLitE, idKeyLitE, liftExpr,
    patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
    instDynComp, instDynExpr, dynIdKeyE]
  repeat rw [instDynExpr_liftStaticE]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet _ idA idB _ rfl]
  rfl


/-- 4. Dynamic `epoch0Red` (`dynInTy (.prod BV256 BV256) → CoinG`). -/
@[expose] def dynEpoch0Red (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt)
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) (dynInTy (.prod BV256 BV256)) .unit .bool .bool :=
  dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q).epoch0Red

theorem dynEpoch0Red_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (rc : BitVec 256 × BitVec 256)
    (A : Unit → _) :
    (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).eval A ((idA, idB), rc) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).epoch0Red.eval A rc := by
  dsimp only [dynEpoch0Red]
  rw [v1SessionRedsHaltedClamped_epoch0Red ℓ C K defaultIdKey defaultIdKey,
      v1SessionRedsHaltedClamped_epoch0Red ℓ C K idA idB]
  unfold epoch0DistinguisherProgHalted
  split_ifs
  · refine dynPatchInitOnlyRed_eval rfl ?_ rfl rfl
    exact instDynComp_patch_initEpoch0GsTrackC ℓ C K Dh encPt encT decT lam idA idB
  · exact dynPatchInitOnlyRed_eval rfl rfl rfl rfl

theorem dynEpoch0Red_totalCost_le (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).totalCost q ≤
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
        qep q).epoch0Red.totalCost q + 9 := by
  dsimp only [dynEpoch0Red]
  rw [v1SessionRedsHaltedClamped_epoch0Red ℓ C K defaultIdKey defaultIdKey]
  unfold epoch0DistinguisherProgHalted
  split_ifs
  · dsimp only [epoch0DistinguisherProgHaltedReal]
    exact dynPatchInitOnlyRed_totalCost_le _ _ defaultIdKey defaultIdKey
      (instDynComp_patch_initEpoch0GsTrackC ℓ C K Dh encPt encT decT lam defaultIdKey defaultIdKey) q
  · exact dynPatchInitOnlyRed_totalCost_le _ _ defaultIdKey defaultIdKey rfl q

/-- 5. Dynamic `uniformStartRed` (`dynInTy (.prod BV256 BV256) → CoinG`). -/
@[expose] def dynUniformStartRed (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt)
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) (dynInTy (.prod BV256 BV256)) .unit .bool .bool :=
  dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q).uniformStartRed

theorem dynUniformStartRed_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (rc : BitVec 256 × BitVec 256)
    (A : Unit → _) :
    (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).eval A ((idA, idB), rc) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).uniformStartRed.eval A rc := by
  dsimp only [dynUniformStartRed]
  rw [v1SessionRedsHaltedClamped_uniformStartRed ℓ C K defaultIdKey defaultIdKey,
      v1SessionRedsHaltedClamped_uniformStartRed ℓ C K idA idB]
  unfold uniformStartRedHalted
  split_ifs
  · refine dynPatchInitOnlyRed_eval rfl ?_ rfl rfl
    exact instDynComp_patch_initEpoch0GsTrackC ℓ C K Dh encPt encT decT lam idA idB
  · exact dynPatchInitOnlyRed_eval rfl rfl rfl rfl

theorem dynUniformStartRed_totalCost_le (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).totalCost q ≤
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
        qep q).uniformStartRed.totalCost q + 9 := by
  dsimp only [dynUniformStartRed]
  rw [v1SessionRedsHaltedClamped_uniformStartRed ℓ C K defaultIdKey defaultIdKey]
  unfold uniformStartRedHalted
  split_ifs
  · dsimp only [uniformStartRedHaltedReal]
    exact dynPatchInitOnlyRed_totalCost_le _ _ defaultIdKey defaultIdKey
      (instDynComp_patch_initEpoch0GsTrackC ℓ C K Dh encPt encT decT lam defaultIdKey defaultIdKey) q
  · exact dynPatchInitOnlyRed_totalCost_le _ _ defaultIdKey defaultIdKey rfl q


omit [SampleableType Pt] in
private theorem pureOpLiftSession_qFree_sessTbl (ℓ : ℕ) {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (p : AtomicPureOp) :
    qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam)
      ((pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam).mkPure
        (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true :=
  rfl


theorem liftRed_dynEpoch0Red_totalQueries_eq (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (Emb : TEmbed _ T') (stbl : SampQTbl (coinOnlyIface ℓ Pt) T')
    (w : (withOpQ (coinOnlyIface ℓ Pt) Emb
      (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl).Tag → ℕ)
    (ws : (withOpQ (coinOnlyIface ℓ Pt) Emb
      (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl).smp.Samp → ℕ) (qF : ℕ) :
    (liftRed (coinOnlyIface ℓ Pt) Emb (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl
      (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)).totalQueries w ws qF =
    (liftRed (coinOnlyIface ℓ Pt) Emb (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).epoch0Red).totalQueries w ws qF := by
  dsimp only [dynEpoch0Red]
  rw [v1SessionRedsHaltedClamped_epoch0Red ℓ C K defaultIdKey defaultIdKey]
  unfold epoch0DistinguisherProgHalted
  split_ifs
  · dsimp only [epoch0DistinguisherProgHaltedReal]
    exact liftRed_dynPatchInitOnlyRed_totalQueries_eq _ _ Emb _ stbl
      (pureOpLiftSession_qFree_sessTbl ℓ pe C K Dh encPt encT decT lam) w ws _
      defaultIdKey defaultIdKey
      (instDynComp_patch_initEpoch0GsTrackC ℓ C K Dh encPt encT decT lam defaultIdKey defaultIdKey)
      qF
  · exact liftRed_dynPatchInitOnlyRed_totalQueries_eq _ _ Emb _ stbl
      (pureOpLiftSession_qFree_sessTbl ℓ pe C K Dh encPt encT decT lam) w ws _
      defaultIdKey defaultIdKey rfl qF

theorem liftRed_dynUniformStartRed_totalQueries_eq (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (Emb : TEmbed _ T') (stbl : SampQTbl (coinOnlyIface ℓ Pt) T')
    (w : (withOpQ (coinOnlyIface ℓ Pt) Emb
      (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl).Tag → ℕ)
    (ws : (withOpQ (coinOnlyIface ℓ Pt) Emb
      (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl).smp.Samp → ℕ) (qF : ℕ) :
    (liftRed (coinOnlyIface ℓ Pt) Emb (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl
      (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)).totalQueries w ws qF =
    (liftRed (coinOnlyIface ℓ Pt) Emb (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).uniformStartRed).totalQueries w ws qF := by
  dsimp only [dynUniformStartRed]
  rw [v1SessionRedsHaltedClamped_uniformStartRed ℓ C K defaultIdKey defaultIdKey]
  unfold uniformStartRedHalted
  split_ifs
  · dsimp only [uniformStartRedHaltedReal]
    exact liftRed_dynPatchInitOnlyRed_totalQueries_eq _ _ Emb _ stbl
      (pureOpLiftSession_qFree_sessTbl ℓ pe C K Dh encPt encT decT lam) w ws _
      defaultIdKey defaultIdKey
      (instDynComp_patch_initEpoch0GsTrackC ℓ C K Dh encPt encT decT lam defaultIdKey defaultIdKey)
      qF
  · exact liftRed_dynPatchInitOnlyRed_totalQueries_eq _ _ Emb _ stbl
      (pureOpLiftSession_qFree_sessTbl ℓ pe C K Dh encPt encT decT lam) w ws _
      defaultIdKey defaultIdKey rfl qF


/-! ### Pure Tier-1 SPK dynamic reductions (matching `ChainLink.v1SpkHaltedTier1` across `w ∈ [64, 192]`) -/

/-- Pure Tier-1 dynamic `spkLeakRed` (`dynInTy BV256 → PtPrfG`), avoiding `SpkTier2Keys`
(`.mulK (2 ^ 64)` and `> 2 ^ 192` packed `Ty.tbl` keys) and agreeing unconditionally with
`spkLeakRedHaltedTier1 … idA idB … (qepClamp qep q)`. -/
@[expose] def dynSpkLeakRedTier1 (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (extractPtPrfIface ℓ Pt)
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) (dynInTy BV256) .unit .bool .bool :=
  dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
    (spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q
      (qepClamp qep q))

theorem dynSpkLeakRedTier1_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (s : BitVec 256)
    (A : Unit → _) :
    (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).eval A ((idA, idB), s) =
      (spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q
        (qepClamp qep q)).eval A s := by
  dsimp only [dynSpkLeakRedTier1]
  unfold spkLeakRedHaltedTier1
  split_ifs
  · refine dynPatchInitOnlyRed_eval rfl ?_ rfl rfl
    exact instDynComp_patch_spkInitHaltedC ℓ C K Dh encPt encT decT lam idA idB
  · exact dynPatchInitOnlyRed_eval rfl rfl rfl rfl

theorem dynSpkLeakRedTier1_totalCost_le (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).totalCost q ≤
      (spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q
        (qepClamp qep q)).totalCost q + 9 := by
  dsimp only [dynSpkLeakRedTier1]
  unfold spkLeakRedHaltedTier1
  split_ifs
  · dsimp only [spkLeakRedRInProgHaltedReal]
    exact dynPatchInitOnlyRed_totalCost_le _ _ defaultIdKey defaultIdKey
      (instDynComp_patch_spkInitHaltedC ℓ C K Dh encPt encT decT lam defaultIdKey defaultIdKey) q
  · exact dynPatchInitOnlyRed_totalCost_le _ _ defaultIdKey defaultIdKey rfl q

theorem liftRed_dynSpkLeakRedTier1_totalQueries_eq (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (Emb : TEmbed _ T') (stbl : SampQTbl (extractPtPrfIface ℓ Pt) T')
    (w : (withOpQ (extractPtPrfIface ℓ Pt) Emb
      (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl).Tag → ℕ)
    (ws : (withOpQ (extractPtPrfIface ℓ Pt) Emb
      (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl).smp.Samp → ℕ) (qF : ℕ) :
    (liftRed (extractPtPrfIface ℓ Pt) Emb (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl
      (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)).totalQueries w ws qF =
    (liftRed (extractPtPrfIface ℓ Pt) Emb (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl
      (spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q
        (qepClamp qep q))).totalQueries w ws qF := by
  dsimp only [dynSpkLeakRedTier1]
  unfold spkLeakRedHaltedTier1
  split_ifs
  · dsimp only [spkLeakRedRInProgHaltedReal]
    exact liftRed_dynPatchInitOnlyRed_totalQueries_eq _ _ Emb _ stbl
      (pureOpLiftSession_qFree_sessTbl ℓ pe C K Dh encPt encT decT lam) w ws _
      defaultIdKey defaultIdKey
      (instDynComp_patch_spkInitHaltedC ℓ C K Dh encPt encT decT lam defaultIdKey defaultIdKey) qF
  · exact liftRed_dynPatchInitOnlyRed_totalQueries_eq _ _ Emb _ stbl
      (pureOpLiftSession_qFree_sessTbl ℓ pe C K Dh encPt encT decT lam) w ws _
      defaultIdKey defaultIdKey rfl qF


/-- Pure Tier-1 dynamic `hop2PrgRedK` (`dynInTy (.prod BV256 (hop2ChallTy ℓ Pt)) → CoinG`),
agreeing unconditionally with `spkHop2PrgProgHaltedTier1 … idA idB … (qepClamp qep q) k`. -/
@[expose] def dynHop2PrgRedKTier1 (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q k : ℕ) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt)
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) (dynInTy (.prod BV256 (hop2ChallTy ℓ Pt))) .unit .bool .bool :=
  dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
    (spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q
      (qepClamp qep q) k)

theorem dynHop2PrgRedKTier1_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q k : ℕ)
    (x : (Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (hop2ChallTy ℓ Pt)).denote)
    (A : Unit → _) :
    (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k).eval A ((idA, idB), x) =
      (spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q
        (qepClamp qep q) k).eval A x := by
  dsimp only [dynHop2PrgRedKTier1]
  unfold spkHop2PrgProgHaltedTier1
  split_ifs
  · refine dynPatchInitOnlyRed_eval rfl ?_ rfl rfl
    exact instDynComp_patch_hop2InitBodyTrackC ℓ C K Dh encPt encT decT lam idA idB k
  · exact dynPatchInitOnlyRed_eval rfl rfl rfl rfl

theorem dynHop2PrgRedKTier1_totalCost_le (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q k : ℕ) :
    (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k).totalCost q ≤
      (spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q
        (qepClamp qep q) k).totalCost q + 9 := by
  dsimp only [dynHop2PrgRedKTier1]
  unfold spkHop2PrgProgHaltedTier1
  split_ifs
  · dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed]
    exact dynPatchInitOnlyRed_totalCost_le _ _ defaultIdKey defaultIdKey
      (instDynComp_patch_hop2InitBodyTrackC ℓ C K Dh encPt encT decT lam defaultIdKey
        defaultIdKey k) q
  · exact dynPatchInitOnlyRed_totalCost_le _ _ defaultIdKey defaultIdKey rfl q

theorem liftRed_dynHop2PrgRedKTier1_totalQueries_eq (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q k : ℕ)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (Emb : TEmbed _ T') (stbl : SampQTbl (coinOnlyIface ℓ Pt) T')
    (w : (withOpQ (coinOnlyIface ℓ Pt) Emb
      (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl).Tag → ℕ)
    (ws : (withOpQ (coinOnlyIface ℓ Pt) Emb
      (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl).smp.Samp → ℕ) (qF : ℕ) :
    (liftRed (coinOnlyIface ℓ Pt) Emb (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k)).totalQueries w ws qF =
    (liftRed (coinOnlyIface ℓ Pt) Emb (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl
      (spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q
        (qepClamp qep q) k)).totalQueries w ws qF := by
  dsimp only [dynHop2PrgRedKTier1]
  unfold spkHop2PrgProgHaltedTier1
  split_ifs
  · dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed]
    exact liftRed_dynPatchInitOnlyRed_totalQueries_eq _ _ Emb _ stbl
      (pureOpLiftSession_qFree_sessTbl ℓ pe C K Dh encPt encT decT lam) w ws _
      defaultIdKey defaultIdKey
      (instDynComp_patch_hop2InitBodyTrackC ℓ C K Dh encPt encT decT lam defaultIdKey
        defaultIdKey k) qF
  · exact liftRed_dynPatchInitOnlyRed_totalQueries_eq _ _ Emb _ stbl
      (pureOpLiftSession_qFree_sessTbl ℓ pe C K Dh encPt encT decT lam) w ws _
      defaultIdKey defaultIdKey rfl qF


/-- Pure Tier-1 dynamic `hop2PrfRedK` (`dynInTy BV256 → PtPrfG`), agreeing unconditionally with
`spkHop2PrfProgHaltedTier1 … idA idB … (qepClamp qep q) k`. -/
@[expose] def dynHop2PrfRedKTier1 (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q k : ℕ) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (extractPtPrfIface ℓ Pt)
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) (dynInTy BV256) .unit .bool .bool :=
  dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
    (spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q
      (qepClamp qep q) k)

theorem dynHop2PrfRedKTier1_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q k : ℕ) (s : BitVec 256)
    (A : Unit → _) :
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k).eval A ((idA, idB), s) =
      (spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q
        (qepClamp qep q) k).eval A s := by
  dsimp only [dynHop2PrfRedKTier1]
  unfold spkHop2PrfProgHaltedTier1
  split_ifs
  · refine dynPatchInitOnlyRed_eval rfl ?_ rfl rfl
    exact instDynComp_patch_hop2InitPrfTrackC ℓ C K Dh encPt encT decT lam idA idB k
  · exact dynPatchInitOnlyRed_eval rfl rfl rfl rfl

theorem dynHop2PrfRedKTier1_totalCost_le (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q k : ℕ) :
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k).totalCost q ≤
      (spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q
        (qepClamp qep q) k).totalCost q + 9 := by
  dsimp only [dynHop2PrfRedKTier1]
  unfold spkHop2PrfProgHaltedTier1
  split_ifs
  · dsimp only [spkHop2PrfProgHaltedReal]
    exact dynPatchInitOnlyRed_totalCost_le _ _ defaultIdKey defaultIdKey
      (instDynComp_patch_hop2InitPrfTrackC ℓ C K Dh encPt encT decT lam defaultIdKey
        defaultIdKey k) q
  · exact dynPatchInitOnlyRed_totalCost_le _ _ defaultIdKey defaultIdKey rfl q

theorem liftRed_dynHop2PrfRedKTier1_totalQueries_eq (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q k : ℕ)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (Emb : TEmbed _ T') (stbl : SampQTbl (extractPtPrfIface ℓ Pt) T')
    (w : (withOpQ (extractPtPrfIface ℓ Pt) Emb
      (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl).Tag → ℕ)
    (ws : (withOpQ (extractPtPrfIface ℓ Pt) Emb
      (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl).smp.Samp → ℕ) (qF : ℕ) :
    (liftRed (extractPtPrfIface ℓ Pt) Emb (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl
      (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k)).totalQueries w ws qF =
    (liftRed (extractPtPrfIface ℓ Pt) Emb (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl
      (spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q
        (qepClamp qep q) k)).totalQueries w ws qF := by
  dsimp only [dynHop2PrfRedKTier1]
  unfold spkHop2PrfProgHaltedTier1
  split_ifs
  · dsimp only [spkHop2PrfProgHaltedReal]
    exact liftRed_dynPatchInitOnlyRed_totalQueries_eq _ _ Emb _ stbl
      (pureOpLiftSession_qFree_sessTbl ℓ pe C K Dh encPt encT decT lam) w ws _
      defaultIdKey defaultIdKey
      (instDynComp_patch_hop2InitPrfTrackC ℓ C K Dh encPt encT decT lam defaultIdKey
        defaultIdKey k) qF
  · exact liftRed_dynPatchInitOnlyRed_totalQueries_eq _ _ Emb _ stbl
      (pureOpLiftSession_qFree_sessTbl ℓ pe C K Dh encPt encT decT lam) w ws _
      defaultIdKey defaultIdKey rfl qF


end ConcreteGroup2

end Group2

/-! ## 4. Group 3 combinators: `dynPureAuxRed` and `dynFig8SingleRed` -/

section DynPureAux

variable {S₁ : Sig} {ℓ : ℕ} {Pt : Type} {O₁ : Ops S₁} {O₂ : Ops (atomicSig ℓ Pt)}
  {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
  {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
  {C₁ : GameCodec S₁ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}

@[expose] def auxTailRen {a b c : Ty (atomicSig ℓ Pt)} :
    ∀ ⦃u⦄, Var [a, b] u → Var [b, a, c] u
  | _, .zero => .succ .zero
  | _, .succ .zero => .zero

/-- Shared post-`splitIn` `init` continuation of `compilePureAuxRed`. -/
@[expose] def pureAuxInitTail
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ (IdsT ℓ Pt))
    {aIn₁ aOut₁ out₁ : Ty S₁} {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    (A : PureAuxAdapters M.fSort O₂ C₁ C₂ (IdsT ℓ Pt) .unit aIn₁ aOut₁ out₁ .unit aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ .unit aIn₁ aOut₁ out₁) :
    Comp O₂ I₂ [.prod (mapTy M.fSort .unit) (IdsT ℓ Pt), .unit]
      (.prod aIn₂ (.prod (mapTy M.fSort R.σ) (IdsT ℓ Pt))) :=
  .bind (.ret (.snd (.var .zero)))
    (.bind (.ret (.fst (.var (.succ .zero))))
      (.bind (Comp.wkTop2 (compilePureAuxComp M R.init))
        (.ret
          (.pair
            (.letE (.fst (.var .zero)) (Expr.wkTop1 A.adaptAIn))
            (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero))))))))

/-- Dynamic-input `compilePureAuxRed` sharing `σ`, `handle`, and `finish` verbatim (`rfl`) with
`compilePureAuxRed M A R`, while constructing `((), (idA, idB))` directly from `dynInTy .unit`. -/
@[expose] def dynPureAuxRed
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ (IdsT ℓ Pt))
    {aIn₁ aOut₁ out₁ : Ty S₁} {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    (A : PureAuxAdapters M.fSort O₂ C₁ C₂ (IdsT ℓ Pt) .unit aIn₁ aOut₁ out₁ .unit aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ .unit aIn₁ aOut₁ out₁) :
    CostedReduction O₂ I₂ G C₂ (dynInTy .unit) aIn₂ aOut₂ out₂ :=
  mkInitOnlyDynRed (compilePureAuxRed M A R)
    (.bind (.ret (.pair .unit (.fst .v0)))
      (.bind (.ret .unit)
        ((pureAuxInitTail M A R).renameM auxTailRen)))

theorem dynPureAuxRed_eval_gen {O₁' : Ops S₁}
    (M₀ : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ (IdsT ℓ Pt))
    (M_id : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁' O₂ I₁ I₂ (IdsT ℓ Pt))
    {aIn₁ aOut₁ out₁ : Ty S₁} {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    (A₀ : PureAuxAdapters M₀.fSort O₂ C₁ C₂ (IdsT ℓ Pt) .unit aIn₁ aOut₁ out₁
      .unit aIn₂ aOut₂ out₂)
    (A_id : PureAuxAdapters M_id.fSort O₂ C₁ C₂ (IdsT ℓ Pt) .unit aIn₁ aOut₁ out₁
      .unit aIn₂ aOut₂ out₂)
    (R₀ : CostedReduction O₁ I₁ G C₁ .unit aIn₁ aOut₁ out₁)
    (R_id : CostedReduction O₁' I₁ G C₁ .unit aIn₁ aOut₁ out₁)
    (idA idB : IdentityKey)
    (hfSort : M_id.fSort = M₀.fSort)
    (hσ : R_id.σ = R₀.σ)
    (hSplit : A_id.splitIn.eval (.cons () .nil) = ((), (idA, idB)))
    (hInitC : compilePureAuxComp M_id R_id.init =
      (by rw [hfSort, hσ]; exact compilePureAuxComp M₀ R₀.init))
    (hHdlC : compilePureAuxComp M_id R_id.handle =
      (by rw [hfSort, hσ]; exact compilePureAuxComp M₀ R₀.handle))
    (hFinC : compilePureAuxComp M_id R_id.finish =
      (by rw [hfSort, hσ]; exact compilePureAuxComp M₀ R₀.finish))
    (hAIn : A_id.adaptAIn = hfSort ▸ A₀.adaptAIn)
    (hQ : A_id.adaptQ = hfSort ▸ A₀.adaptQ)
    (hR : A_id.adaptR = hfSort ▸ A₀.adaptR)
    (hAOut : A_id.adaptAOut = hfSort ▸ A₀.adaptAOut)
    (hOut : A_id.adaptOut = hfSort ▸ A₀.adaptOut)
    (adv : aIn₂.denote → OracleComp (unifSpec + G) aOut₂.denote) :
    (dynPureAuxRed M₀ A₀ R₀).eval adv ((idA, idB), ()) =
      (compilePureAuxRed M_id A_id R_id).eval adv () := by
  rcases M₀ with ⟨fSort₀, opM₀, sampM₀, qM₀⟩
  rcases M_id with ⟨fSort₁, opM₁, sampM₁, qM₁⟩
  rcases R₀ with ⟨σ₀, init₀, hdl₀, fin₀⟩
  rcases R_id with ⟨σ₁, init₁, hdl₁, fin₁⟩
  dsimp only at hfSort hσ hInitC hHdlC hFinC hAIn hQ hR hAOut hOut
  cases hfSort
  cases hσ
  refine mkInitOnlyDynRed_eval
    (compilePureAuxRed ⟨fSort₀, opM₀, sampM₀, qM₀⟩ A₀ ⟨σ₀, init₀, hdl₀, fin₀⟩) _
    (compilePureAuxRed ⟨fSort₀, opM₁, sampM₁, qM₁⟩ A_id ⟨σ₀, init₁, hdl₁, fin₁⟩)
    rfl idA idB () ?_ ?_ ?_ adv
  · dsimp only [compilePureAuxRed]
    have hTailEq :
        pureAuxInitTail ⟨fSort₀, opM₁, sampM₁, qM₁⟩ A_id ⟨σ₀, init₁, hdl₁, fin₁⟩ =
          pureAuxInitTail ⟨fSort₀, opM₀, sampM₀, qM₀⟩ A₀ ⟨σ₀, init₀, hdl₀, fin₀⟩ := by
      simp only [pureAuxInitTail, hInitC, hAIn]; rfl
    change
      (pure (((), (idA, idB)) : (Ty.prod (mapTy fSort₀ .unit) (IdsT ℓ Pt)).denote) >>= fun x =>
        pure (() : Ty.unit.denote) >>= fun y =>
          ((pureAuxInitTail ⟨fSort₀, opM₀, sampM₀, qM₀⟩ A₀ ⟨σ₀, init₀, hdl₀, fin₀⟩).renameM
            auxTailRen).eval
            (.cons y (.cons x (.cons (t := dynInTy .unit) ((idA, idB), ()) .nil)))) =
      (pure (A_id.splitIn.eval (.cons (t := .unit) () .nil)) >>= fun x =>
        (pureAuxInitTail ⟨fSort₀, opM₁, sampM₁, qM₁⟩ A_id ⟨σ₀, init₁, hdl₁, fin₁⟩).eval
          (.cons x (.cons (t := .unit) () .nil)))
    simp only [hSplit, hTailEq, pure_bind]
    exact Comp.renameM_eval
      (pureAuxInitTail ⟨fSort₀, opM₀, sampM₀, qM₀⟩ A₀ ⟨σ₀, init₀, hdl₀, fin₀⟩)
      (fun ⦃_⦄ v => by
        cases v with
        | zero => rfl
        | succ v => cases v with | zero => rfl | succ w => nomatch w)
  · simp only [compilePureAuxRed, hHdlC, hQ, hR]; rfl
  · simp only [compilePureAuxRed, hFinC, hAOut, hOut]; rfl

theorem dynPureAuxRed_eval
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ (IdsT ℓ Pt))
    {aIn₁ aOut₁ out₁ : Ty S₁} {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    (A₀ A_id : PureAuxAdapters M.fSort O₂ C₁ C₂ (IdsT ℓ Pt) .unit aIn₁ aOut₁ out₁
      .unit aIn₂ aOut₂ out₂)
    (R₀ : CostedReduction O₁ I₁ G C₁ .unit aIn₁ aOut₁ out₁)
    (idA idB : IdentityKey)
    (hSplit : A_id.splitIn.eval (.cons () .nil) = ((), (idA, idB)))
    (hAIn : A_id.adaptAIn = A₀.adaptAIn)
    (hQ : A_id.adaptQ = A₀.adaptQ)
    (hR : A_id.adaptR = A₀.adaptR)
    (hAOut : A_id.adaptAOut = A₀.adaptAOut)
    (hOut : A_id.adaptOut = A₀.adaptOut)
    (adv : aIn₂.denote → OracleComp (unifSpec + G) aOut₂.denote) :
    (dynPureAuxRed M A₀ R₀).eval adv ((idA, idB), ()) =
      (compilePureAuxRed M A_id R₀).eval adv () :=
  dynPureAuxRed_eval_gen M M A₀ A_id R₀ R₀ idA idB rfl rfl hSplit rfl rfl rfl
    hAIn hQ hR hAOut hOut adv


/-- Inner `Ty`-only dispatch for `dynPureAuxInit` on `.bind (.ret e₁) tail`. -/
@[expose] def dynPureAuxBind :
    {u t : Ty (atomicSig ℓ Pt)} →
    Expr O₂ [.unit] u → Comp O₂ I₂ [u, .unit] t →
    Comp O₂ I₂ [dynInTy .unit] t
  | .prod .unit (.prod (.base AtomicSort.idKey) (.base AtomicSort.idKey)), _, _, tail =>
      .bind (.ret (.pair .unit (.fst .v0)))
        (.bind (.ret .unit) (tail.renameM auxTailRen))
  | _, _, e₁, tail =>
      .bind (.ret (.snd .v0))
        ((Comp.bind (.ret e₁) tail).renameM (fun _ v => match v with | .zero => .zero))

/-- Uniform `init` rewriter turning any `compilePureAuxRed M A R` into `dynPureAuxRed M A R` (`rfl`)
and any `.ret`-initialized dummy reduction into `prependIdsRed` (`rfl`). -/
@[expose] def dynPureAuxInit
    {t : Ty (atomicSig ℓ Pt)} :
    Comp O₂ I₂ [.unit] t → Comp O₂ I₂ [dynInTy .unit] t
  | .bind (.ret e₁) tail => dynPureAuxBind e₁ tail
  | c =>
      .bind (.ret (.snd .v0))
        (c.renameM (fun _ v => match v with | .zero => .zero))

/-- Uniform single-session `Fig8`/`DF` dynamic lift over `mkInitOnlyDynRed`. -/
@[expose] def dynFig8SingleRed
    {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O₂ I₂ G C₂ .unit aIn₂ aOut₂ out₂) :
    CostedReduction O₂ I₂ G C₂ (dynInTy .unit) aIn₂ aOut₂ out₂ :=
  mkInitOnlyDynRed R₀ (dynPureAuxInit R₀.init)

theorem dynFig8SingleRed_compilePureAuxRed
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ (IdsT ℓ Pt))
    {aIn₁ aOut₁ out₁ : Ty S₁} {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    (A : PureAuxAdapters M.fSort O₂ C₁ C₂ (IdsT ℓ Pt) .unit aIn₁ aOut₁ out₁ .unit aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ .unit aIn₁ aOut₁ out₁) :
    dynFig8SingleRed (compilePureAuxRed M A R) = dynPureAuxRed M A R :=
  rfl

private theorem dynPureAuxInit_cost_le
    {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O₂ I₂ [.unit] t) :
    (dynPureAuxInit c).cost ≤ c.cost + 12 := by
  cases c with
  | bind c₁ tail =>
    cases c₁ with
    | ret e₁ =>
      have hs : 1 ≤ e₁.cost := Expr.one_le_cost e₁
      dsimp only [dynPureAuxInit]
      unfold dynPureAuxBind
      split
      · simp only [Comp.cost, Expr.cost, Expr.v0, Comp.renameM_cost] at hs ⊢
        omega
      · simp only [Comp.cost, Expr.cost, Expr.v0, Comp.renameM_cost]
        omega
    | _ =>
      simp only [dynPureAuxInit, Comp.cost, Expr.cost, Expr.v0, Comp.renameM_cost]
      omega
  | _ =>
    simp only [dynPureAuxInit, Comp.cost, Expr.cost, Expr.v0, Comp.renameM_cost]
    omega

theorem dynFig8SingleRed_totalCost_le
    {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O₂ I₂ G C₂ .unit aIn₂ aOut₂ out₂) (q : ℕ) :
    (dynFig8SingleRed R₀).totalCost q ≤ R₀.totalCost q + 12 := by
  have hInitLe := dynPureAuxInit_cost_le R₀.init
  simp only [CostedReduction.totalCost, dynFig8SingleRed, mkInitOnlyDynRed]
  omega

private theorem compOps_dynPureAuxInit {P : O₂.Op → Prop}
    {t : Ty (atomicSig ℓ Pt)}
    {c : Comp O₂ I₂ [.unit] t} (hc : CompOps P c) :
    CompOps P (dynPureAuxInit c) := by
  cases c with
  | bind c₁ tail =>
    cases c₁ with
    | ret e₁ =>
      dsimp only [dynPureAuxInit]
      unfold dynPureAuxBind
      split
      · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM tail auxTailRen).2 hc.2⟩
      · exact ⟨trivial, (compOps_renameM (Comp.bind (.ret e₁) tail) _).2 hc⟩
    | _ => exact ⟨trivial, (compOps_renameM _ _).2 hc⟩
  | _ => exact ⟨trivial, (compOps_renameM _ _).2 hc⟩

theorem redOps_dynFig8SingleRed {P : O₂.Op → Prop}
    {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    {R₀ : CostedReduction O₂ I₂ G C₂ .unit aIn₂ aOut₂ out₂}
    (hR : RedOps P R₀) :
    RedOps P (dynFig8SingleRed R₀) :=
  ⟨compOps_dynPureAuxInit hR.1, hR.2.1, hR.2.2⟩


/-- Check that any `.bind (.ret e₁) _` prefix of `init` is query-free with respect to `tbl`. -/
@[expose] def qFreeInitSplit {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O₂ T') {t : Ty (atomicSig ℓ Pt)} : Comp O₂ I₂ [.unit] t → Bool
  | .bind (.ret e₁) _ => qFree tbl e₁
  | _ => true

private theorem dynPureAuxInit_queries_eq {ι' : Type} {T' : OracleSpec ι'}
    (Emb : TEmbed T T') (tbl : OpQTbl O₂ T') (stbl : SampQTbl I₂ T')
    (w : (withOpQ I₂ Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I₂ Emb tbl stbl).smp.Samp → ℕ)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O₂ I₂ [.unit] t)
    (hQFree : qFreeInitSplit tbl c = true) :
    (liftC I₂ Emb tbl stbl (dynPureAuxInit c)).queries w ws =
      (liftC I₂ Emb tbl stbl c).queries w ws := by
  cases c with
  | bind c₁ tail =>
    cases c₁ with
    | ret e₁ =>
      dsimp only [qFreeInitSplit] at hQFree
      have hqe₁ := liftE_qFree_queries_zero I₂ Emb tbl stbl w ws e₁ hQFree
      dsimp only [dynPureAuxInit]
      unfold dynPureAuxBind
      split
      · have hq1 := liftE_qFree_queries_zero I₂ Emb tbl stbl w ws
          (Expr.pair (.unit : Expr O₂ [dynInTy .unit] .unit) (.fst .v0)) rfl
        have hq2 := liftE_qFree_queries_zero I₂ Emb tbl stbl w ws
          (.unit : Expr O₂ [.prod .unit (IdsT ℓ Pt), dynInTy .unit] .unit) rfl
        simp only [liftC, Comp.queries, hq1, hq2, hqe₁, Nat.zero_add]
        exact liftC_renameM_queries_eq I₂ Emb tbl stbl w ws auxTailRen tail
      · have hqs := liftE_qFree_queries_zero I₂ Emb tbl stbl w ws
          (.snd (.v0 : Expr O₂ [dynInTy .unit] (dynInTy .unit))) rfl
        simp only [liftC, Comp.queries, hqs, Nat.zero_add]
        exact liftC_renameM_queries_eq I₂ Emb tbl stbl w ws _ (Comp.bind (.ret e₁) tail)
    | _ =>
      have hqs := liftE_qFree_queries_zero I₂ Emb tbl stbl w ws
        (.snd (.v0 : Expr O₂ [dynInTy .unit] (dynInTy .unit))) rfl
      simp only [dynPureAuxInit, liftC, Comp.queries, hqs, Nat.zero_add]
      exact liftC_renameM_queries_eq I₂ Emb tbl stbl w ws _ _
  | _ =>
    have hqs := liftE_qFree_queries_zero I₂ Emb tbl stbl w ws
      (.snd (.v0 : Expr O₂ [dynInTy .unit] (dynInTy .unit))) rfl
    simp only [dynPureAuxInit, liftC, Comp.queries, hqs, Nat.zero_add]
    exact liftC_renameM_queries_eq I₂ Emb tbl stbl w ws _ _


theorem qFree_fig8SplitIn [DecidableEq Pt] [Zero Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (atomicFig8Ops ℓ Pt C Dh encPt encT lam) T')
    (hPure : ∀ p : AtomicPureOp, tbl (.inl (.inl p)) = none) :
    qFree tbl (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) = true := by
  simp [fig8SplitIn, idKeyLitExpr, opPure, qFree, hPure]

end DynPureAux

/-! ## 5. Group 3: All 14 single-session `Fig8` and `DeliverForge` reductions -/

section CastOps

@[expose] def castOpsExpr {S : Sig} {Op : Type} {dom cod : Op → Ty S}
    {ev₁ ev₂ : (o : Op) → (dom o).denote → (cod o).denote}
    {cost₁ cost₂ : Op → ℕ} {sz₁ sz₂ : Op → ℕ} :
    {Γ : List (Ty S)} → {t : Ty S} →
      Expr ⟨Op, dom, cod, ev₁, cost₁, sz₁⟩ Γ t →
      Expr ⟨Op, dom, cod, ev₂, cost₂, sz₂⟩ Γ t
  | _, _, .var v => .var v
  | _, _, .unit => .unit
  | _, _, .bool b => .bool b
  | _, _, .nat n => .nat n
  | _, _, .add a b => .add (castOpsExpr a) (castOpsExpr b)
  | _, _, .sub a b => .sub (castOpsExpr a) (castOpsExpr b)
  | _, _, .mulK k a => .mulK k (castOpsExpr a)
  | _, _, .divK k a => .divK k (castOpsExpr a)
  | _, _, .modK k a => .modK k (castOpsExpr a)
  | _, _, .lt a b => .lt (castOpsExpr a) (castOpsExpr b)
  | _, _, .eqN a b => .eqN (castOpsExpr a) (castOpsExpr b)
  | _, _, .not a => .not (castOpsExpr a)
  | _, _, .and a b => .and (castOpsExpr a) (castOpsExpr b)
  | _, _, .ite c a b => .ite (castOpsExpr c) (castOpsExpr a) (castOpsExpr b)
  | _, _, .pair a b => .pair (castOpsExpr a) (castOpsExpr b)
  | _, _, .fst a => .fst (castOpsExpr a)
  | _, _, .snd a => .snd (castOpsExpr a)
  | _, _, .inl a => .inl (castOpsExpr a)
  | _, _, .inr a => .inr (castOpsExpr a)
  | _, _, .none => .none
  | _, _, .some a => .some (castOpsExpr a)
  | _, _, .caseOpt e n s => .caseOpt (castOpsExpr e) (castOpsExpr n) (castOpsExpr s)
  | _, _, .caseSum e l r => .caseSum (castOpsExpr e) (castOpsExpr l) (castOpsExpr r)
  | _, _, .letE e b => .letE (castOpsExpr e) (castOpsExpr b)
  | _, _, .op o a =>
    Expr.op (O := ⟨Op, dom, cod, ev₂, cost₂, sz₂⟩) o (castOpsExpr a)
  | _, _, .nil => .nil
  | _, _, .cons x l => .cons (castOpsExpr x) (castOpsExpr l)
  | _, _, .len l => .len (castOpsExpr l)
  | _, _, .take n l => .take (castOpsExpr n) (castOpsExpr l)
  | _, _, .appendL K a b => .appendL K (castOpsExpr a) (castOpsExpr b)
  | _, _, .findB K l p => .findB K (castOpsExpr l) (castOpsExpr p)
  | _, _, .anyB K l p => .anyB K (castOpsExpr l) (castOpsExpr p)
  | _, _, .mapB K l f => .mapB K (castOpsExpr l) (castOpsExpr f)
  | _, _, .foldrB K l z f => .foldrB K (castOpsExpr l) (castOpsExpr z) (castOpsExpr f)
  | _, _, .tconst a => .tconst (castOpsExpr a)
  | _, _, .tget m i => .tget (castOpsExpr m) (castOpsExpr i)
  | _, _, .tset m i a => .tset (castOpsExpr m) (castOpsExpr i) (castOpsExpr a)

@[expose] def castOpsComp {S : Sig} {Op : Type} {dom cod : Op → Ty S}
    {ev₁ ev₂ : (o : Op) → (dom o).denote → (cod o).denote}
    {cost₁ cost₂ : Op → ℕ} {sz₁ sz₂ : Op → ℕ}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} →
      Comp ⟨Op, dom, cod, ev₁, cost₁, sz₁⟩ I₁ Γ t →
      Comp ⟨Op, dom, cod, ev₂, cost₂, sz₂⟩ I₁ Γ t
  | _, _, .ret e => .ret (castOpsExpr e)
  | _, _, .bind c k => .bind (castOpsComp c) (castOpsComp k)
  | _, _, .ite b c d => .ite (castOpsExpr b) (castOpsComp c) (castOpsComp d)
  | _, _, .caseOpt e n s => .caseOpt (castOpsExpr e) (castOpsComp n) (castOpsComp s)
  | _, _, .caseSum e l r => .caseSum (castOpsExpr e) (castOpsComp l) (castOpsComp r)
  | _, _, .sample s e => .sample s (castOpsExpr e)
  | _, _, .query g e => .query g (castOpsExpr e)
  | _, _, .iter n e body => .iter n (castOpsExpr e) (castOpsComp body)
  | _, _, .findM K l p => .findM K (castOpsExpr l) (castOpsComp p)
  | _, _, .anyM K l p => .anyM K (castOpsExpr l) (castOpsComp p)
  | _, _, .mapM K l f => .mapM K (castOpsExpr l) (castOpsComp f)
  | _, _, .consumeFirstM K l p mk =>
    .consumeFirstM K (castOpsExpr l) (castOpsComp p) (castOpsExpr mk)
  | _, _, .foldM K l z f => .foldM K (castOpsExpr l) (castOpsExpr z) (castOpsComp f)

private theorem compilePureAuxExpr_castOpsExpr {S₁ S₂ : Sig} {Op : Type} {dom cod : Op → Ty S₁}
    {ev₁ ev₂ : (o : Op) → (dom o).denote → (cod o).denote}
    {cost₁ cost₂ : Op → ℕ} {sz₁ sz₂ : Op → ℕ}
    {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {auxT : Ty S₂}
    (fS : S₁.Base → Ty S₂)
    (opM₁ opM₂ : (o : Op) → Expr O₂ [mapTy fS (dom o), auxT] (mapTy fS (cod o)))
    (sM : (s : I₁.smp.Samp) →
      Comp O₂ I₂ [mapTy fS (I₁.smp.sDom s), auxT] (mapTy fS (I₁.smp.sTy s)))
    (qM : (g : I₁.Tag) → Comp O₂ I₂ [mapTy fS (I₁.dom g), auxT] (mapTy fS (I₁.cod g)))
    (hop : ∀ o, opM₁ o = opM₂ o)
    {Γ : List (Ty S₁)} {t : Ty S₁}
    (e : Expr ⟨Op, dom, cod, ev₁, cost₁, sz₁⟩ Γ t) :
    compilePureAuxExpr
      (PureAuxBundle.mk (O₁ := ⟨Op, dom, cod, ev₁, cost₁, sz₁⟩) fS opM₁ sM qM) e =
      compilePureAuxExpr
        (PureAuxBundle.mk (O₁ := ⟨Op, dom, cod, ev₂, cost₂, sz₂⟩) fS opM₂ sM qM)
        (castOpsExpr (ev₂ := ev₂) (cost₂ := cost₂) (sz₂ := sz₂) e) := by
  cases funext hop
  induction e <;> simp only [castOpsExpr, compilePureAuxExpr, *]

private theorem compilePureAuxComp_castOpsComp {S₁ S₂ : Sig} {Op : Type} {dom cod : Op → Ty S₁}
    {ev₁ ev₂ : (o : Op) → (dom o).denote → (cod o).denote}
    {cost₁ cost₂ : Op → ℕ} {sz₁ sz₂ : Op → ℕ}
    {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {auxT : Ty S₂}
    (fS : S₁.Base → Ty S₂)
    (opM₁ opM₂ : (o : Op) → Expr O₂ [mapTy fS (dom o), auxT] (mapTy fS (cod o)))
    (sM : (s : I₁.smp.Samp) →
      Comp O₂ I₂ [mapTy fS (I₁.smp.sDom s), auxT] (mapTy fS (I₁.smp.sTy s)))
    (qM : (g : I₁.Tag) → Comp O₂ I₂ [mapTy fS (I₁.dom g), auxT] (mapTy fS (I₁.cod g)))
    (hop : ∀ o, opM₁ o = opM₂ o)
    {Γ : List (Ty S₁)} {t : Ty S₁}
    (c : Comp ⟨Op, dom, cod, ev₁, cost₁, sz₁⟩ I₁ Γ t) :
    compilePureAuxComp
      (PureAuxBundle.mk (O₁ := ⟨Op, dom, cod, ev₁, cost₁, sz₁⟩) fS opM₁ sM qM) c =
      compilePureAuxComp
        (PureAuxBundle.mk (O₁ := ⟨Op, dom, cod, ev₂, cost₂, sz₂⟩) fS opM₂ sM qM)
        (castOpsComp (ev₂ := ev₂) (cost₂ := cost₂) (sz₂ := sz₂) c) := by
  induction c <;>
    simp only [castOpsComp, compilePureAuxComp,
      compilePureAuxExpr_castOpsExpr (ev₂ := ev₂) (cost₂ := cost₂) (sz₂ := sz₂)
        fS opM₁ opM₂ sM qM hop, *]

private theorem ckaOpMacro_idOf_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf₁ idOf₂ : Party → IdentityKey) (lam : Pt) (B0 : ℕ)
    (o : CryptoGames.CKA.CKAOp) :
    Computational.Proofs.SessionCostedFig8.Bundles.ckaOpMacro ℓ Pt C Dh encPt encT idOf₁ lam B0 o =
      Computational.Proofs.SessionCostedFig8.Bundles.ckaOpMacro ℓ Pt C Dh encPt encT idOf₂ lam B0
        o := by
  cases o <;> rfl

section EngineCast
variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  (fs₁ fs₂ : CryptoGames.FSAEADScheme K SS RS (Header T) M E)
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S₀" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO₁" => ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fs₁.initSender fs₁.initReceiver fs₁.send fs₁.receive eqT eqI eqM eqE lam defaultE
local notation "OO₂" => ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fs₂.initSender fs₂.initReceiver fs₂.send fs₂.receive eqT eqI eqM eqE lam defaultE
local notation "II_cka" => ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "II_prng" => prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "II_fs" => fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK

private def castE {Γ' : List (Ty S₀)} {t : Ty S₀} (e : Expr OO₁ Γ' t) : Expr OO₂ Γ' t := castOpsExpr e
private def castC {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S₀ TSpec}
    {Γ' : List (Ty S₀)} {t : Ty S₀} (c : Comp OO₁ I' Γ' t) : Comp OO₂ I' Γ' t := castOpsComp c

local notation "CE" => castE fs₁ fs₂
local notation "CC" => castC fs₁ fs₂
local notation "VpT" => @vpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "HcT" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E

private theorem castE_var {Γ' t} (v : Var Γ' t) : CE (Expr.var (O := OO₁) v) = Expr.var (O := OO₂) v := rfl
private theorem castE_unit {Γ'} : CE (.unit : Expr OO₁ Γ' .unit) = .unit := rfl
private theorem castE_bool {Γ'} (b : Bool) : CE (.bool b : Expr OO₁ Γ' .bool) = .bool b := rfl
private theorem castE_nat {Γ'} (n : ℕ) : CE (.nat n : Expr OO₁ Γ' .nat) = .nat n := rfl
private theorem castE_add {Γ'} (a b : Expr OO₁ Γ' .nat) : CE (.add a b) = .add (CE a) (CE b) := rfl
private theorem castE_sub {Γ'} (a b : Expr OO₁ Γ' .nat) : CE (.sub a b) = .sub (CE a) (CE b) := rfl
private theorem castE_lt {Γ'} (a b : Expr OO₁ Γ' .nat) : CE (.lt a b) = .lt (CE a) (CE b) := rfl
private theorem castE_eqN {Γ'} (a b : Expr OO₁ Γ' .nat) : CE (.eqN a b) = .eqN (CE a) (CE b) := rfl
private theorem castE_not {Γ'} (a : Expr OO₁ Γ' .bool) : CE (.not a) = .not (CE a) := rfl
private theorem castE_and {Γ'} (a b : Expr OO₁ Γ' .bool) : CE (.and a b) = .and (CE a) (CE b) := rfl
private theorem castE_ite {Γ' t} (c : Expr OO₁ Γ' .bool) (a b : Expr OO₁ Γ' t) : CE (.ite c a b) = .ite (CE c) (CE a) (CE b) := rfl
private theorem castE_pair {Γ' a b} (x : Expr OO₁ Γ' a) (y : Expr OO₁ Γ' b) : CE (.pair x y) = .pair (CE x) (CE y) := rfl
private theorem castE_fst {Γ' a b} (x : Expr OO₁ Γ' (.prod a b)) : CE (.fst x) = .fst (CE x) := rfl
private theorem castE_snd {Γ' a b} (x : Expr OO₁ Γ' (.prod a b)) : CE (.snd x) = .snd (CE x) := rfl
private theorem castE_inl {Γ' a b} (x : Expr OO₁ Γ' a) : CE (.inl x : Expr OO₁ Γ' (.sum a b)) = .inl (CE x) := rfl
private theorem castE_inr {Γ' a b} (x : Expr OO₁ Γ' b) : CE (.inr x : Expr OO₁ Γ' (.sum a b)) = .inr (CE x) := rfl
private theorem castE_none {Γ' a} : CE (.none : Expr OO₁ Γ' (.opt a)) = .none := rfl
private theorem castE_some {Γ' a} (x : Expr OO₁ Γ' a) : CE (.some x) = .some (CE x) := rfl
private theorem castE_caseOpt {Γ' a b} (e : Expr OO₁ Γ' (.opt a)) (n : Expr OO₁ Γ' b) (s : Expr OO₁ (a :: Γ') b) :
    CE (.caseOpt e n s) = .caseOpt (CE e) (CE n) (CE s) := rfl
private theorem castE_letE {Γ' a b} (e : Expr OO₁ Γ' a) (k : Expr OO₁ (a :: Γ') b) : CE (.letE e k) = .letE (CE e) (CE k) := rfl
private theorem castE_op {Γ' : List (Ty S₀)} (o : CKAOp) (a : Expr OO₁ Γ' ((OO₁).dom o)) :
    CE (Expr.op (O := OO₁) o a) = Expr.op (O := OO₂) o (CE a) := rfl
private theorem castE_tconst {Γ' a} (x : Expr OO₁ Γ' a) : CE (.tconst x) = .tconst (CE x) := rfl
private theorem castE_tget {Γ' a} (m : Expr OO₁ Γ' (.tbl a)) (i : Expr OO₁ Γ' .nat) : CE (.tget m i) = .tget (CE m) (CE i) := rfl
private theorem castE_tset {Γ' a} (m : Expr OO₁ Γ' (.tbl a)) (i : Expr OO₁ Γ' .nat) (x : Expr OO₁ Γ' a) :
    CE (.tset m i x) = .tset (CE m) (CE i) (CE x) := rfl

section CastCBase
variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
  {I' : Iface (ckaSig KC Γ CCoins T I KR RSt K SS RS M E) TSpec}
private theorem castC_ret {Γ' t} (e : Expr OO₁ Γ' t) : CC (.ret e : Comp OO₁ I' Γ' t) = .ret (CE e) := rfl
private theorem castC_bind {Γ' a b} (c : Comp OO₁ I' Γ' a) (k : Comp OO₁ I' (a :: Γ') b) : CC (.bind c k) = .bind (CC c) (CC k) := rfl
private theorem castC_ite {Γ' t} (b : Expr OO₁ Γ' .bool) (c d : Comp OO₁ I' Γ' t) : CC (.ite b c d) = .ite (CE b) (CC c) (CC d) := rfl
private theorem castC_caseOpt {Γ' a b} (e : Expr OO₁ Γ' (.opt a)) (n : Comp OO₁ I' Γ' b) (s : Comp OO₁ I' (a :: Γ') b) :
    CC (.caseOpt e n s) = .caseOpt (CE e) (CC n) (CC s) := rfl
private theorem castC_caseSum {Γ' a b c} (e : Expr OO₁ Γ' (.sum a b)) (l : Comp OO₁ I' (a :: Γ') c) (r : Comp OO₁ I' (b :: Γ') c) :
    CC (.caseSum e l r) = .caseSum (CE e) (CC l) (CC r) := rfl
private theorem castC_sample {Γ'} (s : I'.smp.Samp) (e : Expr OO₁ Γ' (I'.smp.sDom s)) : CC (.sample s e : Comp OO₁ I' Γ' _) = .sample s (CE e) := rfl
private theorem castC_query {Γ'} (g : I'.Tag) (e : Expr OO₁ Γ' (I'.dom g)) : CC (.query g e : Comp OO₁ I' Γ' _) = .query g (CE e) := rfl
end CastCBase

private theorem castE_v0 {a Γ'} : CE (Expr.v0 (O := OO₁) : Expr OO₁ (a :: Γ') a) = Expr.v0 := rfl
private theorem castE_v1 {a b Γ'} : CE (Expr.v1 (O := OO₁) : Expr OO₁ (a :: b :: Γ') b) = Expr.v1 := rfl
private theorem castE_v2 {a b c Γ'} : CE (Expr.v2 (O := OO₁) : Expr OO₁ (a :: b :: c :: Γ') c) = Expr.v2 := rfl
private theorem castE_v3 {a b c d Γ'} : CE (Expr.v3 (O := OO₁) : Expr OO₁ (a :: b :: c :: d :: Γ') d) = Expr.v3 := rfl
private theorem castE_v4 {a b c d e Γ'} : CE (Expr.v4 (O := OO₁) : Expr OO₁ (a :: b :: c :: d :: e :: Γ') e) = Expr.v4 := rfl
private theorem castE_v5 {a b c d e f Γ'} : CE (Expr.v5 (O := OO₁) : Expr OO₁ (a :: b :: c :: d :: e :: f :: Γ') f) = Expr.v5 := rfl
private theorem castE_v6 {a b c d e f g Γ'} : CE (Expr.v6 (O := OO₁) : Expr OO₁ (a :: b :: c :: d :: e :: f :: g :: Γ') g) = Expr.v6 := rfl
private theorem castE_v7 {a b c d e f g h Γ'} : CE (Expr.v7 (O := OO₁) : Expr OO₁ (a :: b :: c :: d :: e :: f :: g :: h :: Γ') h) = Expr.v7 := rfl

private theorem castE_orE {Γ'} (a b : Expr OO₁ Γ' .bool) : CE (CryptoGames.SM.orE a b) = CryptoGames.SM.orE (CE a) (CE b) := rfl
private theorem castE_otherE {Γ'} (a : Expr OO₁ Γ' .bool) : CE (CryptoGames.SM.otherE a) = CryptoGames.SM.otherE (CE a) := rfl
private theorem castE_isSomeE {t : Ty S₀} {Γ'} (a : Expr OO₁ Γ' (.opt t)) : CE (CryptoGames.SM.isSomeE a) = CryptoGames.SM.isSomeE (CE a) := rfl
private theorem castE_boolEq {Γ'} (a b : Expr OO₁ Γ' .bool) : CE (CryptoGames.SM.boolEq a b) = CryptoGames.SM.boolEq (CE a) (CE b) := rfl
private theorem castE_pGet {t : Ty S₀} {Γ'} (a : Expr OO₁ Γ' (.prod t t)) (p : Expr OO₁ Γ' .bool) : CE (CryptoGames.SM.pGet a p) = CryptoGames.SM.pGet (CE a) (CE p) := rfl
private theorem castE_sendsInE {Γ'} (p : Expr OO₁ Γ' .bool) (t : Expr OO₁ Γ' .nat) : CE (CryptoGames.SM.sendsInE p t) = CryptoGames.SM.sendsInE (CE p) (CE t) := rfl
private theorem castE_posEpoch {Γ'} (pos : Expr OO₁ Γ' CryptoGames.SM.posTy) : CE (CryptoGames.SM.posEpoch pos) = CryptoGames.SM.posEpoch (CE pos) := rfl
private theorem castE_posIdx {Γ'} (pos : Expr OO₁ Γ' CryptoGames.SM.posTy) : CE (CryptoGames.SM.posIdx pos) = CryptoGames.SM.posIdx (CE pos) := rfl
private theorem castE_optNatLit {Γ'} (o : Option ℕ) : CE (optNatLit (O' := OO₁) (Γ' := Γ') o) = optNatLit (O' := OO₂) (Γ' := Γ') o := by cases o <;> rfl
private theorem castE_cEpMgmtE {vpT : Ty S₀} {Γ'} (Δ qep : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) (p bad : Expr OO₁ Γ' .bool) :
    CE (cEpMgmtE Δ qep g p bad) = cEpMgmtE Δ qep (CE g) (CE p) (CE bad) := rfl
private theorem castE_leakDoomE {vpT : Ty S₀} {Γ'} (L : ℕ) (π : Policy) (g g' : Expr OO₁ Γ' (cGsTy vpT)) :
    CE (leakDoomE L π g g') = leakDoomE L π (CE g) (CE g') := by rcases π with ⟨a, tL, tS⟩; cases a <;> cases tL <;> rfl
private theorem castE_corrDoomE {vpT : Ty S₀} {Γ'} (π : Policy) (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) :
    CE (corrDoomE π g p) = corrDoomE π (CE g) (CE p) := by rcases π with ⟨a, tL, tS⟩; cases a <;> cases tL <;> rfl
private theorem castE_cRecordE {vpT : Ty S₀} {Γ'} (L Δ : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool)
    (st : Expr OO₁ Γ' vpT) (recE : Expr OO₁ Γ' cRecTy) (isCh : Expr OO₁ Γ' .bool) :
    CE (cRecordE L Δ g p st recE isCh) = cRecordE L Δ (CE g) (CE p) (CE st) (CE recE) (CE isCh) := rfl
private theorem castE_cSafeChE {vpT : Ty S₀} {Γ'} (Δ : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) : CE (cSafeChE Δ g p) = cSafeChE Δ (CE g) (CE p) := rfl
private theorem castE_cSafeInjE {vpT : Ty S₀} {Γ'} (Δ : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) : CE (cSafeInjE Δ g) = cSafeInjE Δ (CE g) := rfl
private theorem castE_cInTransitE {vpT : Ty S₀} {Γ'} (L : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) (c : Expr OO₁ Γ' HcT) :
    CE (cInTransitE L g p c) = cInTransitE L (CE g) (CE p) (CE c) := rfl
private theorem castE_cMustBeCorrectE {vpT : Ty S₀} {Γ'} (L maxSkip : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) (r : Expr OO₁ Γ' cRecTy) :
    CE (cMustBeCorrectE L maxSkip g p r) = cMustBeCorrectE L maxSkip (CE g) (CE p) (CE r) := rfl
private theorem castE_cChallContainsE {vpT : Ty S₀} {Γ'} (L : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) (pos : Expr OO₁ Γ' CryptoGames.SM.posTy) :
    CE (cChallContainsE L g pos) = cChallContainsE L (CE g) (CE pos) := rfl
private theorem castE_cCompContainsE {vpT : Ty S₀} {Γ'} (L : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) (pos : Expr OO₁ Γ' CryptoGames.SM.posTy) :
    CE (cCompContainsE L g pos) = cCompContainsE L (CE g) (CE pos) := rfl
private theorem castE_cTrivialE {vpT : Ty S₀} {Γ'} (L Δ : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) (pos : Expr OO₁ Γ' CryptoGames.SM.posTy) :
    CE (cTrivialE L Δ g pos) = cTrivialE L Δ (CE g) (CE pos) := rfl
private theorem castE_cTrivialB1E {vpT : Ty S₀} {Γ'} (L tStar : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) (pos : Expr OO₁ Γ' CryptoGames.SM.posTy) :
    CE (cTrivialB1E L tStar g pos) = cTrivialB1E L tStar (CE g) (CE pos) := rfl
private theorem castE_hdrEqE {Γ'} (a b : Expr OO₁ Γ' HcT) : CE (hdrEqE a b) = hdrEqE (CE a) (CE b) := rfl
private theorem castE_cAcceptE {vpT : Ty S₀} {Γ'} (L : ℕ) (s : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool)
    (new : Expr OO₁ Γ' vpT) (pos : Expr OO₁ Γ' CryptoGames.SM.posTy) : CE (cAcceptE L s p new pos) = cAcceptE L (CE s) (CE p) (CE new) (CE pos) := rfl
private theorem castE_cCorrAllowedE {vpT : Ty S₀} {Γ'} (L : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) : CE (cCorrAllowedE L g p) = cCorrAllowedE L (CE g) (CE p) := rfl
private theorem castE_cCorrAllowedPaperE {vpT : Ty S₀} {Γ'} (L : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) : CE (cCorrAllowedPaperE L g p) = cCorrAllowedPaperE L (CE g) (CE p) := rfl
private theorem castE_cAfterCorrE {vpT : Ty S₀} {Γ'} (L : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) : CE (cAfterCorrE L g p) = cAfterCorrE L (CE g) (CE p) := rfl
private theorem castE_cAfterCorrShiftedE {vpT : Ty S₀} {Γ'} (L l : ℕ) (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) : CE (cAfterCorrShiftedE L l g p) = cAfterCorrShiftedE L l (CE g) (CE p) := rfl
private theorem castE_cAuthOKE {vpT : Ty S₀} {Γ'} (L Δ : ℕ) (tL : Expr OO₁ Γ' (.opt .nat)) (tS : Expr OO₁ Γ' .nat) (g : Expr OO₁ Γ' (cGsTy vpT)) :
    CE (cAuthOKE L Δ tL tS g) = cAuthOKE L Δ (CE tL) (CE tS) (CE g) := rfl
private theorem castE_authOutE {vpT hsT : Ty S₀} {Γ'} (L Δ : ℕ) (π : Policy) (es : Expr OO₁ Γ' (esTy vpT hsT)) :
    CE (authOutE L Δ π es) = authOutE L Δ π (CE es) := by rcases π with ⟨a, tL, tS⟩; cases a <;> cases tL <;> rfl
private theorem castE_privValidE {vpT hsT : Ty S₀} {Γ'} (L Δ : ℕ) (π : Policy) (es : Expr OO₁ Γ' (esTy vpT hsT)) :
    CE (privValidE L Δ π es) = privValidE L Δ π (CE es) := by rcases π with ⟨a, tL, tS⟩; cases a <;> cases tL <;> rfl
private theorem castE_privValidUniE {Γ'} (L Δ t : ℕ) (es : Expr OO₁ Γ' (fsEsTy KC Γ CCoins T I KR RSt K SS RS M E)) :
    CE (privValidUniE L Δ t es) = privValidUniE L Δ t (CE es) := rfl
private theorem castE_esAbort {vpT hsT : Ty S₀} {Γ'} (e : Expr OO₁ Γ' (esTy vpT hsT)) : CE (esAbort e) = esAbort (CE e) := rfl
private theorem castE_esG {vpT hsT : Ty S₀} {Γ'} (e : Expr OO₁ Γ' (esTy vpT hsT)) : CE (esG e) = esG (CE e) := rfl
private theorem castE_esH {vpT hsT : Ty S₀} {Γ'} (e : Expr OO₁ Γ' (esTy vpT hsT)) : CE (esH e) = esH (CE e) := rfl
private theorem castE_esMk {vpT hsT : Ty S₀} {Γ'} (g : Expr OO₁ Γ' (cGsTy vpT)) (h : Expr OO₁ Γ' hsT) (ab : Expr OO₁ Γ' .bool) :
    CE (esMk g h ab) = esMk (CE g) (CE h) (CE ab) := rfl
private theorem castE_esSetAbort {vpT hsT : Ty S₀} {Γ'} (e : Expr OO₁ Γ' (esTy vpT hsT)) (ab : Expr OO₁ Γ' .bool) : CE (esSetAbort e ab) = esSetAbort (CE e) (CE ab) := rfl
private theorem castE_esSetG {vpT hsT : Ty S₀} {Γ'} (e : Expr OO₁ Γ' (esTy vpT hsT)) (g : Expr OO₁ Γ' (cGsTy vpT)) : CE (esSetG e g) = esSetG (CE e) (CE g) := rfl
private theorem castE_esSetH {vpT hsT : Ty S₀} {Γ'} (e : Expr OO₁ Γ' (esTy vpT hsT)) (h : Expr OO₁ Γ' hsT) : CE (esSetH e h) = esSetH (CE e) (CE h) := rfl
private theorem castE_cGsWin {vpT : Ty S₀} {Γ'} (g : Expr OO₁ Γ' (cGsTy vpT)) : CE (cGsWin g) = cGsWin (CE g) := rfl
private theorem castE_cGsB {vpT : Ty S₀} {Γ'} (g : Expr OO₁ Γ' (cGsTy vpT)) : CE (cGsB g) = cGsB (CE g) := rfl
private theorem castE_cGsSt {vpT : Ty S₀} {Γ'} (g : Expr OO₁ Γ' (cGsTy vpT)) : CE (cGsSt g) = cGsSt (CE g) := rfl
private theorem castE_cGsEpoch {vpT : Ty S₀} {Γ'} (g : Expr OO₁ Γ' (cGsTy vpT)) : CE (cGsEpoch g) = cGsEpoch (CE g) := rfl
private theorem castE_cGsIdx {vpT : Ty S₀} {Γ'} (g : Expr OO₁ Γ' (cGsTy vpT)) : CE (cGsIdx g) = cGsIdx (CE g) := rfl
private theorem castE_cGsSetWin {vpT : Ty S₀} {Γ'} (g : Expr OO₁ Γ' (cGsTy vpT)) (w : Expr OO₁ Γ' .bool) : CE (cGsSetWin g w) = cGsSetWin (CE g) (CE w) := rfl
private theorem castE_cGsSetStP {vpT : Ty S₀} {Γ'} (g : Expr OO₁ Γ' (cGsTy vpT)) (p : Expr OO₁ Γ' .bool) (st : Expr OO₁ Γ' vpT) :
    CE (cGsSetStP g p st) = cGsSetStP (CE g) (CE p) (CE st) := rfl
private theorem castE_cRecPos {Γ'} (r : Expr OO₁ Γ' cRecTy) : CE (cRecPos r) = cRecPos (CE r) := rfl
private theorem castE_cRecMsg {Γ'} (r : Expr OO₁ Γ' cRecTy) : CE (cRecMsg r) = cRecMsg (CE r) := rfl
private theorem castE_vpId {γvT svT ssvT vrT : Ty S₀} {Γ'} (s : Expr OO₁ Γ' (VpT γvT svT ssvT vrT)) : CE (vpId s) = vpId (CE s) := rfl
private theorem castE_vpTcurNat {γvT svT ssvT vrT : Ty S₀} {Γ'} (s : Expr OO₁ Γ' (VpT γvT svT ssvT vrT)) : CE (vpTcurNat s) = vpTcurNat (CE s) := rfl
private theorem castE_vpTcur {γvT svT ssvT vrT : Ty S₀} {Γ'} (s : Expr OO₁ Γ' (VpT γvT svT ssvT vrT)) : CE (vpTcur s) = vpTcur (CE s) := rfl
private theorem castE_vpΓ {γvT svT ssvT vrT : Ty S₀} {Γ'} (s : Expr OO₁ Γ' (VpT γvT svT ssvT vrT)) : CE (vpΓ s) = vpΓ (CE s) := rfl
private theorem castE_vpRoot {γvT svT ssvT vrT : Ty S₀} {Γ'} (s : Expr OO₁ Γ' (VpT γvT svT ssvT vrT)) : CE (vpRoot s) = vpRoot (CE s) := rfl
private theorem castE_vpVS {γvT svT ssvT vrT : Ty S₀} {Γ'} (s : Expr OO₁ Γ' (VpT γvT svT ssvT vrT)) : CE (vpVS s) = vpVS (CE s) := rfl
private theorem castE_vpVR {γvT svT ssvT vrT : Ty S₀} {Γ'} (s : Expr OO₁ Γ' (VpT γvT svT ssvT vrT)) : CE (vpVR s) = vpVR (CE s) := rfl
private theorem castE_vpMk {γvT svT ssvT vrT : Ty S₀} {Γ'} (idE : Expr OO₁ Γ' .bool) (σE : Expr OO₁ Γ' svT)
    (vsE : Expr OO₁ Γ' (.opt ssvT)) (vrE : Expr OO₁ Γ' vrT) (γE : Expr OO₁ Γ' γvT)
    (tcE : Expr OO₁ Γ' (.opt (.base .t))) (tcnE : Expr OO₁ Γ' .nat) :
    CE (vpMk idE σE vsE vrE γE tcE tcnE) = vpMk (CE idE) (CE σE) (CE vsE) (CE vrE) (CE γE) (CE tcE) (CE tcnE) := rfl
private theorem castE_vpSetVS {γvT svT ssvT vrT : Ty S₀} {Γ'} (s : Expr OO₁ Γ' (VpT γvT svT ssvT vrT)) (vsE : Expr OO₁ Γ' (.opt ssvT)) :
    CE (vpSetVS s vsE) = vpSetVS (CE s) (CE vsE) := rfl
private theorem castE_vpSetVR {γvT svT ssvT vrT : Ty S₀} {Γ'} (s : Expr OO₁ Γ' (VpT γvT svT ssvT vrT)) (vrE : Expr OO₁ Γ' vrT) :
    CE (vpSetVR s vrE) = vpSetVR (CE s) (CE vrE) := rfl

local macro "simp_cast" : tactic => `(tactic| simp only [
  castC_ret, castC_bind, castC_ite, castC_caseOpt, castC_caseSum, castC_sample, castC_query,
  castE_var, castE_unit, castE_bool, castE_nat, castE_add, castE_sub, castE_lt, castE_eqN,
  castE_not, castE_and, castE_ite, castE_pair, castE_fst, castE_snd, castE_inl, castE_inr,
  castE_none, castE_some, castE_caseOpt, castE_letE, castE_op, castE_tconst, castE_tget, castE_tset,
  castE_v0, castE_v1, castE_v2, castE_v3, castE_v4, castE_v5, castE_v6, castE_v7,
  castE_orE, castE_otherE, castE_isSomeE, castE_boolEq, castE_pGet, castE_sendsInE,
  castE_posEpoch, castE_posIdx, castE_optNatLit,
  castE_cEpMgmtE, castE_leakDoomE, castE_corrDoomE, castE_cRecordE, castE_cSafeChE, castE_cSafeInjE,
  castE_cInTransitE, castE_cMustBeCorrectE, castE_cChallContainsE, castE_cCompContainsE,
  castE_cTrivialE, castE_cTrivialB1E, castE_hdrEqE, castE_cAcceptE,
  castE_cCorrAllowedE, castE_cCorrAllowedPaperE, castE_cAfterCorrE, castE_cAfterCorrShiftedE,
  castE_cAuthOKE, castE_authOutE, castE_privValidE, castE_privValidUniE,
  castE_esAbort, castE_esG, castE_esH, castE_esMk, castE_esSetAbort, castE_esSetG, castE_esSetH,
  castE_cGsWin, castE_cGsB, castE_cGsSt, castE_cGsEpoch, castE_cGsIdx, castE_cGsSetWin,
  castE_cGsSetStP, castE_cRecPos, castE_cRecMsg,
  castE_vpId, castE_vpTcurNat, castE_vpTcur, castE_vpΓ, castE_vpRoot, castE_vpVS, castE_vpVR,
  castE_vpMk, castE_vpSetVS, castE_vpSetVR])

variable {fs₁ fs₂}

private def castHooksC {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S₀ (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT}
    (hk₁ : HooksC OO₁ I' γvT svT ssvT rsvT hsT) (hk₂ : HooksC OO₂ I' γvT svT ssvT rsvT hsT) : Prop :=
  (∀ {Γ'} e1 e2 e3 e4 e5 e6 e7, CC (hk₁.startSend (Γ' := Γ') e1 e2 e3 e4 e5 e6 e7) = hk₂.startSend (CE e1) (CE e2) (CE e3) (CE e4) (CE e5) (CE e6) (CE e7)) ∧
  (∀ {Γ'} e1 e2 e3 e4 e5 e6 e7, CC (hk₁.startRecv (Γ' := Γ') e1 e2 e3 e4 e5 e6 e7) = hk₂.startRecv (CE e1) (CE e2) (CE e3) (CE e4) (CE e5) (CE e6) (CE e7)) ∧
  (∀ {Γ'} e1 e2 e3 e4 e5 e6 e7 e8, CC (hk₁.fsSend (Γ' := Γ') e1 e2 e3 e4 e5 e6 e7 e8) = hk₂.fsSend (CE e1) (CE e2) (CE e3) (CE e4) (CE e5) (CE e6) (CE e7) (CE e8)) ∧
  (∀ {Γ'} e1 e2 e3 e4 e5 e6 e7 e8, CC (hk₁.fsRecv (Γ' := Γ') e1 e2 e3 e4 e5 e6 e7 e8) = hk₂.fsRecv (CE e1) (CE e2) (CE e3) (CE e4) (CE e5) (CE e6) (CE e7) (CE e8)) ∧
  (∀ {Γ'} e1 e2 e3 e4 e5, CC (hk₁.commit (Γ' := Γ') e1 e2 e3 e4 e5) = hk₂.commit (CE e1) (CE e2) (CE e3) (CE e4) (CE e5)) ∧
  (∀ {Γ'} e1 e2 e3 e4, CC (hk₁.reveal (Γ' := Γ') e1 e2 e3 e4) = hk₂.reveal (CE e1) (CE e2) (CE e3) (CE e4))

private def castConfigEC (cfg₁ : ConfigEC OO₁) (cfg₂ : ConfigEC OO₂) : Prop :=
  cfg₁.deliverWin = cfg₂.deliverWin ∧
  (∀ {Γ'} e, CE (cfg₁.injectFullE (Γ' := Γ') e) = cfg₂.injectFullE (CE e)) ∧
  (∀ {Γ'} e, CE (cfg₁.challOKE (Γ' := Γ') e) = cfg₂.challOKE (CE e)) ∧
  (∀ {Γ'} e1 e2 e3 e4, CE (cfg₁.challMsgE (Γ' := Γ') e1 e2 e3 e4) = cfg₂.challMsgE (CE e1) (CE e2) (CE e3) (CE e4))

section EngineCombs
variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
  {I' : Iface (ckaSig KC Γ CCoins T I KR RSt K SS RS M E) (unifSpec + TSpec)}
  {γvT svT ssvT rsvT hsT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {hk₁ : HooksC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fs₁.initSender fs₁.initReceiver fs₁.send fs₁.receive eqT eqI eqM eqE lam defaultE)
    I' γvT svT ssvT rsvT hsT}
  {hk₂ : HooksC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fs₂.initSender fs₂.initReceiver fs₂.send fs₂.receive eqT eqI eqM eqE lam defaultE)
    I' γvT svT ssvT rsvT hsT}
  {cfg₁ : ConfigEC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fs₁.initSender fs₁.initReceiver fs₁.send fs₁.receive eqT eqI eqM eqE lam defaultE)}
  {cfg₂ : ConfigEC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fs₂.initSender fs₂.initReceiver fs₂.send fs₂.receive eqT eqI eqM eqE lam defaultE)}

private theorem castC_vSendStep1C (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) {Γ'} (h ctx p s r) :
    CC (vSendStep1C hk₁ (Γ' := Γ') h ctx p s r) = vSendStep1C hk₂ (CE h) (CE ctx) (CE p) (CE s) (CE r) := by
  dsimp only [vSendStep1C]; simp_cast; rw [hhk.1]; simp_cast

private theorem castC_vSendC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) {Γ'} (h ctx p s m pair r) :
    CC (vSendC hk₁ (Γ' := Γ') h ctx p s m pair r) = vSendC hk₂ (CE h) (CE ctx) (CE p) (CE s) (CE m) (CE pair) (CE r) := by
  dsimp only [vSendC]; simp_cast; rw [castC_vSendStep1C hhk]; simp_cast; rw [hhk.2.2.1]; simp_cast

private theorem castC_vRecvStep1C (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) {Γ'} (h ctx p s c) :
    CC (vRecvStep1C hk₁ (Γ' := Γ') h ctx p s c) = vRecvStep1C hk₂ (CE h) (CE ctx) (CE p) (CE s) (CE c) := by
  dsimp only [vRecvStep1C]; simp_cast; rw [hhk.2.1]; simp_cast

private theorem castC_vRecvC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) {Γ'} (h ctx p s c rec_) :
    CC (vRecvC hk₁ (Γ' := Γ') h ctx p s c rec_) = vRecvC hk₂ (CE h) (CE ctx) (CE p) (CE s) (CE c) (CE rec_) := by
  dsimp only [vRecvC]; simp_cast; rw [castC_vRecvStep1C hhk]; simp_cast; rw [hhk.2.2.2.1]; simp_cast

private theorem castC_commitEC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) (L : ℕ) {Γ'} (es s p old new pos) :
    CC (commitEC hk₁ L (Γ' := Γ') es s p old new pos) = commitEC hk₂ L (CE es) (CE s) (CE p) (CE old) (CE new) (CE pos) := by
  dsimp only [commitEC]; simp_cast; rw [hhk.2.2.2.2.1]; simp_cast

private theorem castC_transmitEC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) (L Δ qep : ℕ) (π : Policy) {Γ'} (es arg) :
    CC (transmitEC hk₁ L Δ qep π (Γ' := Γ') es arg) = transmitEC hk₂ L Δ qep π (CE es) (CE arg) := by
  dsimp only [transmitEC]; simp_cast; simp only [castC_vSendC hhk]; simp_cast

private theorem castC_challEC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L Δ qep : ℕ) (π : Policy) {Γ'} (es arg) :
    CC (challEC hk₁ L Δ qep cfg₁ π (Γ' := Γ') es arg) = challEC hk₂ L Δ qep cfg₂ π (CE es) (CE arg) := by
  dsimp only [challEC]; simp_cast; simp only [hcfg.2.2.1, hcfg.2.2.2, castC_vSendC hhk]; simp_cast

private theorem castC_deliverEC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L maxSkip : ℕ) {Γ'} (es arg) :
    CC (deliverEC hk₁ L maxSkip cfg₁ (Γ' := Γ') es arg) = deliverEC hk₂ L maxSkip cfg₂ (CE es) (CE arg) := by
  dsimp only [deliverEC]; simp_cast; simp only [castC_vRecvC hhk, castC_commitEC hhk, hcfg.1]; simp_cast

private theorem castC_injectEC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L Δ qep : ℕ) {Γ'} (es arg) :
    CC (injectEC hk₁ L Δ qep cfg₁ (Γ' := Γ') es arg) = injectEC hk₂ L Δ qep cfg₂ (CE es) (CE arg) := by
  dsimp only [injectEC]; simp_cast; simp only [castC_vRecvC hhk, castC_commitEC hhk, hcfg.2.1]; simp_cast

private theorem castC_injectECB1 (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L qep tStar : ℕ) {Γ'} (es arg) :
    CC (injectECB1 hk₁ L qep tStar cfg₁ (Γ' := Γ') es arg) = injectECB1 hk₂ L qep tStar cfg₂ (CE es) (CE arg) := by
  dsimp only [injectECB1]; simp_cast; simp only [castC_vRecvC hhk, castC_commitEC hhk, hcfg.2.1]; simp_cast

private theorem castC_corrEC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) (L : ℕ) (π : Policy) {Γ'} (es p) :
    CC (corrEC hk₁ L π (Γ' := Γ') es p) = corrEC hk₂ L π (CE es) (CE p) := by
  dsimp only [corrEC]; simp_cast; simp only [hhk.2.2.2.2.2]; simp_cast

private theorem castC_corrECPaper (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) (L : ℕ) (π : Policy) {Γ'} (es p) :
    CC (corrECPaper hk₁ L π (Γ' := Γ') es p) = corrECPaper hk₂ L π (CE es) (CE p) := by
  dsimp only [corrECPaper]; simp_cast; simp only [hhk.2.2.2.2.2]; simp_cast

private theorem castC_corrECShiftedPaper (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) (L l : ℕ) (π : Policy) {Γ'} (es p) :
    CC (corrECShiftedPaper hk₁ L l π (Γ' := Γ') es p) = corrECShiftedPaper hk₂ L l π (CE es) (CE p) := by
  dsimp only [corrECShiftedPaper]; simp_cast; simp only [hhk.2.2.2.2.2]; simp_cast

private theorem castC_deliverForgeEC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L Δ qep : ℕ) {Γ'} (es arg) :
    CC (deliverForgeEC hk₁ L Δ qep cfg₁ (Γ' := Γ') es arg) = deliverForgeEC hk₂ L Δ qep cfg₂ (CE es) (CE arg) := by
  dsimp only [deliverForgeEC]; simp_cast; simp only [castC_vRecvC hhk, castC_commitEC hhk, hcfg.2.1]; simp_cast

private theorem castC_deliverForgeECB1 (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L qep tStar : ℕ) {Γ'} (es arg) :
    CC (deliverForgeECB1 hk₁ L qep tStar cfg₁ (Γ' := Γ') es arg) = deliverForgeECB1 hk₂ L qep tStar cfg₂ (CE es) (CE arg) := by
  dsimp only [deliverForgeECB1]; simp_cast; simp only [castC_vRecvC hhk, castC_commitEC hhk, hcfg.2.1]; simp_cast

private theorem castC_implEC (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L Δ qep maxSkip : ℕ) (π : Policy) {Γ'} (es q) :
    CC (implEC hk₁ L Δ qep maxSkip cfg₁ π (Γ' := Γ') es q) = implEC hk₂ L Δ qep maxSkip cfg₂ π (CE es) (CE q) := by
  dsimp only [implEC]; simp_cast
  simp only [castC_transmitEC hhk, castC_challEC hhk hcfg, castC_deliverEC hhk hcfg, castC_injectEC hhk hcfg, castC_corrEC hhk]; simp_cast

private theorem castC_implECDFPaper (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂) (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂)
    (L Δ qep maxSkip : ℕ) (π : Policy) {Γ'} (es q) :
    CC (implECDFPaper hk₁ L Δ qep maxSkip cfg₁ π (Γ' := Γ') es q) = implECDFPaper hk₂ L Δ qep maxSkip cfg₂ π (CE es) (CE q) := by
  dsimp only [implECDFPaper, implECPaper]; simp_cast
  simp only [castC_transmitEC hhk, castC_challEC hhk hcfg, castC_deliverEC hhk hcfg, castC_injectEC hhk hcfg, castC_corrECPaper hhk, castC_deliverForgeEC hhk hcfg]; simp_cast

private theorem castC_implECDFShiftedPaperGen (b1 : Bool) (hhk : castHooksC (fs₁ := fs₁) (fs₂ := fs₂) hk₁ hk₂)
    (hcfg : castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) cfg₁ cfg₂) (L l Δ qep maxSkip tStar : ℕ) (π : Policy) {Γ'} (es q) :
    CC (implECDFShiftedPaperGen b1 hk₁ L l Δ qep maxSkip tStar cfg₁ π (Γ' := Γ') es q) =
      implECDFShiftedPaperGen b1 hk₂ L l Δ qep maxSkip tStar cfg₂ π (CE es) (CE q) := by
  cases b1 <;> {
    dsimp only [implECDFShiftedPaperGen, implECShiftedPaperGen, injectECGen, deliverForgeECGen]
    simp only [Bool.false_eq_true, ↓reduceIte]; simp_cast
    simp only [castC_transmitEC hhk, castC_challEC hhk hcfg, castC_deliverEC hhk hcfg,
      castC_injectEC hhk hcfg, castC_injectECB1 hhk hcfg, castC_corrECShiftedPaper hhk,
      castC_deliverForgeEC hhk hcfg, castC_deliverForgeECB1 hhk hcfg]; simp_cast }
end EngineCombs

private theorem castConfigEC_modeCfgEC (mo : Mode) :
    castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) (modeCfgEC OO₁ mo) (modeCfgEC OO₂ mo) := by
  rcases mo with ⟨a, _, _⟩; cases a <;> exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩

private theorem castConfigEC_bucketAuthCfgEC (Δcka : ℕ) (tL : Option ℕ) :
    castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) (bucketAuthCfgEC Δcka tL : ConfigEC OO₁) (bucketAuthCfgEC Δcka tL : ConfigEC OO₂) := by
  cases tL <;> exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩

private theorem castConfigEC_bucketParPaperAuthCfgEC (Δbucket : ℕ) (tL : Option ℕ) (par : Bool) :
    castConfigEC (fs₁ := fs₁) (fs₂ := fs₂) (bucketParPaperAuthCfgEC Δbucket tL par : ConfigEC OO₁) (bucketParPaperAuthCfgEC Δbucket tL par : ConfigEC OO₂) := by
  cases tL <;> exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩

local macro "hooks_rfl" : tactic =>
  `(tactic| exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩)

private theorem castHooksC_hooksCKAC (B Δcka : ℕ) (mo : Mode) :
    castHooksC (fs₁ := fs₁) (fs₂ := fs₂) (hooksCKAC B Δcka mo : HooksC OO₁ II_cka _ _ _ _ _) (hooksCKAC B Δcka mo : HooksC OO₂ II_cka _ _ _ _ _) := by hooks_rfl
private theorem castHooksC_hooksCKABucketC (B Δcka : ℕ) (tL : Option ℕ) :
    castHooksC (fs₁ := fs₁) (fs₂ := fs₂) (hooksCKABucketC B Δcka tL : HooksC OO₁ II_cka _ _ _ _ _) (hooksCKABucketC B Δcka tL : HooksC OO₂ II_cka _ _ _ _ _) := by cases tL <;> hooks_rfl
private theorem castHooksC_hooksCKAUC (B Δcka : ℕ) (mo : Mode) :
    castHooksC (fs₁ := fs₁) (fs₂ := fs₂) (hooksCKAUC B Δcka mo : HooksC OO₁ II_cka _ _ _ _ _) (hooksCKAUC B Δcka mo : HooksC OO₂ II_cka _ _ _ _ _) := by hooks_rfl
private theorem castHooksC_hooksPRNGC (B : ℕ) (mo : Mode) :
    castHooksC (fs₁ := fs₁) (fs₂ := fs₂) (hooksPRNGC B mo : HooksC OO₁ II_prng _ _ _ _ _) (hooksPRNGC B mo : HooksC OO₂ II_prng _ _ _ _ _) := by hooks_rfl
private theorem castHooksC_hooksFSC (L B Δcka : ℕ) (mo : Mode) (j : ℕ) :
    castHooksC (fs₁ := fs₁) (fs₂ := fs₂) (hooksFSC L B Δcka mo j : HooksC OO₁ II_fs _ _ _ _ _) (hooksFSC L B Δcka mo j : HooksC OO₂ II_fs _ _ _ _ _) := by hooks_rfl
private theorem castHooksC_hooksPRNGBucketAuthMainC (L B Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    castHooksC (fs₁ := fs₁) (fs₂ := fs₂)
      (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksPRNGBucketAuthMainC L B Δcka qep tL t : HooksC OO₁ II_prng _ _ _ _ _)
      (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksPRNGBucketAuthMainC L B Δcka qep tL t : HooksC OO₂ II_prng _ _ _ _ _) := by cases tL <;> hooks_rfl
private theorem castHooksC_hooksPRNGBucketAuthForgedHdrC (L B Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    castHooksC (fs₁ := fs₁) (fs₂ := fs₂)
      (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksPRNGBucketAuthForgedHdrC L B Δcka qep tL t : HooksC OO₁ II_prng _ _ _ _ _)
      (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksPRNGBucketAuthForgedHdrC L B Δcka qep tL t : HooksC OO₂ II_prng _ _ _ _ _) := by cases tL <;> hooks_rfl
private theorem castHooksC_hooksCKAShiftedC (B l tStar : ℕ) :
    castHooksC (fs₁ := fs₁) (fs₂ := fs₂) (hooksCKAShiftedC B l tStar : HooksC OO₁ II_cka _ _ _ _ _) (hooksCKAShiftedC B l tStar : HooksC OO₂ II_cka _ _ _ _ _) := by hooks_rfl
private theorem castHooksC_hooksCKABucketParPaperC (B Δcka Δbucket : ℕ) (tL : Option ℕ) (par : Bool) :
    castHooksC (fs₁ := fs₁) (fs₂ := fs₂) (hooksCKABucketParPaperC B Δcka Δbucket tL par : HooksC OO₁ II_cka _ _ _ _ _) (hooksCKABucketParPaperC B Δcka Δbucket tL par : HooksC OO₂ II_cka _ _ _ _ _) := by cases tL <;> hooks_rfl
private theorem castC_prngBucketStartSendC (L Δbucket : ℕ) (tL : Option ℕ) (par : Bool) (t0 : ℕ) {Γ'} (hE ctxE pE tE γE σvE rE) :
    CC (prngBucketStartSendC L Δbucket tL par t0 (Γ' := Γ') hE ctxE pE tE γE σvE rE : Comp OO₁ II_prng _ _) =
      (prngBucketStartSendC L Δbucket tL par t0 (CE hE) (CE ctxE) (CE pE) (CE tE) (CE γE) (CE σvE) (CE rE) : Comp OO₂ II_prng _ _) := by cases tL <;> rfl
private theorem castC_prngBucketStartRecvSplitC (L Δbucket qep : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) {Γ'} (hE ctxE pE tE γE σvE tnE) :
    CC (prngBucketStartRecvSplitC L Δbucket qep tL par gMain t0 (Γ' := Γ') hE ctxE pE tE γE σvE tnE : Comp OO₁ II_prng _ _) =
      (prngBucketStartRecvSplitC L Δbucket qep tL par gMain t0 (CE hE) (CE ctxE) (CE pE) (CE tE) (CE γE) (CE σvE) (CE tnE) : Comp OO₂ II_prng _ _) := by cases gMain <;> cases tL <;> rfl
private theorem castC_prngBucketRevealSplitC (tL : Option ℕ) (par gMain : Bool) {Γ'} (hE ctxE pE vpE) :
    CC (prngBucketRevealSplitC tL par gMain (Γ' := Γ') hE ctxE pE vpE : Comp OO₁ II_prng _ _) =
      (prngBucketRevealSplitC tL par gMain (CE hE) (CE ctxE) (CE pE) (CE vpE) : Comp OO₂ II_prng _ _) := by cases gMain <;> cases tL <;> rfl
private theorem castHooksC_hooksPRNGBucketSplitPaperC (L B Δbucket qep : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) :
    castHooksC (fs₁ := fs₁) (fs₂ := fs₂) (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0 : HooksC OO₁ II_prng _ _ _ _ _)
      (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0 : HooksC OO₂ II_prng _ _ _ _ _) :=
  ⟨fun a1 a2 a3 a4 a5 a6 a7 => castC_prngBucketStartSendC L Δbucket tL par t0 a1 a2 a3 a4 a5 a6 a7,
   fun a1 a2 a3 a4 a5 a6 a7 => castC_prngBucketStartRecvSplitC L Δbucket qep tL par gMain t0 a1 a2 a3 a4 a5 a6 a7,
   fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
   fun a1 a2 a3 a4 => castC_prngBucketRevealSplitC tL par gMain a1 a2 a3 a4⟩
private theorem castC_initPRNGBucketHybridEStateC (L Δbucket : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) {Γ'} (bE : Expr OO₁ Γ' .bool) :
    CC (initPRNGBucketHybridEStateC L Δbucket tL par t bE : Comp OO₁ II_prng _ _) = (initPRNGBucketHybridEStateC L Δbucket tL par t (CE bE) : Comp OO₂ II_prng _ _) := by cases par <;> cases tL <;> rfl
private theorem castC_ckaRevealC {Γ'} (hE ctxE pE vpE) :
    CC (ckaRevealC (Γ' := Γ') hE ctxE pE vpE : Comp OO₁ II_cka _ _) = (ckaRevealC (CE hE) (CE ctxE) (CE pE) (CE vpE) : Comp OO₂ II_cka _ _) := rfl
private theorem castC_prngBucketAuthRevealC (tL : Option ℕ) {Γ'} (hE ctxE pE vpE) :
    CC (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthRevealC tL (Γ' := Γ') hE ctxE pE vpE : Comp OO₁ II_prng _ _) =
      (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthRevealC tL (CE hE) (CE ctxE) (CE pE) (CE vpE) : Comp OO₂ II_prng _ _) := by cases tL <;> rfl
private theorem castC_prngBucketAuthForgedHdrRevealC (tL : Option ℕ) {Γ'} (hE ctxE pE vpE) :
    CC (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthForgedHdrRevealC tL (Γ' := Γ') hE ctxE pE vpE : Comp OO₁ II_prng _ _) =
      (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthForgedHdrRevealC tL (CE hE) (CE ctxE) (CE pE) (CE vpE) : Comp OO₂ II_prng _ _) := rfl
private theorem castE_isHonestHdrPRNGBucketE_auth {Γ'} (hE hdrE) :
    CE (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.isHonestHdrPRNGBucketE (Γ' := Γ') hE hdrE : Expr OO₁ Γ' .bool) =
      (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.isHonestHdrPRNGBucketE (CE hE) (CE hdrE) : Expr OO₂ Γ' .bool) := rfl
private theorem castE_isHonestHdrPRNGBucketE_df {Γ'} (hE hdrE) :
    CE (isHonestHdrPRNGBucketE (Γ' := Γ') hE hdrE : Expr OO₁ Γ' .bool) = (isHonestHdrPRNGBucketE (CE hE) (CE hdrE) : Expr OO₂ Γ' .bool) := rfl
private theorem castE_prngBucketHsLc {Γ'} (hE) : CE (prngBucketHsLc (O := OO₁) (Γ' := Γ') hE) = prngBucketHsLc (O := OO₂) (CE hE) := rfl

variable (fs₁ fs₂)

private def CastRedEq {ι κ : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S₀ TSpec} {G : OracleSpec.{0, 0} κ} {Cd : GameCodec S₀ G}
    (P₁ : CostedReduction OO₁ I' G Cd .unit .unit .bool .bool) (P₂ : CostedReduction OO₂ I' G Cd .unit .unit .bool .bool) : Prop :=
  ∃ (σ₀ : Ty S₀) (init₁ : Comp OO₁ I' [.unit] (.prod .unit σ₀)) (hdl₁ : Comp OO₁ I' [σ₀, Cd.Q] (.prod Cd.R σ₀)) (fin₁ : Comp OO₁ I' [σ₀, .bool] .bool)
    (init₂ : Comp OO₂ I' [.unit] (.prod .unit σ₀)) (hdl₂ : Comp OO₂ I' [σ₀, Cd.Q] (.prod Cd.R σ₀)) (fin₂ : Comp OO₂ I' [σ₀, .bool] .bool),
    P₁ = ⟨σ₀, init₁, hdl₁, fin₁⟩ ∧ P₂ = ⟨σ₀, init₂, hdl₂, fin₂⟩ ∧ castOpsComp init₁ = init₂ ∧ castOpsComp hdl₁ = hdl₂ ∧ castOpsComp fin₁ = fin₂

private theorem cast_redCKAPrivProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (i : ℕ) :
    CastRedEq fs₁ fs₂ (redCKAPrivProg L B Δcka qep maxSkip tL i : CostedReduction OO₁ II_cka _ _ _ _ _ _)
      (redCKAPrivProg L B Δcka qep maxSkip tL i : CostedReduction OO₂ II_cka _ _ _ _ _ _) := by
  refine ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, ?_, by change CC _ = _; dsimp only [privOutC]; simp_cast⟩
  change CC _ = _; rw [castC_implEC (castHooksC_hooksCKAC B Δcka _) (castConfigEC_modeCfgEC _)]; rfl

private theorem cast_redCKAPrivUProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (i : ℕ) :
    CastRedEq fs₁ fs₂ (redCKAPrivUProg L B Δcka qep maxSkip tL i : CostedReduction OO₁ II_cka _ _ _ _ _ _)
      (redCKAPrivUProg L B Δcka qep maxSkip tL i : CostedReduction OO₂ II_cka _ _ _ _ _ _) := by
  refine ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, ?_, by change CC _ = _; dsimp only [privOutC]; simp_cast⟩
  change CC _ = _; rw [castC_implEC (castHooksC_hooksCKAUC B Δcka _) (castConfigEC_modeCfgEC _)]; rfl

private theorem cast_redPRNGPrivProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (i : ℕ) :
    CastRedEq fs₁ fs₂ (redPRNGPrivProg L B Δcka qep maxSkip tL i : CostedReduction OO₁ II_prng _ _ _ _ _ _)
      (redPRNGPrivProg L B Δcka qep maxSkip tL i : CostedReduction OO₂ II_prng _ _ _ _ _ _) := by
  refine ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, ?_, by change CC _ = _; dsimp only [privOutC]; simp_cast⟩
  change CC _ = _; rw [castC_implEC (castHooksC_hooksPRNGC B _) (castConfigEC_modeCfgEC _)]; rfl

private theorem cast_redFSPrivUniProg (L B Δcka qep maxSkip i : ℕ) :
    CastRedEq fs₁ fs₂ (redFSPrivUniProg L B Δcka qep maxSkip i : CostedReduction OO₁ II_fs _ _ _ _ _ _)
      (redFSPrivUniProg L B Δcka qep maxSkip i : CostedReduction OO₂ II_fs _ _ _ _ _ _) := by
  refine ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, ?_, rfl⟩
  change CC _ = _; dsimp only [implUniEC]; rw [castC_implEC (castHooksC_hooksFSC L B Δcka _ 0) (castConfigEC_modeCfgEC _)]; rfl

private theorem cast_redFSPrivUniCoinProg (L B Δcka qep maxSkip i : ℕ) :
    CastRedEq fs₁ fs₂ (redFSPrivUniCoinProg L B Δcka qep maxSkip i : CostedReduction OO₁ II_fs _ _ _ _ _ _)
      (redFSPrivUniCoinProg L B Δcka qep maxSkip i : CostedReduction OO₂ II_fs _ _ _ _ _ _) := by
  refine ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, ?_, rfl⟩
  change CC _ = _; dsimp only [implUniEC]; rw [castC_implEC (castHooksC_hooksFSC L B Δcka _ 0) (castConfigEC_modeCfgEC _)]; rfl

private theorem cast_redCKAAuthBucketProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) :
    CastRedEq fs₁ fs₂ (redCKAAuthBucketProg L B Δcka qep maxSkip tL : CostedReduction OO₁ II_cka _ _ _ _ _ _)
      (redCKAAuthBucketProg L B Δcka qep maxSkip tL : CostedReduction OO₂ II_cka _ _ _ _ _ _) := by
  refine ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, ?_, by change CC _ = _; simp_cast⟩
  change CC _ = _
  simp_cast
  simp only [
    castC_vSendC (castHooksC_hooksCKABucketC B Δcka tL),
    castC_deliverEC (castHooksC_hooksCKABucketC B Δcka tL) (castConfigEC_bucketAuthCfgEC Δcka tL),
    castC_injectEC (castHooksC_hooksCKABucketC B Δcka tL) (castConfigEC_bucketAuthCfgEC Δcka tL),
    castC_ckaRevealC]
  simp_cast

private theorem cast_redPRNGAuthBucketHybridProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CastRedEq fs₁ fs₂
      (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redPRNGAuthBucketHybridProg L B Δcka qep maxSkip tL t : CostedReduction OO₁ II_prng _ _ _ _ _ _)
      (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redPRNGAuthBucketHybridProg L B Δcka qep maxSkip tL t : CostedReduction OO₂ II_prng _ _ _ _ _ _) := by
  refine ⟨_, _, _, _, _, _, _, rfl, rfl, by cases tL <;> rfl, ?_, by change CC _ = _; simp_cast⟩
  change CC _ = _
  simp_cast
  simp only [
    castC_vSendC (castHooksC_hooksPRNGBucketAuthForgedHdrC L B Δcka qep tL t),
    castC_deliverEC (castHooksC_hooksPRNGBucketAuthForgedHdrC L B Δcka qep tL t) (castConfigEC_bucketAuthCfgEC Δcka tL),
    castC_injectEC (castHooksC_hooksPRNGBucketAuthForgedHdrC L B Δcka qep tL t) (castConfigEC_bucketAuthCfgEC Δcka tL),
    castC_vSendC (castHooksC_hooksPRNGBucketAuthMainC L B Δcka qep tL t),
    castC_deliverEC (castHooksC_hooksPRNGBucketAuthMainC L B Δcka qep tL t) (castConfigEC_bucketAuthCfgEC Δcka tL),
    castC_injectEC (castHooksC_hooksPRNGBucketAuthMainC L B Δcka qep tL t) (castConfigEC_bucketAuthCfgEC Δcka tL),
    castC_prngBucketAuthForgedHdrRevealC, castC_prngBucketAuthRevealC, castE_isHonestHdrPRNGBucketE_auth]
  simp_cast

private theorem cast_redCKAAuthDFPaperProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CastRedEq fs₁ fs₂ (redCKAAuthDFPaperProg L B Δcka qep maxSkip tL t : CostedReduction OO₁ II_cka _ _ _ _ _ _)
      (redCKAAuthDFPaperProg L B Δcka qep maxSkip tL t : CostedReduction OO₂ II_cka _ _ _ _ _ _) := by
  refine ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, ?_, by change CC _ = _; simp_cast⟩
  change CC _ = _; rw [castC_implECDFPaper (castHooksC_hooksCKAC B Δcka _) (castConfigEC_modeCfgEC _)]; rfl

private theorem cast_redCKAAuthDFShiftedPaperGenProg (L B Δcka qep maxSkip l tStarH tStar : ℕ) :
    CastRedEq fs₁ fs₂ (redCKAAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStarH tStar : CostedReduction OO₁ II_cka _ _ _ _ _ _)
      (redCKAAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStarH tStar : CostedReduction OO₂ II_cka _ _ _ _ _ _) := by
  refine ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, ?_, by change CC _ = _; simp_cast⟩
  change CC _ = _; rw [castC_implECDFShiftedPaperGen _ (castHooksC_hooksCKAShiftedC B l tStarH) (castConfigEC_modeCfgEC _)]; rfl

private theorem cast_redPRNGAuthDFPaperProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CastRedEq fs₁ fs₂ (redPRNGAuthDFPaperProg L B Δcka qep maxSkip tL t : CostedReduction OO₁ II_prng _ _ _ _ _ _)
      (redPRNGAuthDFPaperProg L B Δcka qep maxSkip tL t : CostedReduction OO₂ II_prng _ _ _ _ _ _) := by
  refine ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, ?_, by change CC _ = _; simp_cast⟩
  change CC _ = _; rw [castC_implECDFPaper (castHooksC_hooksPRNGC B _) (castConfigEC_modeCfgEC _)]; rfl

private theorem cast_redPRNGAuthDFShiftedPaperGenProg (L B Δcka qep maxSkip l tStar : ℕ) (authH : Bool) :
    CastRedEq fs₁ fs₂ (redPRNGAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStar authH : CostedReduction OO₁ II_prng _ _ _ _ _ _)
      (redPRNGAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStar authH : CostedReduction OO₂ II_prng _ _ _ _ _ _) := by
  refine ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, ?_, by change CC _ = _; simp_cast⟩
  change CC _ = _; rw [castC_implECDFShiftedPaperGen _ (castHooksC_hooksPRNGC B _) (castConfigEC_modeCfgEC _)]; rfl

private theorem cast_redCKAAuthDFPaperBucketProgGen (L B Δcka Δbucket qep maxSkip : ℕ) (tL : Option ℕ) (par : Bool) :
    CastRedEq fs₁ fs₂ (redCKAAuthDFPaperBucketProgGen L B Δcka Δbucket qep maxSkip tL par : CostedReduction OO₁ II_cka _ _ _ _ _ _)
      (redCKAAuthDFPaperBucketProgGen L B Δcka Δbucket qep maxSkip tL par : CostedReduction OO₂ II_cka _ _ _ _ _ _) := by
  refine ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, ?_, by change CC _ = _; simp_cast⟩
  change CC _ = _
  simp_cast
  simp only [
    castC_vSendC (castHooksC_hooksCKABucketParPaperC B Δcka Δbucket tL par),
    castC_deliverEC (castHooksC_hooksCKABucketParPaperC B Δcka Δbucket tL par) (castConfigEC_bucketParPaperAuthCfgEC Δbucket tL par),
    castC_injectEC (castHooksC_hooksCKABucketParPaperC B Δcka Δbucket tL par) (castConfigEC_bucketParPaperAuthCfgEC Δbucket tL par),
    castC_deliverForgeEC (castHooksC_hooksCKABucketParPaperC B Δcka Δbucket tL par) (castConfigEC_bucketParPaperAuthCfgEC Δbucket tL par),
    castC_ckaRevealC]
  simp_cast

private theorem cast_redPRNGAuthDFPaperBucketSplitProgGen (L B Δcka Δbucket qep maxSkip : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) :
    CastRedEq fs₁ fs₂ (redPRNGAuthDFPaperBucketSplitProgGen L B Δcka Δbucket qep maxSkip tL par gMain t0 : CostedReduction OO₁ II_prng _ _ _ _ _ _)
      (redPRNGAuthDFPaperBucketSplitProgGen L B Δcka Δbucket qep maxSkip tL par gMain t0 : CostedReduction OO₂ II_prng _ _ _ _ _ _) := by
  refine ⟨_, _, _, _, _, _, _, rfl, rfl,
    by change CC _ = _; simp_cast; rw [castC_initPRNGBucketHybridEStateC]; simp_cast, ?_,
    by change CC _ = _; simp_cast; simp only [castE_prngBucketHsLc]; simp_cast⟩
  change CC _ = _
  simp_cast
  simp only [
    castC_vSendC (castHooksC_hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0),
    castC_deliverEC (castHooksC_hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0) (castConfigEC_bucketParPaperAuthCfgEC Δbucket tL par),
    castC_injectEC (castHooksC_hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0) (castConfigEC_bucketParPaperAuthCfgEC Δbucket tL par),
    castC_deliverForgeEC (castHooksC_hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0) (castConfigEC_bucketParPaperAuthCfgEC Δbucket tL par),
    castC_prngBucketRevealSplitC, castE_isHonestHdrPRNGBucketE_df]
  simp_cast

end EngineCast

end CastOps

section Group3

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

omit [SampleableType Pt] in
private theorem fig8SplitIn_idsOf_eval (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idA idB : IdentityKey) (lam : Pt) :
    (fig8SplitIn ℓ Pt C Dh encPt encT (idsOf idA idB) lam).eval (.cons () .nil) =
      ((), (idA, idB)) :=
  fig8SplitIn_eval ℓ Pt C Dh encPt encT (idsOf idA idB) lam

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem dynFig8SingleRed_of_ret_init {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction O I G Cd .unit aIn aOut out}
    {e : Expr O [.unit] (.prod aIn R.σ)}
    (hInit : R.init = .ret e)
    {idA idB : IdentityKey} {adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote} :
    (dynFig8SingleRed R).eval adv ((idA, idB), ()) = R.eval adv () := by
  refine mkInitOnlyDynRed_eval R (dynPureAuxInit R.init) R rfl idA idB () ?_ rfl rfl adv
  rw [hInit]
  simp only [dynPureAuxInit, Comp.renameM, Comp.eval, Expr.eval, Expr.v0, Env.get, pure_bind]
  rw [Expr.renameM_eval e (ρ₁ := .cons () .nil)
    (fun ⦃_⦄ v => by cases v with | zero => rfl | succ w => nomatch w)]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem dynFig8SingleRed_dummyRed_eval {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {aIn aOut out : Ty (atomicSig ℓ Pt)}
    {dfltAIn : Expr O [] aIn} {dfltR : Expr O [] Cd.R} {dfltOut : Expr O [] out}
    {idA idB : IdentityKey} {adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote} :
    (dynFig8SingleRed (dummyRed (I := I) (C := Cd) (rIn := .unit) (aOut := aOut)
      dfltAIn dfltR dfltOut)).eval adv ((idA, idB), ()) =
      (dummyRed (I := I) (C := Cd) (rIn := .unit) (aOut := aOut)
        dfltAIn dfltR dfltOut).eval adv () :=
  dynFig8SingleRed_of_ret_init rfl

omit [SampleableType Pt] in
private theorem dynFig8SingleRed_dummyFig8SmRed_eval (ℓ : ℕ) (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (idA idB : IdentityKey) (adv : Unit → _) :
    (dynFig8SingleRed (dummyFig8SmRed (Pt := Pt) ℓ C Dh encPt encT lam I)).eval adv
      ((idA, idB), ()) =
      (dummyFig8SmRed (Pt := Pt) ℓ C Dh encPt encT lam I).eval adv () :=
  dynFig8SingleRed_of_ret_init rfl

omit [SampleableType Pt] in
private theorem dynFig8SingleRed_dummyFig8SmDFRed_eval (ℓ : ℕ) (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (idA idB : IdentityKey) (adv : Unit → _) :
    (dynFig8SingleRed (dummyFig8SmDFRed (Pt := Pt) ℓ C Dh encPt encT lam I)).eval adv
      ((idA, idB), ()) =
      (dummyFig8SmDFRed (Pt := Pt) ℓ C Dh encPt encT lam I).eval adv () :=
  dynFig8SingleRed_of_ret_init rfl

private theorem dynFig8SingleRed_compileSmAtomic_eval (ℓ : ℕ) (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (R) (idA idB : IdentityKey) (adv : Unit → _) :
    (dynFig8SingleRed
      (compileSmAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam R)).eval
        adv ((idA, idB), ()) =
      (compileSmAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam R).eval adv () := by
  unfold compileSmAtomic guardRed
  split_ifs
  · rw [dynFig8SingleRed_compilePureAuxRed]
    exact dynPureAuxRed_eval (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (smToFig8Adapters ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam)
      (smToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam) R idA idB
      (fig8SplitIn_idsOf_eval ℓ C Dh encPt encT idA idB lam) rfl rfl rfl rfl rfl adv
  · exact dynFig8SingleRed_dummyRed_eval

private theorem dynFig8SingleRed_compileSmDFAtomic_eval (ℓ : ℕ) (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (R) (idA idB : IdentityKey) (adv : Unit → _) :
    (dynFig8SingleRed
      (compileSmDFAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam R)).eval
        adv ((idA, idB), ()) =
      (compileSmDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam R).eval adv () := by
  unfold compileSmDFAtomic guardRed
  split_ifs
  · rw [dynFig8SingleRed_compilePureAuxRed]
    exact dynPureAuxRed_eval (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (smDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam)
      (smDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam) R idA idB
      (fig8SplitIn_idsOf_eval ℓ C Dh encPt encT idA idB lam) rfl rfl rfl rfl rfl adv
  · exact dynFig8SingleRed_dummyRed_eval

omit [SampleableType Pt] in
private theorem eval_compileAtomic_of_castRedEq {ℓ : ℕ} {ι κ : Type} {T : OracleSpec ι}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} {B0 : ℕ} (idA idB : IdentityKey)
    {I₁ : Iface (CryptoGames.CKA.ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)) T}
    {I₂ : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ}
    {C₁ : GameCodec _ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (sM : (s : I₁.smp.Samp) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (qM : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt) (I₁.cod g)))
    (adAIn : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.unit] .unit)
    (adQ : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [C₂.Q]
      (mapTy (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt) C₁.Q))
    (adR : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [mapTy (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt) C₁.R, C₂.Q] C₂.R)
    (adAOut : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.bool] .bool)
    (adOut : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.bool] .bool)
    (dfltR : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] C₂.R)
    (dfltOut : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] .bool)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0) I₁ G C₁ .unit .unit .bool .bool)
    (R_id : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0) I₁ G C₁ .unit .unit .bool .bool)
    (hCast : CastRedEq (fsAtomicB C ℓ encT (idsOf idA idB) B0) (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0) R_id R₀)
    (adv : Unit → _) :
    (dynFig8SingleRed (guardRed (ℓ < 10 ^ 6)
      (compilePureAuxRed
        (PureAuxBundle.mk (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt)
          (Computational.Proofs.SessionCostedFig8.Bundles.ckaOpMacro ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0) sM qM)
        ({ splitIn := fig8SplitIn ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam
           adaptAIn := adAIn, adaptQ := adQ, adaptR := adR, adaptAOut := adAOut, adaptOut := adOut } :
          PureAuxAdapters (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt)
            (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂ (.prod IdKey IdKey)
            .unit .unit .bool .bool .unit .unit .bool .bool) R₀)
      .unit dfltR dfltOut)).eval adv ((idA, idB), ()) =
    (guardRed (ℓ < 10 ^ 6)
      (compilePureAuxRed
        (PureAuxBundle.mk (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt)
          (Computational.Proofs.SessionCostedFig8.Bundles.ckaOpMacro ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0) sM qM)
        ({ splitIn := fig8SplitIn ℓ Pt C Dh encPt encT (idsOf idA idB) lam
           adaptAIn := adAIn, adaptQ := adQ, adaptR := adR, adaptAOut := adAOut, adaptOut := adOut } :
          PureAuxAdapters (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt)
            (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂ (.prod IdKey IdKey)
            .unit .unit .bool .bool .unit .unit .bool .bool) R_id)
      .unit dfltR dfltOut).eval adv () := by
  obtain ⟨σ₀, init₁, hdl₁, fin₁, init₂, hdl₂, fin₂, rfl, rfl, hI, hH, hF⟩ := hCast
  let M₀ : PureAuxBundle _ (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ (IdsT ℓ Pt) :=
    PureAuxBundle.mk (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt)
      (Computational.Proofs.SessionCostedFig8.Bundles.ckaOpMacro ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0) sM qM
  let M_id : PureAuxBundle _ (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ (IdsT ℓ Pt) :=
    PureAuxBundle.mk (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt)
      (Computational.Proofs.SessionCostedFig8.Bundles.ckaOpMacro ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0) sM qM
  let A₀ : PureAuxAdapters (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂ (IdsT ℓ Pt)
      .unit .unit .bool .bool .unit .unit .bool .bool :=
    { splitIn := fig8SplitIn ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam
      adaptAIn := adAIn, adaptQ := adQ, adaptR := adR, adaptAOut := adAOut, adaptOut := adOut }
  let A_id : PureAuxAdapters (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂ (IdsT ℓ Pt)
      .unit .unit .bool .bool .unit .unit .bool .bool :=
    { splitIn := fig8SplitIn ℓ Pt C Dh encPt encT (idsOf idA idB) lam
      adaptAIn := adAIn, adaptQ := adQ, adaptR := adR, adaptAOut := adAOut, adaptOut := adOut }
  have hop := ckaOpMacro_idOf_eq (ℓ := ℓ) C Dh encPt encT (idsOf idA idB) (idsOf defaultIdKey defaultIdKey) lam B0
  have hI' : compilePureAuxComp M_id init₁ = compilePureAuxComp M₀ init₂ := by
    rw [← hI]; dsimp only [M_id, M₀, fig8CkaOpsShallow, CryptoGames.CKA.ckaSchemeOps, CryptoGames.CKA.ckaOps]
    exact compilePureAuxComp_castOpsComp _ _ _ sM qM hop init₁
  have hH' : compilePureAuxComp M_id hdl₁ = compilePureAuxComp M₀ hdl₂ := by
    rw [← hH]; dsimp only [M_id, M₀, fig8CkaOpsShallow, CryptoGames.CKA.ckaSchemeOps, CryptoGames.CKA.ckaOps]
    exact compilePureAuxComp_castOpsComp _ _ _ sM qM hop hdl₁
  have hF' : compilePureAuxComp M_id fin₁ = compilePureAuxComp M₀ fin₂ := by
    rw [← hF]; dsimp only [M_id, M₀, fig8CkaOpsShallow, CryptoGames.CKA.ckaSchemeOps, CryptoGames.CKA.ckaOps]
    exact compilePureAuxComp_castOpsComp _ _ _ sM qM hop fin₁
  unfold guardRed; split_ifs
  · rw [dynFig8SingleRed_compilePureAuxRed]
    exact dynPureAuxRed_eval_gen M₀ M_id A₀ A_id ⟨σ₀, init₂, hdl₂, fin₂⟩ ⟨σ₀, init₁, hdl₁, fin₁⟩ idA idB rfl rfl
      (fig8SplitIn_idsOf_eval ℓ C Dh encPt encT idA idB lam) hI' hH' hF' rfl rfl rfl rfl rfl adv
  · exact dynFig8SingleRed_dummyRed_eval

private theorem eval_cka_of_castRedEq (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (B0 : ℕ) (idA idB : IdentityKey) (R₀ R_id)
    (hCast : CastRedEq (fsAtomicB C ℓ encT (idsOf idA idB) B0) (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0) R_id R₀) (adv : Unit → _) :
    (dynFig8SingleRed (compileCkaAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 R₀)).eval adv ((idA, idB), ()) =
      (compileCkaAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 R_id).eval adv () :=
  eval_compileAtomic_of_castRedEq idA idB _ _ _ _ _ _ _ _ _ R₀ R_id hCast adv

private theorem eval_prng_of_castRedEq (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (B0 : ℕ) (idA idB : IdentityKey) (R₀ R_id)
    (hCast : CastRedEq (fsAtomicB C ℓ encT (idsOf idA idB) B0) (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0) R_id R₀) (adv : Unit → _) :
    (dynFig8SingleRed (compilePrngAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 R₀)).eval adv ((idA, idB), ()) =
      (compilePrngAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 R_id).eval adv () :=
  eval_compileAtomic_of_castRedEq idA idB _ _ _ _ _ _ _ _ _ R₀ R_id hCast adv

private theorem eval_fs_of_castRedEq (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (B0 : ℕ) (idA idB : IdentityKey) (R₀ R_id)
    (hCast : CastRedEq (fsAtomicB C ℓ encT (idsOf idA idB) B0) (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0) R_id R₀) (adv : Unit → _) :
    (dynFig8SingleRed (compileFsAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 R₀)).eval adv ((idA, idB), ()) =
      (compileFsAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 R_id).eval adv () :=
  eval_compileAtomic_of_castRedEq idA idB _ _ _ _ _ _ _ _ _ R₀ R_id hCast adv

private theorem eval_ckaDF_of_castRedEq (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (B0 : ℕ) (idA idB : IdentityKey) (R₀ R_id)
    (hCast : CastRedEq (fsAtomicB C ℓ encT (idsOf idA idB) B0) (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0) R_id R₀) (adv : Unit → _) :
    (dynFig8SingleRed (compileCkaDFAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 R₀)).eval adv ((idA, idB), ()) =
      (compileCkaDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 R_id).eval adv () :=
  eval_compileAtomic_of_castRedEq idA idB _ _ _ _ _ _ _ _ _ R₀ R_id hCast adv

private theorem eval_prngDF_of_castRedEq (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (B0 : ℕ) (idA idB : IdentityKey) (R₀ R_id)
    (hCast : CastRedEq (fsAtomicB C ℓ encT (idsOf idA idB) B0) (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0) R_id R₀) (adv : Unit → _) :
    (dynFig8SingleRed (compilePrngDFAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0 R₀)).eval adv ((idA, idB), ()) =
      (compilePrngDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 R_id).eval adv () :=
  eval_compileAtomic_of_castRedEq idA idB _ _ _ _ _ _ _ _ _ R₀ R_id hCast adv

omit [Zero Pt] in
private theorem cast_dummyPrngDFShallowProg (ℓ : ℕ) (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idA idB : IdentityKey) (lam : Pt) :
    CastRedEq
      (fsAtomicB C ℓ encT (idsOf idA idB) 0)
      (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) 0)
      (dummyPrngDFShallowProg Dh encPt C ℓ encT (idsOf idA idB) lam)
      (dummyPrngDFShallowProg Dh encPt C ℓ encT (idsOf defaultIdKey defaultIdKey) lam) :=
  ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩


/-- 1. Dynamic `fig8.challSim`. -/
@[expose] def dynFig8ChallSim (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :=
  dynFig8SingleRed
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q).fig8.challSim

theorem dynFig8ChallSim_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (adv : Unit → _) :
    (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).eval adv ((idA, idB), ()) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.challSim.eval adv () := by
  dsimp only [dynFig8ChallSim]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    exact dynFig8SingleRed_compileSmAtomic_eval ℓ C Dh encPt encT lam _ idA idB adv
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds]
    exact dynFig8SingleRed_compileSmAtomic_eval ℓ C Dh encPt encT lam _ idA idB adv


theorem dynFig8ChallSim_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) :=
  redOps_dynFig8SingleRed
    (clamped_fig8_challSim_redOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)


/-- 2. Dynamic `fig8.privRedB`. -/
@[expose] def dynFig8PrivRedB (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) :=
  dynFig8SingleRed
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q).fig8.privRedB i)

theorem dynFig8PrivRedB_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) (adv : Unit → _) :
    (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i).eval adv ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.privRedB i).eval adv () := by
  dsimp only [dynFig8PrivRedB]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    exact dynFig8SingleRed_compileSmAtomic_eval ℓ C Dh encPt encT lam _ idA idB adv
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact dynFig8SingleRed_compileSmAtomic_eval ℓ C Dh encPt encT lam _ idA idB adv
    · exact dynFig8SingleRed_dummyFig8SmRed_eval ℓ C Dh encPt encT lam _ idA idB adv


theorem dynFig8PrivRedB_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) :=
  redOps_dynFig8SingleRed
    (clamped_fig8_privRedB_redOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q i)


/-- 3. Dynamic `fig8.redCKAAuth`. -/
@[expose] def dynFig8RedCKAAuth (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) :=
  dynFig8SingleRed
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q).fig8.redCKAAuth tL)

theorem dynFig8RedCKAAuth_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (adv : Unit → _) :
    (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL).eval adv ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.redCKAAuth tL).eval adv () := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep',
      (dynFig8SingleRed
        (compileCkaAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0
          (redCKAAuthBucketProg (q + 1) B0 1 qep' maxForwardJumps tL))).eval adv ((idA, idB), ()) =
        (compileCkaAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0
          (redCKAAuthBucketProg (q + 1) B0 1 qep' maxForwardJumps tL)).eval adv () := fun qep' =>
    eval_cka_of_castRedEq ℓ C Dh encPt encT lam B0 idA idB _ _
      (cast_redCKAAuthBucketProg _ _ (q + 1) B0 1 qep' maxForwardJumps tL) adv
  dsimp only [dynFig8RedCKAAuth]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]; exact hRaw (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact hRaw ((q + 4) + 1)
    · exact dynFig8SingleRed_dummyFig8SmRed_eval ℓ C Dh encPt encT lam _ idA idB adv


theorem dynFig8RedCKAAuth_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL) :=
  redOps_dynFig8SingleRed
    (clamped_fig8_redCKAAuth_redOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL)


/-- 4. Dynamic `fig8.redPRNGAuth`. -/
@[expose] def dynFig8RedPRNGAuth (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :=
  dynFig8SingleRed
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q).fig8.redPRNGAuth tL t)

theorem dynFig8RedPRNGAuth_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) (adv : Unit → _) :
    (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t).eval adv
      ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.redPRNGAuth tL t).eval adv () := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep',
      (dynFig8SingleRed
        (compilePrngAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0
          (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redPRNGAuthBucketHybridProg
            (q + 1) B0 1 qep' maxForwardJumps tL t))).eval adv ((idA, idB), ()) =
        (compilePrngAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0
          (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redPRNGAuthBucketHybridProg
            (q + 1) B0 1 qep' maxForwardJumps tL t)).eval adv () := fun qep' =>
    eval_prng_of_castRedEq ℓ C Dh encPt encT lam B0 idA idB _ _
      (cast_redPRNGAuthBucketHybridProg _ _ (q + 1) B0 1 qep' maxForwardJumps tL t) adv
  dsimp only [dynFig8RedPRNGAuth]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]; exact hRaw (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact hRaw ((q + 4) + 1)
    · exact dynFig8SingleRed_dummyFig8SmRed_eval ℓ C Dh encPt encT lam _ idA idB adv


theorem dynFig8RedPRNGAuth_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) :=
  redOps_dynFig8SingleRed
    (clamped_fig8_redPRNGAuth_redOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q tL t)


/-- 5. Dynamic `fig8.redCKAPriv`. -/
@[expose] def dynFig8RedCKAPriv (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ) :=
  dynFig8SingleRed
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q).fig8.redCKAPriv tL i)

theorem dynFig8RedCKAPriv_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ) (adv : Unit → _) :
    (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i).eval adv ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.redCKAPriv tL i).eval adv () := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep',
      (dynFig8SingleRed
        (compileCkaAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0
          (redCKAPrivProg (q + 1) B0 1 qep' maxForwardJumps tL i))).eval adv ((idA, idB), ()) =
        (compileCkaAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0
          (redCKAPrivProg (q + 1) B0 1 qep' maxForwardJumps tL i)).eval adv () := fun qep' =>
    eval_cka_of_castRedEq ℓ C Dh encPt encT lam B0 idA idB _ _
      (cast_redCKAPrivProg _ _ (q + 1) B0 1 qep' maxForwardJumps tL i) adv
  dsimp only [dynFig8RedCKAPriv]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]; exact hRaw (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact hRaw ((q + 4) + 1)
    · exact dynFig8SingleRed_dummyFig8SmRed_eval ℓ C Dh encPt encT lam _ idA idB adv


theorem dynFig8RedCKAPriv_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) :=
  redOps_dynFig8SingleRed
    (clamped_fig8_redCKAPriv_redOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q tL i)


/-- 6. Dynamic `fig8.redCKAPrivU`. -/
@[expose] def dynFig8RedCKAPrivU (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ) :=
  dynFig8SingleRed
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q).fig8.redCKAPrivU tL i)

theorem dynFig8RedCKAPrivU_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ) (adv : Unit → _) :
    (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i).eval adv
      ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.redCKAPrivU tL i).eval adv () := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep',
      (dynFig8SingleRed
        (compileCkaAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0
          (redCKAPrivUProg (q + 1) B0 1 qep' maxForwardJumps tL i))).eval adv ((idA, idB), ()) =
        (compileCkaAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0
          (redCKAPrivUProg (q + 1) B0 1 qep' maxForwardJumps tL i)).eval adv () := fun qep' =>
    eval_cka_of_castRedEq ℓ C Dh encPt encT lam B0 idA idB _ _
      (cast_redCKAPrivUProg _ _ (q + 1) B0 1 qep' maxForwardJumps tL i) adv
  dsimp only [dynFig8RedCKAPrivU]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]; exact hRaw (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact hRaw ((q + 4) + 1)
    · exact dynFig8SingleRed_dummyFig8SmRed_eval ℓ C Dh encPt encT lam _ idA idB adv


theorem dynFig8RedCKAPrivU_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) :=
  redOps_dynFig8SingleRed
    (clamped_fig8_redCKAPrivU_redOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q tL i)


/-- 7. Dynamic `fig8.redPRNGPriv`. -/
@[expose] def dynFig8RedPRNGPriv (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ) :=
  dynFig8SingleRed
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q).fig8.redPRNGPriv tL i)

theorem dynFig8RedPRNGPriv_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ) (adv : Unit → _) :
    (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i).eval adv
      ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.redPRNGPriv tL i).eval adv () := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep',
      (dynFig8SingleRed
        (compilePrngAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0
          (redPRNGPrivProg (q + 1) B0 1 qep' maxForwardJumps tL i))).eval adv ((idA, idB), ()) =
        (compilePrngAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0
          (redPRNGPrivProg (q + 1) B0 1 qep' maxForwardJumps tL i)).eval adv () := fun qep' =>
    eval_prng_of_castRedEq ℓ C Dh encPt encT lam B0 idA idB _ _
      (cast_redPRNGPrivProg _ _ (q + 1) B0 1 qep' maxForwardJumps tL i) adv
  dsimp only [dynFig8RedPRNGPriv]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]; exact hRaw (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact hRaw ((q + 4) + 1)
    · exact dynFig8SingleRed_dummyFig8SmRed_eval ℓ C Dh encPt encT lam _ idA idB adv


theorem dynFig8RedPRNGPriv_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) :=
  redOps_dynFig8SingleRed
    (clamped_fig8_redPRNGPriv_redOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q tL i)


/-- 8. Dynamic `fig8.redFSPriv`. -/
@[expose] def dynFig8RedFSPriv (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) :=
  dynFig8SingleRed
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q).fig8.redFSPriv i)

theorem dynFig8RedFSPriv_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) (adv : Unit → _) :
    (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i).eval adv ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.redFSPriv i).eval adv () := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep',
      (dynFig8SingleRed
        (compileFsAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0
          (redFSPrivUniProg (q + 1) B0 1 qep' maxForwardJumps i))).eval adv ((idA, idB), ()) =
        (compileFsAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0
          (redFSPrivUniProg (q + 1) B0 1 qep' maxForwardJumps i)).eval adv () := fun qep' =>
    eval_fs_of_castRedEq ℓ C Dh encPt encT lam B0 idA idB _ _
      (cast_redFSPrivUniProg _ _ (q + 1) B0 1 qep' maxForwardJumps i) adv
  dsimp only [dynFig8RedFSPriv]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]; exact hRaw (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact hRaw ((q + 4) + 1)
    · exact dynFig8SingleRed_dummyFig8SmRed_eval ℓ C Dh encPt encT lam _ idA idB adv


theorem dynFig8RedFSPriv_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) :=
  redOps_dynFig8SingleRed
    (clamped_fig8_redFSPriv_redOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q i)


/-- 9. Dynamic `fig8.redFSPrivCoin`. -/
@[expose] def dynFig8RedFSPrivCoin (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) :=
  dynFig8SingleRed
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q).fig8.redFSPrivCoin i)

theorem dynFig8RedFSPrivCoin_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) (adv : Unit → _) :
    (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i).eval adv
      ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.redFSPrivCoin i).eval adv () := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep',
      (dynFig8SingleRed
        (compileFsAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0
          (redFSPrivUniCoinProg (q + 1) B0 1 qep' maxForwardJumps i))).eval adv ((idA, idB), ()) =
        (compileFsAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0
          (redFSPrivUniCoinProg (q + 1) B0 1 qep' maxForwardJumps i)).eval adv () := fun qep' =>
    eval_fs_of_castRedEq ℓ C Dh encPt encT lam B0 idA idB _ _
      (cast_redFSPrivUniCoinProg _ _ (q + 1) B0 1 qep' maxForwardJumps i) adv
  dsimp only [dynFig8RedFSPrivCoin]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]; exact hRaw (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact hRaw ((q + 4) + 1)
    · exact dynFig8SingleRed_dummyFig8SmRed_eval ℓ C Dh encPt encT lam _ idA idB adv


theorem dynFig8RedFSPrivCoin_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) :=
  redOps_dynFig8SingleRed
    (clamped_fig8_redFSPrivCoin_redOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q i)


/-- 10. Dynamic `challSimDF`. -/
@[expose] def dynChallSimDF (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :=
  dynFig8SingleRed
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q).challSimDF

theorem dynChallSimDF_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (adv : Unit → _) :
    (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).eval adv ((idA, idB), ()) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).challSimDF.eval adv () := by
  dsimp only [dynChallSimDF]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    exact dynFig8SingleRed_compileSmDFAtomic_eval ℓ C Dh encPt encT lam _ idA idB adv
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions]
    exact dynFig8SingleRed_compileSmDFAtomic_eval ℓ C Dh encPt encT lam _ idA idB adv


theorem dynChallSimDF_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) :=
  redOps_dynFig8SingleRed
    (clamped_challSimDF_redOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)


/-- 11. Dynamic `B_cka`. -/
@[expose] def dynBCka (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :=
  dynFig8SingleRed
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q).B_cka tL t)

theorem dynBCka_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) (adv : Unit → _) :
    (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t).eval adv ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).B_cka tL t).eval adv () := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep',
      (dynFig8SingleRed
        (redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam qep' q tL t)).eval adv ((idA, idB), ()) =
        (redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf idA idB) lam qep' q tL t).eval adv () := by
    intro qep'
    unfold redCKAAuthDFCasePaperAtomicProg
    dsimp only []
    split_ifs
    · exact eval_ckaDF_of_castRedEq ℓ C Dh encPt encT lam B0 idA idB _ _
        (cast_redCKAAuthDFShiftedPaperGenProg _ _ (q + 1) B0 0 qep' maxForwardJumps (t - 1) 0 t) adv
    · exact eval_ckaDF_of_castRedEq ℓ C Dh encPt encT lam B0 idA idB _ _
        (cast_redCKAAuthDFShiftedPaperGenProg _ _ (q + 1) B0 1 qep' maxForwardJumps (t - 2) t t) adv
    · exact eval_ckaDF_of_castRedEq ℓ C Dh encPt encT lam B0 idA idB _ _
        (cast_redCKAAuthDFPaperProg _ _ (q + 1) B0 1 qep' maxForwardJumps tL t) adv
  dsimp only [dynBCka]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]; exact hRaw (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampDFRed]
    split_ifs
    · exact hRaw ((q + 4) + 1)
    · exact dynFig8SingleRed_dummyFig8SmDFRed_eval ℓ C Dh encPt encT lam _ idA idB adv


theorem dynBCka_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) :=
  redOps_dynFig8SingleRed
    (clamped_B_cka_redOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL t)


/-- 12. Dynamic `B_prng`. -/
@[expose] def dynBPrng (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :=
  dynFig8SingleRed
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q).B_prng tL t)

theorem dynBPrng_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) (adv : Unit → _) :
    (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t).eval adv ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).B_prng tL t).eval adv () := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep',
      (dynFig8SingleRed
        (redPRNGAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam qep' q tL t)).eval adv ((idA, idB), ()) =
        (redPRNGAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf idA idB) lam qep' q tL t).eval adv () := by
    intro qep'
    unfold redPRNGAuthDFCasePaperAtomicProg
    dsimp only []
    split_ifs
    · exact eval_prngDF_of_castRedEq ℓ C Dh encPt encT lam B0 idA idB _ _
        (cast_redPRNGAuthDFShiftedPaperGenProg _ _ (q + 1) B0 0 qep' maxForwardJumps (t - 1) t
          false) adv
    · exact eval_prngDF_of_castRedEq ℓ C Dh encPt encT lam B0 idA idB _ _
        (cast_redPRNGAuthDFShiftedPaperGenProg _ _ (q + 1) B0 1 qep' maxForwardJumps (t - 2) t
          true) adv
    · exact eval_prngDF_of_castRedEq ℓ C Dh encPt encT lam B0 idA idB _ _
        (cast_redPRNGAuthDFPaperProg _ _ (q + 1) B0 1 qep' maxForwardJumps tL t) adv
  dsimp only [dynBPrng]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]; exact hRaw (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampDFRed]
    split_ifs
    · exact hRaw ((q + 4) + 1)
    · exact dynFig8SingleRed_dummyFig8SmDFRed_eval ℓ C Dh encPt encT lam _ idA idB adv


theorem dynBPrng_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) :=
  redOps_dynFig8SingleRed
    (clamped_B_prng_redOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL t)


/-- 13. Dynamic `B_cka_u`. -/
@[expose] def dynBCkaU (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool) :=
  dynFig8SingleRed
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q).B_cka_u tL par)

theorem dynBCkaU_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool)
    (adv : Unit → _) :
    (dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par).eval adv ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).B_cka_u tL par).eval adv () := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep',
      (dynFig8SingleRed
        (redCKAAuthDFPaperBucketAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam qep' q tL par)).eval adv ((idA, idB), ()) =
        (redCKAAuthDFPaperBucketAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf idA idB) lam qep' q tL par).eval adv () := by
    intro qep'
    unfold redCKAAuthDFPaperBucketAtomicProg
    exact eval_ckaDF_of_castRedEq ℓ C Dh encPt encT lam B0 idA idB _ _
      (cast_redCKAAuthDFPaperBucketProgGen _ _ (q + 1) B0 1 (3 + 1) qep' maxForwardJumps tL par) adv
  dsimp only [dynBCkaU]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]; exact hRaw (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions]
    split_ifs
    · exact hRaw ((q + 4) + 1)
    · exact dynFig8SingleRed_dummyFig8SmDFRed_eval ℓ C Dh encPt encT lam _ idA idB adv


theorem dynBCkaU_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par) :=
  redOps_dynFig8SingleRed
    (clamped_B_cka_u_redOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL par)


/-- 14. Dynamic `B_prng_u`. -/
@[expose] def dynBPrngU (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :=
  dynFig8SingleRed
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q).B_prng_u tL par t)

theorem dynBPrngU_eval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (adv : Unit → _) :
    (dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t).eval adv ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).B_prng_u tL par t).eval adv () := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hRaw : ∀ qep',
      (dynFig8SingleRed
        (redPRNGAuthDFPaperBucketHybridAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam qep' q tL par t)).eval adv ((idA, idB), ()) =
        (redPRNGAuthDFPaperBucketHybridAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf idA idB) lam qep' q tL par t).eval adv () := by
    intro qep'
    unfold redPRNGAuthDFPaperBucketHybridAtomicProg
    dsimp only []
    split_ifs
    · exact eval_prngDF_of_castRedEq ℓ C Dh encPt encT lam B0 idA idB _ _
        (cast_redPRNGAuthDFPaperBucketSplitProgGen _ _
          (q + 1) B0 1 (3 + 1) qep' maxForwardJumps tL par false t) adv
    · exact eval_prngDF_of_castRedEq ℓ C Dh encPt encT lam B0 idA idB _ _
        (cast_redPRNGAuthDFPaperBucketSplitProgGen _ _
          (q + 1) B0 1 (3 + 1) qep' maxForwardJumps tL par true (t - 1)) adv
    · unfold dummyPrngStage2AtomicProg
      exact eval_prngDF_of_castRedEq ℓ C Dh encPt encT lam 0 idA idB _ _
        (cast_dummyPrngDFShallowProg ℓ C Dh encPt encT idA idB lam) adv
  dsimp only [dynBPrngU]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]; exact hRaw (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions]
    split_ifs
    · exact hRaw ((q + 4) + 1)
    · exact dynFig8SingleRed_dummyFig8SmDFRed_eval ℓ C Dh encPt encT lam _ idA idB adv


theorem dynBPrngU_redOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t) :=
  redOps_dynFig8SingleRed
    (clamped_B_prng_u_redOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q tL par t)


/-! ### Prop-valued Fig8 single-pair structural witness (reused by `Fig8DynSingleHoles`) -/

/-- Prop-valued witness that `(R₀, R_id)` is either a `fig8SplitIn`-tail pair or a low-cost
`dummyRet` pair; constructively lifts to `DynSinglePair` in `Fig8DynSingleHoles`. -/
@[expose] def IsFig8SinglePair {ℓ : ℕ} {ι κ : Type} {T : OracleSpec ι}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (idA idB : IdentityKey)
    (R₀ R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I
      G Cd .unit .unit .bool .bool) : Prop :=
  (∃ (σ : Ty (atomicSig ℓ Pt))
      (tail : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I
        [.prod .unit (IdsT ℓ Pt), .unit] (.prod .unit σ))
      (hdl : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I [σ, Cd.Q] (.prod Cd.R σ))
      (fin : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I [σ, .bool] .bool),
    R₀ = ⟨σ, .bind (.ret (Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8SplitIn
        ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam)) tail, hdl, fin⟩ ∧
    R_id = ⟨σ, .bind (.ret (Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8SplitIn
        ℓ Pt C Dh encPt encT (idsOf idA idB) lam)) tail, hdl, fin⟩) ∨
  (∃ (hdl : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I [.unit, Cd.Q] (.prod Cd.R .unit))
      (fin : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I [.unit, .bool] .bool),
    hdl.cost ≤ 10 ∧ fin.cost ≤ 10 ∧
    R₀ = ⟨.unit, .ret (.pair .unit .unit), hdl, fin⟩ ∧
    R_id = ⟨.unit, .ret (.pair .unit .unit), hdl, fin⟩)

omit [SampleableType Pt] in
private theorem isFig8SinglePair_of_compile {ℓ : ℕ} {ι κ : Type} {T : OracleSpec ι}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} {B0 : ℕ} (idA idB : IdentityKey)
    {I₁ : Iface (CryptoGames.CKA.ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)) T}
    {I₂ : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ}
    {C₁ : GameCodec _ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (sM : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt) (I₁.smp.sDom s),
          .prod IdKey IdKey]
        (mapTy (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (qM : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
        [mapTy (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt) (I₁.dom g),
          .prod IdKey IdKey]
        (mapTy (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt) (I₁.cod g)))
    (adAIn : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.unit] .unit)
    (adQ : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [C₂.Q]
      (mapTy (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt) C₁.Q))
    (adR : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [mapTy (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt) C₁.R, C₂.Q] C₂.R)
    (adAOut : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.bool] .bool)
    (adOut : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.bool] .bool)
    (dfltR : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] C₂.R)
    (dfltOut : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] .bool)
    (hh : (Comp.ret (I := I₂) (Γ := [.unit, C₂.Q])
      (Expr.pair (Expr.wkClosed dfltR) .unit)).cost ≤ 10)
    (hf : (Comp.ret (I := I₂) (Γ := [.unit, .bool]) (Expr.wkClosed dfltOut)).cost ≤ 10)
    (R₀ : CostedReduction
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0)
      I₁ G C₁ .unit .unit .bool .bool)
    (R_id : CostedReduction
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
      I₁ G C₁ .unit .unit .bool .bool)
    (hc : CastRedEq
      (fsAtomicB C ℓ encT (idsOf idA idB) B0)
      (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0)
      R_id R₀) :
    IsFig8SinglePair idA idB
      (guardRed (ℓ < 10 ^ 6)
        (compilePureAuxRed
          (PureAuxBundle.mk (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt)
            (Computational.Proofs.SessionCostedFig8.Bundles.ckaOpMacro ℓ Pt C Dh encPt encT
              (idsOf defaultIdKey defaultIdKey) lam B0) sM qM)
          ({ splitIn := Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8SplitIn ℓ Pt C Dh
               encPt encT (idsOf defaultIdKey defaultIdKey) lam
             adaptAIn := adAIn, adaptQ := adQ, adaptR := adR, adaptAOut := adAOut, adaptOut := adOut } :
            PureAuxAdapters (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt)
              (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂ (.prod IdKey IdKey)
              .unit .unit .bool .bool .unit .unit .bool .bool) R₀)
        .unit dfltR dfltOut)
      (guardRed (ℓ < 10 ^ 6)
        (compilePureAuxRed
          (PureAuxBundle.mk (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt)
            (Computational.Proofs.SessionCostedFig8.Bundles.ckaOpMacro ℓ Pt C Dh encPt encT
              (idsOf idA idB) lam B0) sM qM)
          ({ splitIn := Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8SplitIn ℓ Pt C Dh
               encPt encT (idsOf idA idB) lam
             adaptAIn := adAIn, adaptQ := adQ, adaptR := adR, adaptAOut := adAOut, adaptOut := adOut } :
            PureAuxAdapters (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt)
              (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂ (.prod IdKey IdKey)
              .unit .unit .bool .bool .unit .unit .bool .bool) R_id)
        .unit dfltR dfltOut) := by
  obtain ⟨σ₀, init₁, hdl₁, fin₁, init₂, hdl₂, fin₂, rfl, rfl, hI, hH, hF⟩ := hc
  have hop := ckaOpMacro_idOf_eq (ℓ := ℓ) C Dh encPt encT (idsOf idA idB)
    (idsOf defaultIdKey defaultIdKey) lam B0
  have hI' := hI ▸ compilePureAuxComp_castOpsComp _ _ _ sM qM hop init₁
  have hH' := hH ▸ compilePureAuxComp_castOpsComp _ _ _ sM qM hop hdl₁
  have hF' := hF ▸ compilePureAuxComp_castOpsComp _ _ _ sM qM hop fin₁
  unfold guardRed
  split_ifs
  · dsimp only [compilePureAuxRed]; rw [hI', hH', hF']; exact Or.inl ⟨_, _, _, _, rfl, rfl⟩
  · dsimp only [dummyRed, Expr.wkClosed]; exact Or.inr ⟨_, _, hh, hf, rfl, rfl⟩

omit [SampleableType Pt] in
private theorem isFig8SinglePair_dummy {ℓ : ℕ} {ι κ : Type} {T : OracleSpec ι}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (idA idB : IdentityKey)
    (hdl : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I [.unit, Cd.Q] (.prod Cd.R .unit))
    (fin : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I [.unit, .bool] .bool)
    (hh : hdl.cost ≤ 10) (hf : fin.cost ≤ 10) :
    IsFig8SinglePair idA idB ⟨.unit, .ret (.pair .unit .unit), hdl, fin⟩
      ⟨.unit, .ret (.pair .unit .unit), hdl, fin⟩ :=
  Or.inr ⟨hdl, fin, hh, hf, rfl, rfl⟩

local macro "close_fig8_pair" idA:ident idB:ident qep:ident q:ident hcast:term : tactic =>
  `(tactic| (
    rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
      exact isFig8SinglePair_of_compile $idA $idB _ _ _ _ _ _ _ _ _
        (by simp [Comp.cost, Expr.cost, Expr.wkClosed]) (by simp [Comp.cost, Expr.cost, Expr.wkClosed]) _ _ ($hcast ($qep + 1))
    · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]; split_ifs
      · exact isFig8SinglePair_of_compile $idA $idB _ _ _ _ _ _ _ _ _
          (by simp [Comp.cost, Expr.cost, Expr.wkClosed]) (by simp [Comp.cost, Expr.cost, Expr.wkClosed]) _ _ ($hcast (($q + 4) + 1))
      · exact isFig8SinglePair_dummy $idA $idB _ _ (by simp [Comp.cost, Expr.cost]) (by simp [Comp.cost, Expr.cost])))

theorem isFig8SinglePair_redCKAAuth {ℓ : ℕ} (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) :
    IsFig8SinglePair idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).fig8.redCKAAuth tL)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAAuth tL) := by
  close_fig8_pair idA idB qep q (fun qep' => cast_redCKAAuthBucketProg _ _ (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps tL)

theorem isFig8SinglePair_redPRNGAuth {ℓ : ℕ} (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    IsFig8SinglePair idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).fig8.redPRNGAuth tL t)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGAuth tL t) := by
  close_fig8_pair idA idB qep q (fun qep' => cast_redPRNGAuthBucketHybridProg _ _ (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps tL t)

theorem isFig8SinglePair_redCKAPriv {ℓ : ℕ} (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ) :
    IsFig8SinglePair idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).fig8.redCKAPriv tL i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPriv tL i) := by
  close_fig8_pair idA idB qep q (fun qep' => cast_redCKAPrivProg _ _ (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps tL i)

theorem isFig8SinglePair_redCKAPrivU {ℓ : ℕ} (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ) :
    IsFig8SinglePair idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).fig8.redCKAPrivU tL i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPrivU tL i) := by
  close_fig8_pair idA idB qep q (fun qep' => cast_redCKAPrivUProg _ _ (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps tL i)

theorem isFig8SinglePair_redPRNGPriv {ℓ : ℕ} (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ) :
    IsFig8SinglePair idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).fig8.redPRNGPriv tL i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGPriv tL i) := by
  close_fig8_pair idA idB qep q (fun qep' => cast_redPRNGPrivProg _ _ (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps tL i)

theorem isFig8SinglePair_redFSPriv {ℓ : ℕ} (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) :
    IsFig8SinglePair idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).fig8.redFSPriv i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPriv i) := by
  close_fig8_pair idA idB qep q (fun qep' => cast_redFSPrivUniProg _ _ (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps i)

theorem isFig8SinglePair_redFSPrivCoin {ℓ : ℕ} (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) :
    IsFig8SinglePair idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).fig8.redFSPrivCoin i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSPrivCoin i) := by
  close_fig8_pair idA idB qep q (fun qep' => cast_redFSPrivUniCoinProg _ _ (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps i)

end Group3

end Computational.Proofs.WordRAM.Session.DynIdsCompile
