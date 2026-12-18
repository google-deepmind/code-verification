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
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Session.DynSpkRegimeIdsBase

/-!
# Dynamic-Identity Lifting and Word-RAM Compilation for Session Reductions (`DynIdsCompile`)

**Not trusted.** Lifts and compiles the Session reductions of `v1SessionRedsHaltedClamped` (and
pure Tier-1 SPK reductions) so they execute on runtime inputs `((idA, idB), x)` without baking
`(idA, idB)` into program literals:
1. Layout lemmas & `init`-only dynamic lifting (`mkInitOnlyDynRed`, `elimDynInitOnlyRed`,
   `dynPatchInitOnlyRed`) (§1).
2. Group 1 (`dynFsPubRed`) (§2).
3. Group 2 (`dynEpoch0Red`, `dynUniformStartRed`, and pure Tier-1 SPK reductions) (§3).
4. Group 3 (`dynFig8SingleRed` and all 14 single-session Fig8/DF reductions + `IsFig8SinglePair`,
   powered by `DynSpkRegimeIdsBase`'s zero-cast `castCkaR` engine) (§4–§5).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp DHFun ckaIface ckaOps ckaSig)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (fsaeadHeaderAdIface prngIface)
open CryptoGames.SM.Construction (Header Mode bucketAuthCfgEC bucketParPaperAuthCfgEC ckaRevealC
  hooksCKABucketC hooksCKABucketParPaperC hooksCKAC hooksCKAShiftedC hooksCKAUC hooksFSC
  hooksPRNGBucketSplitPaperC hooksPRNGC implUniEC initPRNGBucketHybridEStateC
  isHonestHdrPRNGBucketE prngBucketHsLc prngBucketRevealSplitC prngBucketStartRecvSplitC
  prngBucketStartSendC redCKAAuthBucketProg redCKAAuthDFPaperBucketProgGen redCKAAuthDFPaperProg
  redCKAAuthDFShiftedPaperGenProg redCKAPrivProg redCKAPrivUProg redFSPrivUniCoinProg
  redFSPrivUniProg redPRNGAuthDFPaperBucketSplitProgGen redPRNGAuthDFPaperProg
  redPRNGAuthDFShiftedPaperGenProg redPRNGPrivProg)
open CryptoGames.SM.Engine (ConfigEC HooksC cGsEpoch cGsIdx cGsSt cGsWin esAbort esG esH esMk
  implEC implECDFPaper implECDFShiftedPaperGen modeCfgEC privOutC vpTcurNat)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp AtomicSort BV256 Comp CostedReduction Env Expr GameCodec IdKey
  Iface Ops Sig Ty Var atomicFig8Ops atomicFsOps atomicSessionOps atomicSig coinOnlyIface
  e2eSessionCodec extractPtPrfIface fsaeadPubCodec fsaeadPubTargetIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eLet)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE initFixedSpkGsE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 liftCompCoins
  liftExpr liftTy renExpr wk1Comp wk1Expr)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog (epoch0DistinguisherProgHalted
  epoch0DistinguisherProgHaltedReal initEpoch0GsTrackC initEpoch0GsWithPqrE2EC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (hop2GameTrackRed
  spkHop2PrfProgHaltedReal spkHop2PrfProgHaltedTier1 spkHop2PrgProgHaltedReal
  spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (hop2InitBodyTrackC
  hop2InitPrfTrackC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (spkInitHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog (uniformStartRedHalted
  uniformStartRedHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (compCoinToPrf hop2ChallTy
  hop2InitAliceE2EE hop2InitGsE2EE)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (spkInitAliceE2EE
  spkInitGsE2EE)
open Computational.Proofs.ReductionDsl.Fig8Atomic (fsAtomicB idKeyLitExpr opPure)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsPubRedAtomic)
open Computational.Proofs.ReductionDsl.MacroLift (dummyRed guardRed mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE liftRed
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTbl)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle
  compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (hooksPRNGBucketAuthMainC
  hooksPRNGBucketAuthForgedHdrC prngBucketAuthForgedHdrRevealC prngBucketAuthRevealC
  redPRNGAuthBucketHybridProg)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro compileCkaAtomic compileCkaDFAtomic
  compileFsAtomic compilePrngAtomic compilePrngDFAtomic compileSmAtomic compileSmDFAtomic fSortCKA
  fig8CkaOpsShallow fig8SplitIn fig8SplitIn_eval smDFPureAuxBundle smDFToFig8Adapters
  smPureAuxBundle smToFig8Adapters)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (redCKAAuthDFCasePaperAtomicProg
  redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyPrngDFShallowProg
  dummyPrngStage2AtomicProg redCKAAuthDFPaperBucketAtomicProg
  redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampDFRed clampFig8CostedReds
  clampSessionCostedReductionFamily clampSessionCostedReductions dummyFig8CostedReds
  dummyFig8SmDFRed dummyFig8SmRed qepClamp)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (encode_idKey_length)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift compOps_elimDynComp
  defaultIdKey dynExtOps dynIdKeyE dynInTy elimDynComp elimDynComp_cost_le_of_noLIds
  elimDynComp_eval instDynComp instDynComp_cost instDynExpr instDynExpr_liftStaticE
  liftC_elimDynComp_queries_eq liftStaticC liftStaticE noLIdsC noLIdsE prependIdsRed
  pureOpLiftSession redOps_prependIdsRed ren2)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeIdsBase (castCkaC castCkaC_deliverEC_fst
  castCkaC_deliverForgeEC_fst castCkaC_implEC castCkaC_implECDFPaper
  castCkaC_implECDFShiftedPaperGen castCkaC_injectEC_fst castCkaC_vSendC castCkaE
  castCkaE_cAfterCorrE castCkaE_cCorrAllowedE castCkaE_cCorrAllowedPaperE castCkaE_cEpMgmtE
  castCkaE_cRecordE castCkaR castConfigEC_bucketAuthCfgEC castConfigEC_bucketParPaperAuthCfgEC
  castConfigEC_modeCfgEC castField4 castField5 castField7 castField8 castHooksC
  compilePureAuxComp_castCkaC mkCostedReduction_eq)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (clamped_B_cka_redOps
  clamped_B_cka_u_redOps clamped_B_prng_redOps clamped_B_prng_u_redOps clamped_challSimDF_redOps
  clamped_fig8_challSim_redOps clamped_fig8_privRedB_redOps clamped_fig8_redCKAAuth_redOps
  clamped_fig8_redCKAPrivU_redOps clamped_fig8_redCKAPriv_redOps clamped_fig8_redFSPrivCoin_redOps
  clamped_fig8_redFSPriv_redOps clamped_fig8_redPRNGAuth_redOps clamped_fig8_redPRNGPriv_redOps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB)
open Computational.Proofs.WordRAM.Session.SpkExtCode (v1SessionRedsHaltedClamped_epoch0Red
  v1SessionRedsHaltedClamped_uniformStartRed)

namespace Computational.Proofs.WordRAM.Session.DynIdsCompile

/-! ## 1. Dynamic input layout lemmas, `mkInitOnlyDynRed`, and `elimDynInitOnlyRed` -/

theorem adm_dynInTy {ℓ : ℕ} {Pt : Type} {rIn : Ty (atomicSig ℓ Pt)}
    (h : adm ℓ Pt rIn = true) : adm ℓ Pt (dynInTy rIn) = true := by
  simp only [adm, Bool.and_eq_true]; exact ⟨⟨rfl, rfl⟩, h⟩

theorem valFitsW_idKey {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ} (hw : 9 ≤ w)
    (ik : IdentityKey) : ValFitsW w (aEnc ℓ Pt) (IdKey (ℓ := ℓ) (Pt := Pt)) ik := by
  change Fits w (BitCodec.encode ik).length
  rw [encode_idKey_length ik]; unfold Fits
  exact lt_of_lt_of_le (by decide : 256 < 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw)

theorem valFitsW_idsT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ} (hw : 9 ≤ w)
    (idA idB : IdentityKey) : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) :=
  ⟨valFitsW_idKey hw idA, valFitsW_idKey hw idB⟩

section RenameQueries
variable {S : Sig} {O' : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}

private theorem qFree_renameM_eq (tbl : OpQTbl O' T) {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O' Γ t) :
    qFree tbl (e.renameM ξ) = qFree tbl e := by
  induction e generalizing Δ <;> simp only [Expr.renameM, qFree, *]

private theorem guardQ_queries_congr {I' : Iface S T'} (tbl : OpQTbl O' T)
    (w : I'.Tag → ℕ) (ws : I'.smp.Samp → ℕ) {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (e₁ : Expr O' Γ₁ t) (e₂ : Expr O' Γ₂ t) (c₁ : Comp O' I' Γ₁ t) (c₂ : Comp O' I' Γ₂ t)
    (hq : qFree tbl e₁ = qFree tbl e₂) (hc : c₁.queries w ws = c₂.queries w ws) :
    (guardQ tbl e₁ c₁).queries w ws = (guardQ tbl e₂ c₂).queries w ws := by
  unfold guardQ; rw [hq]
  cases qFree tbl e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries, hc]

private theorem liftE_qFree_queries_zero (I : Iface S T) (Emb : TEmbed T T')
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

private theorem liftE_renameM_queries_eq (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O' T') (stbl : SampQTbl I T')
    (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O' Γ t) :
    (liftE I Emb tbl stbl (e.renameM ξ)).queries w ws = (liftE I Emb tbl stbl e).queries w ws := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    cases h : (tbl o).isSome
    · simp only [Expr.renameM, liftE, h, Bool.false_eq_true, ↓reduceDIte]
      refine guardQ_queries_congr tbl w ws _ _ _ _ (by simp only [qFree, h, qFree_renameM_eq]) ?_
      simp only [Comp.queries, ih]
    · simp only [Expr.renameM, liftE, h, ↓reduceDIte, Comp.queries, ih]
  | _ =>
    simp only [Expr.renameM, liftE]
    refine guardQ_queries_congr tbl w ws _ _ _ _ (by simp only [qFree, qFree_renameM_eq]) ?_
    simp only [Comp.queries, Comp.wk1, Comp.wk2, Comp.renameM_queries, *]

private theorem liftC_renameM_queries_eq (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O' T') (stbl : SampQTbl I T')
    (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O' I Γ t) :
    (liftC I Emb tbl stbl (c.renameM ξ)).queries w ws = (liftC I Emb tbl stbl c).queries w ws := by
  induction c generalizing Δ with
  | ret e => exact liftE_renameM_queries_eq I Emb tbl stbl w ws ξ e
  | bind _ _ ihc ihk => simp only [Comp.renameM, liftC, Comp.queries, ihc, ihk]
  | sample s e =>
    simp only [Comp.renameM, liftC, qFree_renameM_eq]
    by_cases h : (stbl s).isSome <;>
      simp only [h, Bool.false_eq_true, ↓reduceDIte] <;>
      cases qFree tbl e <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries, liftE_renameM_queries_eq]
  | query _ e =>
    simp only [Comp.renameM, liftC, qFree_renameM_eq]
    cases qFree tbl e <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries, liftE_renameM_queries_eq]
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _
  | iter _ b _ _ | findM _ b _ _ | anyM _ b _ _ | mapM _ b _ _ =>
    simp only [Comp.renameM, liftC, qFree_renameM_eq]
    cases qFree tbl b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.wk1,
        Comp.renameM_queries, liftE_renameM_queries_eq, *]
  | consumeFirstM _ l _ mk _ =>
    simp only [Comp.renameM, liftC, qFree_renameM_eq]
    cases qFree tbl l && qFree tbl mk <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.renameM_queries,
        liftE_renameM_queries_eq, *]
  | foldM _ l z _ _ =>
    simp only [Comp.renameM, liftC, qFree_renameM_eq]
    cases qFree tbl l && qFree tbl z <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.wk1, Comp.renameM_queries,
        liftE_renameM_queries_eq, *]
end RenameQueries

section InitOnlyCombinators
variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
  {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
  {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}

/-- Build a dynamic-input `CostedReduction` sharing `R₀.σ`, `R₀.handle`, and `R₀.finish` verbatim
while replacing only `init` with `initDyn`. -/
@[expose, reducible] def mkInitOnlyDynRed
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (initDyn : Comp O I [dynInTy rIn] (.prod aIn R₀.σ)) :
    CostedReduction O I G Cd (dynInTy rIn) aIn aOut out where
  σ := R₀.σ; init := initDyn; handle := R₀.handle; finish := R₀.finish

theorem mkInitOnlyDynRed_eval
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (initDyn : Comp O I [dynInTy rIn] (.prod aIn R₀.σ))
    (R_id : CostedReduction O I G Cd rIn aIn aOut out)
    (hσ : R_id.σ = R₀.σ) (idA idB : IdentityKey) (x : rIn.denote)
    (hInit : initDyn.eval (.cons ((idA, idB), x) .nil) =
      (hσ ▸ R_id.init : Comp O I [rIn] (.prod aIn R₀.σ)).eval (.cons x .nil))
    (hHdl : (hσ ▸ R_id.handle : Comp O I [R₀.σ, Cd.Q] (.prod Cd.R R₀.σ)) = R₀.handle)
    (hFin : (hσ ▸ R_id.finish : Comp O I [R₀.σ, aOut] out) = R₀.finish)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) :
    (mkInitOnlyDynRed R₀ initDyn).eval A ((idA, idB), x) = R_id.eval A x := by
  rcases R₀ with ⟨σ₀, init₀, hdl₀, fin₀⟩; rcases R_id with ⟨σ₁, init₁, hdl₁, fin₁⟩
  dsimp only at hσ; subst hσ; dsimp only at hInit hHdl hFin; subst hHdl; subst hFin
  simp only [CostedReduction.eval, CostedReduction.impl, mkInitOnlyDynRed, hInit]

/-- Eliminate `DynIdOp` solely in `init` (keeping `R₀.σ`, `R₀.handle`, and `R₀.finish` verbatim). -/
@[expose, reducible] def elimDynInitOnlyRed (L : PureOpLift ℓ Pt O)
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (initExt : Comp (dynExtOps O) I [rIn] (.prod aIn R₀.σ)) :
    CostedReduction O I G Cd (dynInTy rIn) aIn aOut out :=
  mkInitOnlyDynRed R₀
    (.bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1)) ((elimDynComp L initExt).renameM ren2)))

private theorem elimDynInitOnlyRed_eval (L : PureOpLift ℓ Pt O)
    (R₀ R_id : CostedReduction O I G Cd rIn aIn aOut out)
    (initExt : Comp (dynExtOps O) I [rIn] (.prod aIn R₀.σ))
    (hσ : R_id.σ = R₀.σ) (idA idB : IdentityKey) (x : rIn.denote)
    (hInst : instDynComp L idA idB initExt = (hσ ▸ R_id.init))
    (hHdl : (hσ ▸ R_id.handle : Comp O I [R₀.σ, Cd.Q] (.prod Cd.R R₀.σ)) = R₀.handle)
    (hFin : (hσ ▸ R_id.finish : Comp O I [R₀.σ, aOut] out) = R₀.finish)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) :
    (elimDynInitOnlyRed L R₀ initExt).eval A ((idA, idB), x) = R_id.eval A x := by
  refine mkInitOnlyDynRed_eval R₀ _ R_id hσ idA idB x ?_ hHdl hFin A
  simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v1, Env.get, pure_bind]
  rw [Comp.renameM_eval (elimDynComp L initExt) (ρ₁ := .cons x (.cons (idA, idB) .nil))
    (fun ⦃_⦄ v => by
      cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ w => nomatch w)]
  rw [← hInst]; exact elimDynComp_eval L idA idB initExt (.cons x .nil)

private theorem elimDynInitOnlyRed_totalCost_le (L : PureOpLift ℓ Pt O)
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (initExt : Comp (dynExtOps O) I [rIn] (.prod aIn R₀.σ))
    (hNoLIds : noLIdsC initExt = true) (idA idB : IdentityKey)
    (hInst0 : instDynComp L idA idB initExt = R₀.init) (q : ℕ) :
    (elimDynInitOnlyRed L R₀ initExt).totalCost q ≤ R₀.totalCost q + 9 := by
  have h1 := elimDynComp_cost_le_of_noLIds L initExt hNoLIds
  have h2 : initExt.cost = R₀.init.cost := by rw [← instDynComp_cost L idA idB initExt, hInst0]
  have hInitLe : (elimDynInitOnlyRed L R₀ initExt).init.cost ≤ R₀.init.cost + 9 := by
    simp only [elimDynInitOnlyRed, mkInitOnlyDynRed, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
      Comp.renameM_cost]
    omega
  simp only [CostedReduction.totalCost, elimDynInitOnlyRed, mkInitOnlyDynRed] at hInitLe ⊢; omega

private theorem liftRed_elimDynInitOnlyRed_totalQueries_eq (L : PureOpLift ℓ Pt O)
    {ι' : Type} {T' : OracleSpec ι'} (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hPure : ∀ p : AtomicPureOp, qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (initExt : Comp (dynExtOps O) I [rIn] (.prod aIn R₀.σ))
    (idA idB : IdentityKey) (hInst0 : instDynComp L idA idB initExt = R₀.init) (q : ℕ) :
    (liftRed I Emb tbl stbl (elimDynInitOnlyRed L R₀ initExt)).totalQueries w ws q =
      (liftRed I Emb tbl stbl R₀).totalQueries w ws q := by
  have hq1 := liftE_qFree_queries_zero I Emb tbl stbl w ws
    (Expr.fst (.v0 : Expr O [dynInTy rIn] (dynInTy rIn))) rfl
  have hq2 := liftE_qFree_queries_zero I Emb tbl stbl w ws
    (Expr.snd (.v1 : Expr O [IdsT ℓ Pt, dynInTy rIn] (dynInTy rIn))) rfl
  have hInitQ :
      (liftC I Emb tbl stbl (elimDynInitOnlyRed L R₀ initExt).init).queries w ws =
        (liftC I Emb tbl stbl R₀.init).queries w ws := by
    simp only [elimDynInitOnlyRed, mkInitOnlyDynRed, liftC, Comp.queries, hq1, hq2,
      liftC_renameM_queries_eq, Nat.zero_add]
    rw [liftC_elimDynComp_queries_eq L I Emb tbl stbl hPure idA idB w ws initExt, hInst0]
  simp only [CostedReduction.totalQueries, liftRed, elimDynInitOnlyRed, mkInitOnlyDynRed, hInitQ]

private theorem redOps_elimDynInitOnlyRed (L : PureOpLift ℓ Pt O) {P : O.Op → Prop}
    (hPure : ∀ p : AtomicPureOp, (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps P (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)))
    {R₀ : CostedReduction O I G Cd rIn aIn aOut out}
    {initExt : Comp (dynExtOps O) I [rIn] (.prod aIn R₀.σ)}
    (hInit : CompOps (Sum.elim P (fun _ => True)) initExt) (hR₀ : RedOps P R₀) :
    RedOps P (elimDynInitOnlyRed L R₀ initExt) :=
  ⟨⟨trivial, trivial,
    (compOps_renameM (elimDynComp L initExt) ren2).2 (compOps_elimDynComp L hPure hInit)⟩,
    hR₀.2.1, hR₀.2.2⟩
end InitOnlyCombinators

/-! ## 2. Group 1 (`fs.pubRed`) -/

section Group1

/-- Dynamic-input `fs.pubRed` (`dynInTy .unit → FsPubG`), matching `fsCostedRedsInst.pubRed`. -/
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

/-! ## 3. Group 2 (`Spk` & `OuterCoin` `init`-only reductions) -/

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
    simp only [hasNoIdPairLet] at h; simp only [patchIdsInExpr, instDynExpr, iha h]
  | letE a b iha ihb =>
    simp only [hasNoIdPairLet, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    simp only [patchIdsInExpr, h.1.1, instDynExpr, iha h.1.2, ihb h.2]
  | _ => exact instDynExpr_liftStaticE L idA idB _

private theorem noLIdsE_liftStaticE {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr O Γ t) : noLIdsE (liftStaticE e) = true := by
  induction e <;> simp only [liftStaticE, noLIdsE, Bool.and_self, *]

private theorem noLIdsC_liftStaticC {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t) :
    noLIdsC (liftStaticC c) = true := by
  induction c <;> simp only [liftStaticC, noLIdsC, noLIdsE_liftStaticE, Bool.and_self, *]

private theorem exprOps_liftStaticE_of {P : O.Op → Prop} {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {e : Expr O Γ t} (he : ExprOps P e) :
    ExprOps (Sum.elim P (fun _ => True)) (liftStaticE e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op _ _ ih => exact ⟨he.1, ih he.2⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih he
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2
  | pair _ _ i1 i2 | cons _ _ i1 i2 | take _ _ i1 i2 | appendL _ _ _ i1 i2
  | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2 | mapB _ _ _ i1 i2 | tget _ _ i1 i2
  | letE _ _ i1 i2 => exact ⟨i1 he.1, i2 he.2⟩
  | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3
  | foldrB _ _ _ _ i1 i2 i3 | tset _ _ _ i1 i2 i3 => exact ⟨i1 he.1, i2 he.2.1, i3 he.2.2⟩

private theorem compOps_liftStaticC_of {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {P : O.Op → Prop} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp O I Γ t} (hc : CompOps P c) :
    CompOps (Sum.elim P (fun _ => True)) (liftStaticC c) := by
  induction c with
  | ret _ | sample _ _ | query _ _ => exact exprOps_liftStaticE_of hc
  | bind _ _ i1 i2 => exact ⟨i1 hc.1, i2 hc.2⟩
  | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    exact ⟨exprOps_liftStaticE_of hc.1, i1 hc.2.1, i2 hc.2.2⟩
  | iter _ _ _ i | findM _ _ _ i | anyM _ _ _ i | mapM _ _ _ i =>
    exact ⟨exprOps_liftStaticE_of hc.1, i hc.2⟩
  | consumeFirstM _ _ _ _ i => exact ⟨exprOps_liftStaticE_of hc.1, i hc.2.1, exprOps_liftStaticE_of hc.2.2⟩
  | foldM _ _ _ _ i => exact ⟨exprOps_liftStaticE_of hc.1, exprOps_liftStaticE_of hc.2.1, i hc.2.2⟩

private theorem noLIdsE_patchIdPairExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    {u : Ty (atomicSig ℓ Pt)} (a : Expr O Γ u) :
    ∀ a', patchIdPairExpr a = some a' → noLIdsE a' = true := by
  cases a with
  | pair p restE =>
    cases p with
    | pair k₁ k₂ =>
      dsimp only [patchIdPairExpr, patchIdPairFst]; unfold patchIdPairBound; split
      · rintro _ ⟨⟩; simp only [noLIdsE, dynIdKeyE, noLIdsE_liftStaticE, Bool.and_self]
      · rintro _ ⟨⟩
    | _ => rintro _ ⟨⟩
  | _ => rintro _ ⟨⟩

theorem noLIdsE_patchIdsInExpr {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr O Γ t) : noLIdsE (patchIdsInExpr e) = true := by
  induction e with
  | pair _ _ iha ihb => simp only [patchIdsInExpr, noLIdsE, iha, ihb, Bool.and_self]
  | fst _ iha => simp only [patchIdsInExpr, noLIdsE, iha]
  | letE a _ iha ihb =>
    dsimp only [patchIdsInExpr]
    cases hp : patchIdPairExpr a with
    | some a' =>
      simp only [noLIdsE, noLIdsE_patchIdPairExpr a a' hp, noLIdsE_liftStaticE, Bool.and_self]
    | none => simp only [noLIdsE, iha, ihb, Bool.and_self]
  | _ => exact noLIdsE_liftStaticE _

theorem noLIdsC_patchIdsInComp {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t) :
    noLIdsC (patchIdsInComp c) = true := by
  induction c with
  | ret e => exact noLIdsE_patchIdsInExpr e
  | bind _ _ ihc ihk => simp only [patchIdsInComp, noLIdsC, ihc, ihk, Bool.and_self]
  | _ => exact noLIdsC_liftStaticC _

private theorem exprOps_patchIdPairExpr {P : O.Op → Prop} {Γ : List (Ty (atomicSig ℓ Pt))}
    {u : Ty (atomicSig ℓ Pt)} {a : Expr O Γ u} (ha : ExprOps P a) :
    ∀ a', patchIdPairExpr a = some a' → ExprOps (Sum.elim P (fun _ => True)) a' := by
  cases a with
  | pair p restE =>
    cases p with
    | pair k₁ k₂ =>
      dsimp only [patchIdPairExpr, patchIdPairFst]; unfold patchIdPairBound; split
      · rintro _ ⟨⟩; exact ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, exprOps_liftStaticE_of ha.2⟩
      · rintro _ ⟨⟩
    | _ => rintro _ ⟨⟩
  | _ => rintro _ ⟨⟩

private theorem exprOps_patchIdsInExpr {P : O.Op → Prop} {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {e : Expr O Γ t} (he : ExprOps P e) :
    ExprOps (Sum.elim P (fun _ => True)) (patchIdsInExpr e) := by
  induction e with
  | pair _ _ iha ihb => exact ⟨iha he.1, ihb he.2⟩
  | fst _ iha => exact iha he
  | letE a _ iha ihb =>
    dsimp only [patchIdsInExpr]
    cases hp : patchIdPairExpr a with
    | some a' => exact ⟨exprOps_patchIdPairExpr he.1 a' hp, exprOps_liftStaticE_of he.2⟩
    | none => exact ⟨iha he.1, ihb he.2⟩
  | _ => exact exprOps_liftStaticE_of he

private theorem compOps_patchIdsInComp {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {P : O.Op → Prop} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp O I Γ t} (hc : CompOps P c) :
    CompOps (Sum.elim P (fun _ => True)) (patchIdsInComp c) := by
  induction c with
  | ret _ => exact exprOps_patchIdsInExpr hc
  | bind _ _ ihc ihk => exact ⟨ihc hc.1, ihk hc.2⟩
  | _ => exact compOps_liftStaticC_of hc

section PatchRed
variable {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
  {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}

/-- Syntactic `init`-only dynamic lift via `patchIdsInComp` + `elimDynInitOnlyRed`. -/
@[expose, reducible] def dynPatchInitOnlyRed (L : PureOpLift ℓ Pt O)
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out) :
    CostedReduction O I G Cd (dynInTy rIn) aIn aOut out :=
  elimDynInitOnlyRed L R₀ (patchIdsInComp R₀.init)

private theorem dynPatchInitOnlyRed_eval {L : PureOpLift ℓ Pt O}
    {R₀ R_id : CostedReduction O I G Cd rIn aIn aOut out}
    {idA idB : IdentityKey} {x : rIn.denote}
    {adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote} (hσ : R_id.σ = R₀.σ)
    (hInit : instDynComp L idA idB (patchIdsInComp R₀.init) = hσ ▸ R_id.init)
    (hHdl : (hσ ▸ R_id.handle : Comp O I [R₀.σ, Cd.Q] (.prod Cd.R R₀.σ)) = R₀.handle)
    (hFin : (hσ ▸ R_id.finish : Comp O I [R₀.σ, aOut] out) = R₀.finish) :
    (dynPatchInitOnlyRed L R₀).eval adv ((idA, idB), x) = R_id.eval adv x :=
  elimDynInitOnlyRed_eval L R₀ R_id (patchIdsInComp R₀.init) hσ idA idB x hInit hHdl hFin adv

private theorem dynPatchInitOnlyRed_totalCost_le (L : PureOpLift ℓ Pt O)
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out) (idA idB : IdentityKey)
    (hInst0 : instDynComp L idA idB (patchIdsInComp R₀.init) = R₀.init) (q : ℕ) :
    (dynPatchInitOnlyRed L R₀).totalCost q ≤ R₀.totalCost q + 9 :=
  elimDynInitOnlyRed_totalCost_le L R₀ (patchIdsInComp R₀.init)
    (noLIdsC_patchIdsInComp R₀.init) idA idB hInst0 q

private theorem liftRed_dynPatchInitOnlyRed_totalQueries_eq (L : PureOpLift ℓ Pt O)
    {ι' : Type} {T' : OracleSpec ι'} (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hPure : ∀ p : AtomicPureOp, qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out) (idA idB : IdentityKey)
    (hInst0 : instDynComp L idA idB (patchIdsInComp R₀.init) = R₀.init) (q : ℕ) :
    (liftRed I Emb tbl stbl (dynPatchInitOnlyRed L R₀)).totalQueries w ws q =
      (liftRed I Emb tbl stbl R₀).totalQueries w ws q :=
  liftRed_elimDynInitOnlyRed_totalQueries_eq L Emb tbl stbl hPure w ws R₀
    (patchIdsInComp R₀.init) idA idB hInst0 q

theorem redOps_dynPatchInitOnlyRed (L : PureOpLift ℓ Pt O) {P : O.Op → Prop}
    (hPure : ∀ p : AtomicPureOp, (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps P (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)))
    {R₀ : CostedReduction O I G Cd rIn aIn aOut out} (hR₀ : RedOps P R₀) :
    RedOps P (dynPatchInitOnlyRed L R₀) :=
  redOps_elimDynInitOnlyRed L hPure (compOps_patchIdsInComp hR₀.1) hR₀
end PatchRed
end PatchIds

section PatchHelpers
variable {Pt : Type}

private theorem instDynComp_liftStaticC {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)} {ι : Type}
    {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (L : PureOpLift ℓ Pt O)
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O I Γ t) : instDynComp L idA idB (liftStaticC c) = c := by
  induction c <;> simp only [liftStaticC, instDynComp, instDynExpr_liftStaticE, *]

private theorem instDynExpr_patch_idLet {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    {r t : Ty (atomicSig ℓ Pt)}
    (k₁ k₂ : Expr O Γ (IdKey (ℓ := ℓ) (Pt := Pt))) (restE : Expr O Γ r)
    (body : Expr O (.prod (.prod (IdKey (ℓ := ℓ) (Pt := Pt)) (IdKey (ℓ := ℓ) (Pt := Pt))) r :: Γ) t) :
    instDynExpr L idA idB (patchIdsInExpr (.letE (.pair (.pair k₁ k₂) restE) body)) =
      .letE (.pair (.pair (instDynExpr L idA idB (dynIdKeyE false))
        (instDynExpr L idA idB (dynIdKeyE true))) restE) body := by
  dsimp only [patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound, instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE]

private theorem liftStaticE_renExpr {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)}
    {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
    {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ₁ t) :
    liftStaticE (renExpr f e) = renExpr f (liftStaticE e) := by
  induction e generalizing Γ₂ <;> simp only [renExpr, liftStaticE, *]

private theorem liftStaticC_renComp {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)} {ι : Type}
    {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ₁ t) :
    liftStaticC (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp f c) =
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp f (liftStaticC c) := by
  induction c generalizing Γ₂ <;>
    simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp,
      liftStaticC, liftStaticE_renExpr, *]

private theorem patchIdPairBound_renExpr {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)}
    {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
    {v₁ v₂ r : Ty (atomicSig ℓ Pt)} (k₁ : Expr O Γ₁ v₁) (k₂ : Expr O Γ₁ v₂)
    (restE : Expr O Γ₁ r) :
    patchIdPairBound (renExpr f k₁) (renExpr f k₂) (renExpr f restE) =
      (patchIdPairBound k₁ k₂ restE).map (renExpr f) := by
  cases v₁ with
  | base s₁ =>
    cases s₁ with
    | idKey =>
      cases v₂ with
      | base s₂ =>
        cases s₂ with
        | idKey => simp only [patchIdPairBound, Option.map, renExpr, dynIdKeyE, liftStaticE_renExpr]
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

private theorem patchIdPairExpr_renExpr {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)}
    {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
    {u : Ty (atomicSig ℓ Pt)} (a : Expr O Γ₁ u) :
    patchIdPairExpr (renExpr f a) = (patchIdPairExpr a).map (renExpr f) := by
  cases a with
  | pair p restE =>
    cases p with
    | pair k₁ k₂ => exact patchIdPairBound_renExpr f k₁ k₂ restE
    | _ => rfl
  | _ => rfl

private theorem patchIdsInExpr_renExpr {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)}
    {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
    {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ₁ t) :
    patchIdsInExpr (renExpr f e) = renExpr f (patchIdsInExpr e) := by
  induction e generalizing Γ₂ with
  | pair a b iha ihb => simp only [renExpr, patchIdsInExpr, iha, ihb]
  | fst a iha => simp only [renExpr, patchIdsInExpr, iha]
  | letE a b iha ihb =>
    dsimp only [renExpr, patchIdsInExpr]
    rw [patchIdPairExpr_renExpr]
    cases patchIdPairExpr a with
    | none => simp only [Option.map, renExpr, iha, ihb]
    | some a' => simp only [Option.map, renExpr, liftStaticE_renExpr]
  | _ => exact liftStaticE_renExpr f _

private theorem patchIdsInComp_renComp {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)} {ι : Type}
    {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ₁ t) :
    patchIdsInComp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp f c) =
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp f (patchIdsInComp c) := by
  induction c generalizing Γ₂ with
  | ret e => exact congrArg Comp.ret (patchIdsInExpr_renExpr f e)
  | bind c k ihc ihk =>
    simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp,
      patchIdsInComp, ihc, ihk]
  | _ => exact liftStaticC_renComp f _

private theorem instDynExpr_renExpr {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey)
    (hPure : ∀ {Γ₁ Γ₂} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (p : AtomicPureOp) (e : Expr O Γ₁ _),
      renExpr f (L.mkPure p e) = L.mkPure p (renExpr f e))
    {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
    {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ₁ t) :
    instDynExpr L idA idB (renExpr f e) = renExpr f (instDynExpr L idA idB e) := by
  induction e generalizing Γ₂ with
  | op o a ih =>
    rcases o with o | o
    · simp only [renExpr, instDynExpr, ih]
    · cases o <;> simp only [renExpr, instDynExpr, hPure, ih]
  | _ => simp only [renExpr, instDynExpr, *]

private theorem instDynComp_renComp {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)} {ι : Type}
    {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey)
    (hPure : ∀ {Γ₁ Γ₂} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (p : AtomicPureOp) (e : Expr O Γ₁ _),
      renExpr f (L.mkPure p e) = L.mkPure p (renExpr f e))
    {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ₁ t) :
    instDynComp L idA idB
        (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp f c) =
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp f
        (instDynComp L idA idB c) := by
  induction c generalizing Γ₂ <;>
    simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp,
      instDynComp, instDynExpr_renExpr L idA idB hPure, *]

private theorem instDynComp_patch_compCoinToPrf [SampleableType Pt] {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (coinOnlyIface ℓ Pt) Γ t) :
    instDynComp L idA idB (patchIdsInComp (compCoinToPrf c)) =
      compCoinToPrf (instDynComp L idA idB (patchIdsInComp c)) := by
  induction c with
  | ret _ => rfl
  | bind _ _ ihc ihk => simp only [compCoinToPrf, patchIdsInComp, instDynComp, ihc, ihk]
  | query q _ => exact Empty.elim q
  | _ => simp only [compCoinToPrf, patchIdsInComp, instDynComp_liftStaticC]

private theorem instDynExpr_patch_pair {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (e₁ : Expr O Γ a) (e₂ : Expr O Γ b) :
    instDynExpr L idA idB (patchIdsInExpr (.pair e₁ e₂)) =
      .pair (instDynExpr L idA idB (patchIdsInExpr e₁))
        (instDynExpr L idA idB (patchIdsInExpr e₂)) := rfl

private theorem instDynComp_patch_atomicDraw256 [SampleableType Pt] {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (hSmp : I.smp = ReductionDsl.atomicSamplers ℓ Pt) :
    instDynComp L idA idB (patchIdsInComp (atomicDraw256 (O := O) (I := I) (Γ := Γ) hSmp)) =
      atomicDraw256 (O := O) (I := I) (Γ := Γ) hSmp := by
  cases I; dsimp only at hSmp; subst hSmp; rfl

end PatchHelpers

section ConcreteGroup2
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

private theorem instDynComp_patch_spkInitHaltedC (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (idA idB : IdentityKey) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam)) =
      spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam := by
  set L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  have hPure : ∀ {Γ₁ Γ₂} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (p : AtomicPureOp) (e : Expr _ Γ₁ _),
      renExpr f (L.mkPure p e) = L.mkPure p (renExpr f e) := fun _ _ _ => rfl
  have hGs : instDynExpr L idA idB (patchIdsInExpr (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
        defaultIdKey defaultIdKey))) =
      liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam)
        (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB) := by
    dsimp only [spkInitGsE2EE, spkInitAliceE2EE, initFixedSpkBobE, eLet, idKeyPairLitE,
      liftExpr]
    repeat rw [instDynExpr_patch_pair]
    erw [instDynExpr_patch_idLet, instDynExpr_patch_idLet]
    rw [instDynExpr_patchIdsInExpr_of_noIdPairLet L idA idB _ rfl]
    rfl
  dsimp only [spkInitHaltedC, patchIdsInComp, instDynComp, patchIdsInExpr, instDynExpr]
  repeat rw [instDynComp_patch_atomicDraw256]
  repeat rw [instDynComp_liftStaticC]
  dsimp only [Expr.v4, Expr.v3, Expr.v2, Expr.v1, Expr.v0, patchIdPairExpr, patchIdPairFst,
    instDynExpr, wk1Expr]
  rw [patchIdsInExpr_renExpr, instDynExpr_renExpr L idA idB hPure, hGs]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet L idA idB _ rfl]
  repeat rw [instDynExpr_liftStaticE]
  rfl

private theorem instDynComp_patch_hop2InitBodyTrackC (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (idA idB : IdentityKey) (k : ℕ) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
          defaultIdKey defaultIdKey lam k)) =
      hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := by
  set L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  have hPure : ∀ {Γ₁ Γ₂} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (p : AtomicPureOp) (e : Expr _ Γ₁ _),
      renExpr f (L.mkPure p e) = L.mkPure p (renExpr f e) := fun _ _ _ => rfl
  have hGs : instDynExpr L idA idB (patchIdsInExpr (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
        defaultIdKey defaultIdKey))) =
      liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam)
        (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB) := by
    dsimp only [hop2InitGsE2EE, hop2InitAliceE2EE, initFixedSpkBobE, eLet, idKeyPairLitE,
      liftExpr]
    repeat rw [instDynExpr_patch_pair]
    erw [instDynExpr_patch_idLet, instDynExpr_patch_idLet]
    rw [instDynExpr_patchIdsInExpr_of_noIdPairLet L idA idB _ rfl]
    rfl
  dsimp only [hop2InitBodyTrackC,
    Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.drawBoolCoin,
    Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.draw256Coin,
    Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.stMk,
    Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step.hstMk,
    patchIdsInComp, instDynComp, patchIdsInExpr, instDynExpr]
  repeat rw [instDynComp_patch_atomicDraw256]
  repeat rw [instDynComp_liftStaticC]
  dsimp only [Expr.v6, Expr.v5, Expr.v4, Expr.v3, Expr.v2, Expr.v1, Expr.v0,
    patchIdPairExpr, patchIdPairFst, instDynExpr, wk1Expr]
  rw [patchIdsInExpr_renExpr, instDynExpr_renExpr L idA idB hPure, hGs]
  repeat first
    | rw [instDynExpr_patchIdsInExpr_of_noIdPairLet L idA idB _ rfl]
    | rw [instDynExpr_patchIdsInExpr_of_noIdPairLet L idA idB _ (by cases k <;> rfl)]
    | rw [instDynExpr_liftStaticE]

private theorem instDynComp_patch_hop2InitPrfTrackC (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (idA idB : IdentityKey) (k : ℕ) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
          defaultIdKey defaultIdKey lam k)) =
      hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := by
  set L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  have hPure : ∀ {Γ₁ Γ₂} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (p : AtomicPureOp) (e : Expr _ Γ₁ _),
      renExpr f (L.mkPure p e) = L.mkPure p (renExpr f e) := fun _ _ _ => rfl
  dsimp only [hop2InitPrfTrackC]
  rw [instDynComp_patch_compCoinToPrf]
  congr 1
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.draw256Coin,
    wk1Comp, patchIdsInComp, instDynComp]
  repeat rw [instDynComp_patch_atomicDraw256]
  rw [patchIdsInComp_renComp, instDynComp_renComp L idA idB hPure,
    instDynComp_patch_hop2InitBodyTrackC ℓ C K Dh encPt encT decT lam idA idB k]
  rfl

private theorem instDynComp_patch_initEpoch0GsTrackC (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (idA idB : IdentityKey) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (initEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          defaultIdKey defaultIdKey)) =
      initEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB := by
  set L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  dsimp only [initEpoch0GsTrackC, initEpoch0GsWithPqrE2EC, liftCompCoins,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSampComp,
    initFixedSpkGsE, eLet, idKeyPairLitE, liftExpr, patchIdsInComp, instDynComp]
  repeat rw [instDynComp_liftStaticC]
  refine congrArg₂ Comp.bind ?_ ?_
  · refine congrArg (Comp.bind _) (congrArg (Comp.bind _) (congrArg (Comp.bind _)
      (congrArg (Comp.bind _) (congrArg (Comp.bind _) (congrArg Comp.ret (congrArg₂ Expr.pair ?_ ?_))))))
    · erw [instDynExpr_patch_idLet]; rfl
    · rfl
  · refine congrArg Comp.ret ?_
    rw [instDynExpr_patchIdsInExpr_of_noIdPairLet L idA idB _ rfl]

omit [SampleableType Pt] in
private theorem pureOpLiftSession_qFree_sessTbl (ℓ : ℕ) {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (p : AtomicPureOp) :
    qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam)
      ((pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam).mkPure
        (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true := rfl

local macro "mk_grp2_coin" nm:ident nmEval:ident nmQ:ident fld:ident eqLem:ident
    unfoldDef:ident realDef:term : command => `(
  @[expose] def $nm (ℓ : ℕ) (C : Crypto) (K : MlKem)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
      (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
      CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
        (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
        (e2eSessionCodec ℓ Pt) (dynInTy (.prod BV256 BV256)) .unit .bool .bool :=
    dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
        qep q).$fld

  theorem $nmEval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
      (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (rc : BitVec 256 × BitVec 256)
      (A : Unit → _) :
      ($nm (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).eval A ((idA, idB), rc) =
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          qep q).$fld).eval A rc := by
    dsimp only [$nm:term]
    rw [$eqLem ℓ C K defaultIdKey defaultIdKey, $eqLem ℓ C K idA idB]
    unfold $unfoldDef; split_ifs
    · exact dynPatchInitOnlyRed_eval rfl
        (instDynComp_patch_initEpoch0GsTrackC ℓ C K Dh encPt encT decT lam idA idB) rfl rfl
    · exact dynPatchInitOnlyRed_eval rfl rfl rfl rfl

  theorem $nmQ (ℓ : ℕ) (C : Crypto) (K : MlKem)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
      (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
      {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
      (Emb : TEmbed _ T') (stbl : SampQTbl (coinOnlyIface ℓ Pt) T')
      (w : (withOpQ (coinOnlyIface ℓ Pt) Emb
        (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl).Tag → ℕ)
      (ws : (withOpQ (coinOnlyIface ℓ Pt) Emb
        (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl).smp.Samp → ℕ) (qF : ℕ) :
      (liftRed (coinOnlyIface ℓ Pt) Emb (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl
        ($nm (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)).totalQueries w ws qF =
      (liftRed (coinOnlyIface ℓ Pt) Emb (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl
        (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
          lam qep q).$fld).totalQueries w ws qF := by
    dsimp only [$nm:term]
    rw [$eqLem ℓ C K defaultIdKey defaultIdKey]; unfold $unfoldDef; split_ifs
    · dsimp only [$realDef:term]
      exact liftRed_dynPatchInitOnlyRed_totalQueries_eq _ Emb _ stbl
        (pureOpLiftSession_qFree_sessTbl ℓ pe C K Dh encPt encT decT lam) w ws _
        defaultIdKey defaultIdKey
        (instDynComp_patch_initEpoch0GsTrackC ℓ C K Dh encPt encT decT lam defaultIdKey defaultIdKey)
        qF
    · exact liftRed_dynPatchInitOnlyRed_totalQueries_eq _ Emb _ stbl
        (pureOpLiftSession_qFree_sessTbl ℓ pe C K Dh encPt encT decT lam) w ws _
        defaultIdKey defaultIdKey rfl qF)

mk_grp2_coin dynEpoch0Red dynEpoch0Red_eval liftRed_dynEpoch0Red_totalQueries_eq
  epoch0Red v1SessionRedsHaltedClamped_epoch0Red epoch0DistinguisherProgHalted
  epoch0DistinguisherProgHaltedReal

mk_grp2_coin dynUniformStartRed dynUniformStartRed_eval liftRed_dynUniformStartRed_totalQueries_eq
  uniformStartRed v1SessionRedsHaltedClamped_uniformStartRed uniformStartRedHalted
  uniformStartRedHaltedReal

local macro "mk_grp2_tier1" l:ident nm:ident nmEval:ident nmQ:ident iface:term:max inTy:term:max
    denTy:term:max baseProg:ident " | " dsimpReal:tactic " | " patchLem:ident
    extraBs:bracketedBinder* " ; " extraArgs:ident* : command => `(
  @[expose] def $nm ($l : ℕ) (C : Crypto) (K : MlKem)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
      (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) $extraBs* :
      CostedReduction (atomicSessionOps $l Pt C K Dh encPt encT decT lam) ($iface)
        (CryptoGames.SM.spec (GhostState Bytes) (Plain $l) (BitVec 512) Bytes)
        (e2eSessionCodec $l Pt) (dynInTy ($inTy)) .unit .bool .bool :=
    dynPatchInitOnlyRed (pureOpLiftSession $l Pt C K Dh encPt encT decT lam)
      ($baseProg (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam $l q
        (qepClamp qep q) $extraArgs*)

  theorem $nmEval ($l : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
      (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) $extraBs* (x : $denTy)
      (A : Unit → _) :
      ($nm (Pt := Pt) $l C K Dh encPt encT decT lam qep q $extraArgs*).eval A ((idA, idB), x) =
        ($baseProg (Pt := Pt) C K Dh encPt encT decT idA idB lam $l q
          (qepClamp qep q) $extraArgs*).eval A x := by
    dsimp only [$nm:term]; unfold $baseProg; split_ifs
    · exact dynPatchInitOnlyRed_eval rfl
        ($patchLem $l C K Dh encPt encT decT lam idA idB $extraArgs*) rfl rfl
    · exact dynPatchInitOnlyRed_eval rfl rfl rfl rfl

  theorem $nmQ ($l : ℕ) (C : Crypto) (K : MlKem)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
      (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) $extraBs*
      {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec $l Pt) T')
      (Emb : TEmbed _ T') (stbl : SampQTbl ($iface) T')
      (w : (withOpQ ($iface) Emb (sessTbl $l Pt pe C K Dh encPt encT decT lam) stbl).Tag → ℕ)
      (ws : (withOpQ ($iface) Emb (sessTbl $l Pt pe C K Dh encPt encT decT lam) stbl).smp.Samp → ℕ)
      (qF : ℕ) :
      (liftRed ($iface) Emb (sessTbl $l Pt pe C K Dh encPt encT decT lam) stbl
        ($nm (Pt := Pt) $l C K Dh encPt encT decT lam qep q $extraArgs*)).totalQueries w ws qF =
      (liftRed ($iface) Emb (sessTbl $l Pt pe C K Dh encPt encT decT lam) stbl
        ($baseProg (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam $l q
          (qepClamp qep q) $extraArgs*)).totalQueries w ws qF := by
    dsimp only [$nm:term]; unfold $baseProg; split_ifs
    · $dsimpReal:tactic
      exact liftRed_dynPatchInitOnlyRed_totalQueries_eq _ Emb _ stbl
        (pureOpLiftSession_qFree_sessTbl $l pe C K Dh encPt encT decT lam) w ws _
        defaultIdKey defaultIdKey
        ($patchLem $l C K Dh encPt encT decT lam defaultIdKey defaultIdKey $extraArgs*) qF
    · exact liftRed_dynPatchInitOnlyRed_totalQueries_eq _ Emb _ stbl
        (pureOpLiftSession_qFree_sessTbl $l pe C K Dh encPt encT decT lam) w ws _
        defaultIdKey defaultIdKey rfl qF)

mk_grp2_tier1 ℓ dynSpkLeakRedTier1 dynSpkLeakRedTier1_eval
  liftRed_dynSpkLeakRedTier1_totalQueries_eq (extractPtPrfIface ℓ Pt) BV256 (BitVec 256)
  spkLeakRedHaltedTier1 | dsimp only [spkLeakRedRInProgHaltedReal] |
  instDynComp_patch_spkInitHaltedC ;

mk_grp2_tier1 ℓ dynHop2PrgRedKTier1 dynHop2PrgRedKTier1_eval
  liftRed_dynHop2PrgRedKTier1_totalQueries_eq (coinOnlyIface ℓ Pt) (.prod BV256 (hop2ChallTy ℓ Pt))
  ((Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (hop2ChallTy ℓ Pt)).denote) spkHop2PrgProgHaltedTier1 |
  dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed] |
  instDynComp_patch_hop2InitBodyTrackC (k : ℕ) ; k

mk_grp2_tier1 ℓ dynHop2PrfRedKTier1 dynHop2PrfRedKTier1_eval
  liftRed_dynHop2PrfRedKTier1_totalQueries_eq (extractPtPrfIface ℓ Pt) BV256 (BitVec 256)
  spkHop2PrfProgHaltedTier1 | dsimp only [spkHop2PrfProgHaltedReal] |
  instDynComp_patch_hop2InitPrfTrackC (k : ℕ) ; k

local macro "mk_hop2_cost" nmCost:ident nm:ident baseProg:ident " | " dsimpReal:tactic
    " | " patchLem:ident : command => `(
  theorem $nmCost (ℓ : ℕ) (C : Crypto) (K : MlKem)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
      (decT : PublicKey → Option Pt) (lam : Pt) (qep q k : ℕ) :
      ($nm (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k).totalCost q ≤
        ($baseProg (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q
          (qepClamp qep q) k).totalCost q + 9 := by
    dsimp only [$nm:term]; unfold $baseProg; split_ifs
    · $dsimpReal:tactic
      exact dynPatchInitOnlyRed_totalCost_le _ _ defaultIdKey defaultIdKey
        ($patchLem ℓ C K Dh encPt encT decT lam defaultIdKey defaultIdKey k) q
    · exact dynPatchInitOnlyRed_totalCost_le _ _ defaultIdKey defaultIdKey rfl q)

mk_hop2_cost dynHop2PrgRedKTier1_totalCost_le dynHop2PrgRedKTier1 spkHop2PrgProgHaltedTier1 |
  dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed] | instDynComp_patch_hop2InitBodyTrackC

mk_hop2_cost dynHop2PrfRedKTier1_totalCost_le dynHop2PrfRedKTier1 spkHop2PrfProgHaltedTier1 |
  dsimp only [spkHop2PrfProgHaltedReal] | instDynComp_patch_hop2InitPrfTrackC

end ConcreteGroup2
end Group2

/-! ## 4. Group 3 combinators: `dynFig8SingleRed` -/

section DynPureAux
variable {S₁ : Sig} {ℓ : ℕ} {Pt : Type} {O₁ : Ops S₁} {O₂ : Ops (atomicSig ℓ Pt)}
  {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
  {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
  {C₁ : GameCodec S₁ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}

@[expose] def auxTailRen {a b c : Ty (atomicSig ℓ Pt)} :
    ∀ ⦃u⦄, Var [a, b] u → Var [b, a, c] u
  | _, .zero => .succ .zero
  | _, .succ .zero => .zero

private def pureAuxInitTail
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ (IdsT ℓ Pt))
    {aIn₁ aOut₁ out₁ : Ty S₁} {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    (A : PureAuxAdapters M.fSort O₂ C₁ C₂ (IdsT ℓ Pt) .unit aIn₁ aOut₁ out₁ .unit aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ .unit aIn₁ aOut₁ out₁) :
    Comp O₂ I₂ [.prod (mapTy M.fSort .unit) (IdsT ℓ Pt), .unit]
      (.prod aIn₂ (.prod (mapTy M.fSort R.σ) (IdsT ℓ Pt))) :=
  .bind (.ret (.snd (.var .zero)))
    (.bind (.ret (.fst (.var (.succ .zero))))
      (.bind (Comp.wkTop2 (compilePureAuxComp M R.init))
        (.ret (.pair (.letE (.fst (.var .zero)) (Expr.wkTop1 A.adaptAIn))
          (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero))))))))

private def dynPureAuxRed
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ (IdsT ℓ Pt))
    {aIn₁ aOut₁ out₁ : Ty S₁} {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    (A : PureAuxAdapters M.fSort O₂ C₁ C₂ (IdsT ℓ Pt) .unit aIn₁ aOut₁ out₁ .unit aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ .unit aIn₁ aOut₁ out₁) :
    CostedReduction O₂ I₂ G C₂ (dynInTy .unit) aIn₂ aOut₂ out₂ :=
  mkInitOnlyDynRed (compilePureAuxRed M A R)
    (.bind (.ret (.pair .unit (.fst .v0))) (.bind (.ret .unit) ((pureAuxInitTail M A R).renameM auxTailRen)))

private theorem dynPureAuxRed_eval_same
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ (IdsT ℓ Pt)}
    {aIn₁ aOut₁ out₁ : Ty S₁} {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    {A₀ A_id : PureAuxAdapters M.fSort O₂ C₁ C₂ (IdsT ℓ Pt) .unit aIn₁ aOut₁ out₁
      .unit aIn₂ aOut₂ out₂}
    {R : CostedReduction O₁ I₁ G C₁ .unit aIn₁ aOut₁ out₁} {idA idB : IdentityKey}
    (hSplit : A_id.splitIn.eval (.cons () .nil) = ((), (idA, idB)))
    (hAIn : A_id.adaptAIn = A₀.adaptAIn) (hQ : A_id.adaptQ = A₀.adaptQ)
    (hR : A_id.adaptR = A₀.adaptR) (hAOut : A_id.adaptAOut = A₀.adaptAOut)
    (hOut : A_id.adaptOut = A₀.adaptOut)
    (adv : aIn₂.denote → OracleComp (unifSpec + G) aOut₂.denote) :
    (dynPureAuxRed M A₀ R).eval adv ((idA, idB), ()) =
      (compilePureAuxRed M A_id R).eval adv () := by
  refine mkInitOnlyDynRed_eval (compilePureAuxRed M A₀ R) _ (compilePureAuxRed M A_id R)
    rfl idA idB () ?_ (by simp only [compilePureAuxRed, hQ, hR])
    (by simp only [compilePureAuxRed, hAOut, hOut]) adv
  dsimp only [compilePureAuxRed]
  have hTailEq : pureAuxInitTail M A_id R = pureAuxInitTail M A₀ R := by
    simp only [pureAuxInitTail, hAIn]
  change
    (pure (((), (idA, idB)) : (Ty.prod (mapTy M.fSort .unit) (IdsT ℓ Pt)).denote) >>= fun x =>
      pure (() : Ty.unit.denote) >>= fun y =>
        ((pureAuxInitTail M A₀ R).renameM auxTailRen).eval
          (.cons y (.cons x (.cons (t := dynInTy .unit) ((idA, idB), ()) .nil)))) =
    (pure (A_id.splitIn.eval (.cons (t := .unit) () .nil)) >>= fun x =>
      (pureAuxInitTail M A_id R).eval (.cons x (.cons (t := .unit) () .nil)))
  simp only [hSplit, hTailEq, pure_bind]
  exact Comp.renameM_eval (pureAuxInitTail M A₀ R) (fun ⦃_⦄ v => by
    cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ w => nomatch w)

/-- Inner `Ty`-only dispatch for `dynPureAuxInit` on `.bind (.ret e₁) tail`. -/
@[expose] def dynPureAuxBind :
    {u t : Ty (atomicSig ℓ Pt)} → Expr O₂ [.unit] u → Comp O₂ I₂ [u, .unit] t →
    Comp O₂ I₂ [dynInTy .unit] t
  | .prod .unit (.prod (.base AtomicSort.idKey) (.base AtomicSort.idKey)), _, _, tail =>
      .bind (.ret (.pair .unit (.fst .v0))) (.bind (.ret .unit) (tail.renameM auxTailRen))
  | _, _, e₁, tail =>
      .bind (.ret (.snd .v0))
        ((Comp.bind (.ret e₁) tail).renameM (fun _ v => match v with | .zero => .zero))

/-- Uniform `init` rewriter turning any `compilePureAuxRed M A R` into `dynPureAuxRed M A R` (`rfl`)
and any `.ret`-initialized dummy reduction into `prependIdsRed` (`rfl`). -/
@[expose] def dynPureAuxInit {t : Ty (atomicSig ℓ Pt)} :
    Comp O₂ I₂ [.unit] t → Comp O₂ I₂ [dynInTy .unit] t
  | .bind (.ret e₁) tail => dynPureAuxBind e₁ tail
  | c => .bind (.ret (.snd .v0)) (c.renameM (fun _ v => match v with | .zero => .zero))

/-- Uniform single-session `Fig8`/`DF` dynamic lift over `mkInitOnlyDynRed`. -/
@[expose] def dynFig8SingleRed {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O₂ I₂ G C₂ .unit aIn₂ aOut₂ out₂) :
    CostedReduction O₂ I₂ G C₂ (dynInTy .unit) aIn₂ aOut₂ out₂ :=
  mkInitOnlyDynRed R₀ (dynPureAuxInit R₀.init)

private theorem dynFig8SingleRed_compilePureAuxRed_eq
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ (IdsT ℓ Pt))
    {aIn₁ aOut₁ out₁ : Ty S₁} {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    (A : PureAuxAdapters M.fSort O₂ C₁ C₂ (IdsT ℓ Pt) .unit aIn₁ aOut₁ out₁ .unit aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ .unit aIn₁ aOut₁ out₁) :
    dynFig8SingleRed (compilePureAuxRed M A R) = dynPureAuxRed M A R := rfl

private theorem dynPureAuxInit_cost_le {t : Ty (atomicSig ℓ Pt)} (c : Comp O₂ I₂ [.unit] t) :
    (dynPureAuxInit c).cost ≤ c.cost + 12 := by
  cases c with
  | bind c₁ tail =>
    cases c₁ with
    | ret e₁ =>
      have hs : 1 ≤ e₁.cost := Expr.one_le_cost e₁
      dsimp only [dynPureAuxInit]; unfold dynPureAuxBind; split <;>
        (simp only [Comp.cost, Expr.cost, Expr.v0, Comp.renameM_cost] at hs ⊢; omega)
    | _ => simp only [dynPureAuxInit, Comp.cost, Expr.cost, Expr.v0, Comp.renameM_cost]; omega
  | _ => simp only [dynPureAuxInit, Comp.cost, Expr.cost, Expr.v0, Comp.renameM_cost]; omega

theorem dynFig8SingleRed_totalCost_le {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O₂ I₂ G C₂ .unit aIn₂ aOut₂ out₂) (q : ℕ) :
    (dynFig8SingleRed R₀).totalCost q ≤ R₀.totalCost q + 12 := by
  have hInitLe := dynPureAuxInit_cost_le R₀.init
  simp only [CostedReduction.totalCost, dynFig8SingleRed, mkInitOnlyDynRed]; omega

private theorem compOps_dynPureAuxInit {P : O₂.Op → Prop} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp O₂ I₂ [.unit] t} (hc : CompOps P c) : CompOps P (dynPureAuxInit c) := by
  cases c with
  | bind c₁ tail =>
    cases c₁ with
    | ret e₁ =>
      dsimp only [dynPureAuxInit]; unfold dynPureAuxBind; split
      · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM tail auxTailRen).2 hc.2⟩
      · exact ⟨trivial, (compOps_renameM (Comp.bind (.ret e₁) tail) _).2 hc⟩
    | _ => exact ⟨trivial, (compOps_renameM _ _).2 hc⟩
  | _ => exact ⟨trivial, (compOps_renameM _ _).2 hc⟩

theorem redOps_dynFig8SingleRed {P : O₂.Op → Prop} {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    {R₀ : CostedReduction O₂ I₂ G C₂ .unit aIn₂ aOut₂ out₂} (hR : RedOps P R₀) :
    RedOps P (dynFig8SingleRed R₀) :=
  ⟨compOps_dynPureAuxInit hR.1, hR.2.1, hR.2.2⟩

theorem qFree_fig8SplitIn [DecidableEq Pt] [Zero Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl (atomicFig8Ops ℓ Pt C Dh encPt encT lam) T')
    (hPure : ∀ p : AtomicPureOp, tbl (.inl (.inl p)) = none) :
    qFree tbl (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) = true := by
  simp [fig8SplitIn, idKeyLitExpr, opPure, qFree, hPure]
end DynPureAux

/-! ## 5. Group 3: `castOps{Expr,Comp}` and all 14 single-session `Fig8`/`DF` reductions -/

section CastOps

@[expose] def castOpsExpr {S : Sig} {Op : Type} {dom cod : Op → Ty S}
    {ev₁ ev₂ : (o : Op) → (dom o).denote → (cod o).denote}
    {cost₁ cost₂ : Op → ℕ} {sz₁ sz₂ : Op → ℕ} :
    {Γ : List (Ty S)} → {t : Ty S} →
      Expr ⟨Op, dom, cod, ev₁, cost₁, sz₁⟩ Γ t → Expr ⟨Op, dom, cod, ev₂, cost₂, sz₂⟩ Γ t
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
  | _, _, .op o a => @Expr.op S ⟨Op, dom, cod, ev₂, cost₂, sz₂⟩ _ o (castOpsExpr a)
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
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} →
      Comp ⟨Op, dom, cod, ev₁, cost₁, sz₁⟩ I Γ t → Comp ⟨Op, dom, cod, ev₂, cost₂, sz₂⟩ I Γ t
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

private theorem ckaOpMacro_idOf_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf₁ idOf₂ : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (o : CKAOp) :
    ckaOpMacro ℓ Pt C Dh encPt encT idOf₁ lam B0 o =
      ckaOpMacro ℓ Pt C Dh encPt encT idOf₂ lam B0 o := by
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

local notation "OO₁" => ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fs₁.initSender fs₁.initReceiver fs₁.send fs₁.receive eqT eqI eqM eqE lam defaultE
local notation "OO₂" => ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fs₂.initSender fs₂.initReceiver fs₂.send fs₂.receive eqT eqI eqM eqE lam defaultE
local notation "II_cka" =>
  ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "II_prng" =>
  prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "II_fs" =>
  fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "CE₁₂" =>
  castCkaE (fsIS₂ := fs₂.initSender) (fsIR₂ := fs₂.initReceiver)
    (fsS₂ := fs₂.send) (fsR₂ := fs₂.receive)
local notation "CC₁₂" =>
  castCkaC (fsIS₂ := fs₂.initSender) (fsIR₂ := fs₂.initReceiver)
    (fsS₂ := fs₂.send) (fsR₂ := fs₂.receive)
local notation "CR₁₂" =>
  castCkaR (fsIS₂ := fs₂.initSender) (fsIR₂ := fs₂.initReceiver)
    (fsS₂ := fs₂.send) (fsR₂ := fs₂.receive)
local notation "CH₁₂" =>
  castHooksC (fsIS₂ := fs₂.initSender) (fsIR₂ := fs₂.initReceiver)
    (fsS₂ := fs₂.send) (fsR₂ := fs₂.receive)

private theorem castCkaE_optNatLit {Γ'} (o : Option ℕ) :
    CE₁₂ (_root_.CryptoGames.SM.Engine.optNatLit (O' := OO₁) (Γ' := Γ') o) =
      _root_.CryptoGames.SM.Engine.optNatLit (O' := OO₂) (Γ' := Γ') o := by
  cases o <;> rfl

private theorem castCkaE_validGuessE {Γ'} (Δ : ℕ) (tLE : Expr OO₁ Γ' (.opt .nat))
    (tE : Expr OO₁ Γ' .nat) :
    CE₁₂ (_root_.CryptoGames.SM.validGuessE Δ tLE tE) =
      _root_.CryptoGames.SM.validGuessE Δ (CE₁₂ tLE) (CE₁₂ tE) := Eq.refl _

private theorem castCkaE_validGuessBucketParPaperE {Γ'} (Δb : ℕ) (tL : Option ℕ) (par : Bool)
    (tE : Expr OO₁ Γ' .nat) :
    CE₁₂ (_root_.CryptoGames.SM.Construction.validGuessBucketParPaperE Δb tL par tE) =
      _root_.CryptoGames.SM.Construction.validGuessBucketParPaperE Δb tL par (CE₁₂ tE) := by
  dsimp only [_root_.CryptoGames.SM.Construction.validGuessBucketParPaperE,
    _root_.CryptoGames.SM.senderOfE, castCkaE]
  rw [castCkaE_validGuessE, castCkaE_optNatLit]

private theorem castCkaE_cGsInitE {vpT : Ty _} {Γ'}
    (a b : Expr OO₁ Γ' vpT) (bit : Expr OO₁ Γ' .bool) :
    CE₁₂ (_root_.CryptoGames.SM.Engine.cGsInitE (vpT := vpT) a b bit) =
      _root_.CryptoGames.SM.Engine.cGsInitE (vpT := vpT) (CE₁₂ a) (CE₁₂ b) (CE₁₂ bit) := Eq.refl _

private theorem castCkaE_mkPartiesE {γvT svT ssvT rsvT : Ty _} {Γ'}
    (γA γB : Expr OO₁ Γ' γvT) (σ : Expr OO₁ Γ' svT)
    (ss : Expr OO₁ Γ' ssvT) (rs : Expr OO₁ Γ' rsvT) :
    CE₁₂ (_root_.CryptoGames.SM.Engine.mkPartiesE γA γB σ ss rs) =
      _root_.CryptoGames.SM.Engine.mkPartiesE (CE₁₂ γA) (CE₁₂ γB) (CE₁₂ σ) (CE₁₂ ss) (CE₁₂ rs) := Eq.refl _

private theorem castCkaE_abortedPartiesE {Γ'}
    (γA γB : Expr OO₁ Γ' (.base .γ)) :
    CE₁₂ (_root_.CryptoGames.SM.Construction.abortedPartiesE γA γB) =
      _root_.CryptoGames.SM.Construction.abortedPartiesE (CE₁₂ γA) (CE₁₂ γB) := Eq.refl _

private theorem castCkaE_realPartyE {γvT svT ssvT vrT : Ty _} {Γ'}
    (vp : Expr OO₁ Γ' (_root_.CryptoGames.SM.Engine.vpTy γvT svT ssvT vrT))
    (γ : Expr OO₁ Γ' (.base .γ)) (σ : Expr OO₁ Γ' (.base .sig))
    (vS : Expr OO₁ Γ' (.opt (.base .ss))) (vR : Expr OO₁ Γ' (.tbl (.opt (.base .rs)))) :
    CE₁₂ (_root_.CryptoGames.SM.Engine.realPartyE vp γ σ vS vR) =
      _root_.CryptoGames.SM.Engine.realPartyE (CE₁₂ vp) (CE₁₂ γ) (CE₁₂ σ) (CE₁₂ vS) (CE₁₂ vR) := Eq.refl _

private theorem castCkaE_cAuthOKE {vpT : Ty _} {Γ'} (L Δ : ℕ)
    (tLE : Expr OO₁ Γ' (.opt .nat)) (tWin : Expr OO₁ Γ' .nat) (g : Expr OO₁ Γ' _) :
    CE₁₂ (_root_.CryptoGames.SM.Engine.cAuthOKE (vpT := vpT) L Δ tLE tWin g) =
      _root_.CryptoGames.SM.Engine.cAuthOKE (vpT := vpT) L Δ (CE₁₂ tLE) (CE₁₂ tWin) (CE₁₂ g) := Eq.refl _

private theorem castCkaE_cCanonE {vpT : Ty _} {Γ'} (L : ℕ)
    (tStar : Expr OO₁ Γ' .nat) (g : Expr OO₁ Γ' _) :
    CE₁₂ (_root_.CryptoGames.SM.Engine.cCanonE (vpT := vpT) L tStar g) =
      _root_.CryptoGames.SM.Engine.cCanonE (vpT := vpT) L (CE₁₂ tStar) (CE₁₂ g) := Eq.refl _

private theorem castCkaE_privValidE {vpT hsT : Ty _} {Γ'} (L Δ : ℕ)
    (π : _root_.CryptoGames.SM.Engine.Policy) (es : Expr OO₁ Γ' _) :
    CE₁₂ (_root_.CryptoGames.SM.Engine.privValidE (vpT := vpT) (hsT := hsT) L Δ π es) =
      _root_.CryptoGames.SM.Engine.privValidE (vpT := vpT) (hsT := hsT) L Δ π (CE₁₂ es) := by
  dsimp only [_root_.CryptoGames.SM.Engine.privValidE, _root_.CryptoGames.SM.optNatEqE,
    esAbort, esG, Expr.v0, Expr.v1]
  simp only [castCkaE, castCkaE_validGuessE, castCkaE_optNatLit, castCkaE_cCanonE]

private theorem castCkaE_authOutE {vpT hsT : Ty _} {Γ'} (L Δ : ℕ)
    (π : _root_.CryptoGames.SM.Engine.Policy) (es : Expr OO₁ Γ' _) :
    CE₁₂ (_root_.CryptoGames.SM.Engine.authOutE (vpT := vpT) (hsT := hsT) L Δ π es) =
      _root_.CryptoGames.SM.Engine.authOutE (vpT := vpT) (hsT := hsT) L Δ π (CE₁₂ es) := by
  dsimp only [_root_.CryptoGames.SM.Engine.authOutE, castCkaE, esAbort, esG, cGsWin, Expr.v0]
  rw [castCkaE_cAuthOKE, castCkaE_optNatLit]; rfl

private theorem castCkaC_privOutC {ι : Type} {T : OracleSpec ι} {I' : Iface _ T}
    {vpT hsT : Ty _} {Γ'} (L Δ : ℕ) (π : _root_.CryptoGames.SM.Engine.Policy)
    (d₁ : ∀ {Γ''}, Comp OO₁ I' Γ'' .bool) (d₂ : ∀ {Γ''}, Comp OO₂ I' Γ'' .bool)
    (hd : ∀ {Γ''}, CC₁₂ (d₁ (Γ'' := Γ'')) = d₂ (Γ'' := Γ''))
    (b b' : Expr OO₁ Γ' .bool) (es : Expr OO₁ Γ' _) :
    CC₁₂ (privOutC (vpT := vpT) (hsT := hsT) L Δ π d₁ b b' es) =
      privOutC (vpT := vpT) (hsT := hsT) L Δ π d₂ (CE₁₂ b) (CE₁₂ b') (CE₁₂ es) := by
  dsimp only [privOutC, castCkaC]
  rw [castCkaE_privValidE, hd]; rfl

private theorem castCkaC_initCKAEStateC (mo : Mode) {Γ'} (bE : Expr OO₁ Γ' .bool) :
    CC₁₂ (_root_.CryptoGames.SM.Construction.initCKAEStateC mo (Γ' := Γ') bE : Comp OO₁ II_cka _ _) =
      (_root_.CryptoGames.SM.Construction.initCKAEStateC mo (CE₁₂ bE) : Comp OO₂ II_cka _ _) := by
  dsimp only [_root_.CryptoGames.SM.Construction.initCKAEStateC, esMk]
  simp only [castCkaC, castCkaE, castCkaE_cGsInitE, castCkaE_mkPartiesE]; rfl

private theorem castCkaC_rootPRNGC (mo : Mode) {Γ'} (tE iE : Expr OO₁ Γ' _) (sE : Expr OO₁ Γ' _) :
    CC₁₂ (_root_.CryptoGames.SM.Construction.rootPRNGC mo (Γ' := Γ') tE iE sE : Comp OO₁ II_prng _ _) =
      (_root_.CryptoGames.SM.Construction.rootPRNGC mo (CE₁₂ tE) (CE₁₂ iE) (CE₁₂ sE) : Comp OO₂ II_prng _ _) :=
  Eq.refl _

private theorem castCkaC_initPRNGEStateC (mo : Mode) {Γ'} (bE : Expr OO₁ Γ' .bool) :
    CC₁₂ (_root_.CryptoGames.SM.Construction.initPRNGEStateC mo (Γ' := Γ') bE : Comp OO₁ II_prng _ _) =
      (_root_.CryptoGames.SM.Construction.initPRNGEStateC mo (CE₁₂ bE) : Comp OO₂ II_prng _ _) := by
  dsimp only [_root_.CryptoGames.SM.Construction.initPRNGEStateC, esMk]
  simp only [castCkaC, castCkaE, castCkaC_rootPRNGC, castCkaE_cGsInitE, castCkaE_abortedPartiesE,
    castCkaE_mkPartiesE]; rfl

private theorem castCkaC_rootFSC (L : ℕ) (mo : Mode) {Γ'} (hE tE iE sE : Expr OO₁ Γ' _) :
    CC₁₂ (_root_.CryptoGames.SM.Construction.rootFSC L mo (Γ' := Γ') hE tE iE sE : Comp OO₁ II_fs _ _) =
      (_root_.CryptoGames.SM.Construction.rootFSC L mo (CE₁₂ hE) (CE₁₂ tE) (CE₁₂ iE) (CE₁₂ sE) :
        Comp OO₂ II_fs _ _) := Eq.refl _

private theorem castCkaC_initFSEStateC (L j : ℕ) (mo : Mode) {Γ'} (bE : Expr OO₁ Γ' .bool) :
    CC₁₂ (_root_.CryptoGames.SM.Construction.initFSEStateC L mo j (Γ' := Γ') bE : Comp OO₁ II_fs _ _) =
      (_root_.CryptoGames.SM.Construction.initFSEStateC L mo j (CE₁₂ bE) : Comp OO₂ II_fs _ _) := by
  dsimp only [_root_.CryptoGames.SM.Construction.initFSEStateC, esMk]
  simp only [castCkaC, castCkaE, castCkaC_rootFSC, castCkaE_cGsInitE, castCkaE_mkPartiesE]; rfl

private theorem castCkaC_rootPRNGBucketAuthHybridC (L : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (hE tE plE iE sE : Expr OO₁ Γ' _) :
    CC₁₂ (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.rootPRNGBucketAuthHybridC
        L tL t (Γ' := Γ') hE tE plE iE sE : Comp OO₁ II_prng _ _) =
      (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.rootPRNGBucketAuthHybridC
        L tL t (CE₁₂ hE) (CE₁₂ tE) (CE₁₂ plE) (CE₁₂ iE) (CE₁₂ sE) : Comp OO₂ II_prng _ _) :=
  Eq.refl _

private theorem castCkaC_initPRNGBucketAuthEStateC (L : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (bE : Expr OO₁ Γ' .bool) :
    CC₁₂ (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.initPRNGBucketAuthEStateC
        L tL t (Γ' := Γ') bE : Comp OO₁ II_prng _ _) =
      (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.initPRNGBucketAuthEStateC
        L tL t (CE₁₂ bE) : Comp OO₂ II_prng _ _) := by
  dsimp only [
    _root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.initPRNGBucketAuthEStateC,
    esMk]
  simp only [castCkaC, castCkaE, castCkaC_rootPRNGBucketAuthHybridC, castCkaE_cGsInitE,
    castCkaE_abortedPartiesE, castCkaE_mkPartiesE]; rfl

private theorem castCkaC_rootPRNGBucketHybridC (L Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) {Γ'} (hE tE plE iE sE : Expr OO₁ Γ' _) :
    CC₁₂ (_root_.CryptoGames.SM.Construction.rootPRNGBucketHybridC L Δbucket tL par t
        (Γ' := Γ') hE tE plE iE sE : Comp OO₁ II_prng _ _) =
      (_root_.CryptoGames.SM.Construction.rootPRNGBucketHybridC L Δbucket tL par t
        (CE₁₂ hE) (CE₁₂ tE) (CE₁₂ plE) (CE₁₂ iE) (CE₁₂ sE) : Comp OO₂ II_prng _ _) := by
  dsimp only [_root_.CryptoGames.SM.Construction.rootPRNGBucketHybridC,
    _root_.CryptoGames.PRFPRNG.prngOps]
  simp only [castCkaC, castCkaE, castCkaE_validGuessBucketParPaperE]; rfl

private theorem castCkaC_initPRNGBucketHybridEStateC (L Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) {Γ'} (bE : Expr OO₁ Γ' .bool) :
    CC₁₂ (initPRNGBucketHybridEStateC L Δbucket tL par t (Γ' := Γ') bE : Comp OO₁ II_prng _ _) =
      (initPRNGBucketHybridEStateC L Δbucket tL par t (CE₁₂ bE) : Comp OO₂ II_prng _ _) := by
  dsimp only [initPRNGBucketHybridEStateC, esMk]
  simp only [castCkaC, castCkaE, castCkaC_rootPRNGBucketHybridC, castCkaE_cGsInitE,
    castCkaE_abortedPartiesE, castCkaE_mkPartiesE]; rfl

private theorem castCkaC_ckaStartSendC (Δcka : ℕ) (mo : Mode) {Γ'} (a1 a2 a3 a4 a5 a6 a7) :
    CC₁₂ (_root_.CryptoGames.SM.Construction.ckaStartSendC Δcka mo (Γ' := Γ') a1 a2 a3 a4 a5 a6 a7 :
        Comp OO₁ II_cka _ _) =
      (_root_.CryptoGames.SM.Construction.ckaStartSendC Δcka mo
        (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) (CE₁₂ a5) (CE₁₂ a6) (CE₁₂ a7) :
        Comp OO₂ II_cka _ _) := Eq.refl _

private theorem castCkaC_ckaFsSendC {Γ'} (a1 a2 a3 a4 a5 a6 a7 a8) :
    CC₁₂ (_root_.CryptoGames.SM.Construction.ckaFsSendC (Γ' := Γ') a1 a2 a3 a4 a5 a6 a7 a8 :
        Comp OO₁ II_cka _ _) =
      (_root_.CryptoGames.SM.Construction.ckaFsSendC
        (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) (CE₁₂ a5) (CE₁₂ a6) (CE₁₂ a7) (CE₁₂ a8) :
        Comp OO₂ II_cka _ _) := Eq.refl _

private theorem castCkaC_ckaFsRecvC (B : ℕ) {Γ'} (a1 a2 a3 a4 a5 a6 a7 a8) :
    CC₁₂ (_root_.CryptoGames.SM.Construction.ckaFsRecvC B (Γ' := Γ') a1 a2 a3 a4 a5 a6 a7 a8 :
        Comp OO₁ II_cka _ _) =
      (_root_.CryptoGames.SM.Construction.ckaFsRecvC B
        (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) (CE₁₂ a5) (CE₁₂ a6) (CE₁₂ a7) (CE₁₂ a8) :
        Comp OO₂ II_cka _ _) := Eq.refl _

private theorem castCkaC_ckaCommitC (Δcka : ℕ) (mo : Mode) {Γ'} (a1 a2 a3 a4 a5) :
    CC₁₂ (_root_.CryptoGames.SM.Construction.ckaCommitC Δcka mo (Γ' := Γ') a1 a2 a3 a4 a5 :
        Comp OO₁ II_cka _ _) =
      (_root_.CryptoGames.SM.Construction.ckaCommitC Δcka mo
        (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) (CE₁₂ a5) : Comp OO₂ II_cka _ _) := Eq.refl _

private theorem castCkaC_ckaRevealC {Γ'} (a1 a2 a3 a4) :
    CC₁₂ (ckaRevealC (Γ' := Γ') a1 a2 a3 a4 : Comp OO₁ II_cka _ _) =
      (ckaRevealC (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) : Comp OO₂ II_cka _ _) := by
  dsimp only [ckaRevealC, castCkaC, castCkaE]; rw [castCkaE_realPartyE]; rfl

private theorem castCkaE_orE {Γ'} (a b : Expr OO₁ Γ' .bool) :
    CE₁₂ (_root_.CryptoGames.SM.orE a b) = _root_.CryptoGames.SM.orE (CE₁₂ a) (CE₁₂ b) := Eq.refl _

private theorem castCkaE_postLeakBucketE_auth {vpT : Ty _} {Γ'} (tL : Option ℕ) (g : Expr OO₁ Γ' _) :
    CE₁₂ (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.postLeakBucketE
        (vpT := vpT) tL g) =
      _root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.postLeakBucketE
        (vpT := vpT) tL (CE₁₂ g) := by
  cases tL <;> rfl

private theorem castCkaE_postLeakBucketE_df {vpT : Ty _} {Γ'} (tL : Option ℕ) (g : Expr OO₁ Γ' _) :
    CE₁₂ (_root_.CryptoGames.SM.Construction.postLeakBucketE (vpT := vpT) tL g) =
      _root_.CryptoGames.SM.Construction.postLeakBucketE (vpT := vpT) tL (CE₁₂ g) := by
  cases tL <;> rfl

private theorem castCkaC_prngBucketAuthStartSendC (L : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (a1 a2 a3 a4 a5 a6 a7) :
    CC₁₂ (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthStartSendC
        L tL t (Γ' := Γ') a1 a2 a3 a4 a5 a6 a7 : Comp OO₁ II_prng _ _) =
      (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthStartSendC
        L tL t (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) (CE₁₂ a5) (CE₁₂ a6) (CE₁₂ a7) :
        Comp OO₂ II_prng _ _) := by
  dsimp only [
    _root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthStartSendC,
    _root_.CryptoGames.PRFPRNG.prngOps]
  simp only [castCkaC, castCkaE, castCkaC_rootPRNGBucketAuthHybridC,
    castCkaE_postLeakBucketE_auth]; rfl

private theorem castCkaC_prngBucketAuthStartRecvC (L Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (a1 a2 a3 a4 a5 a6 a7) :
    CC₁₂ (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthStartRecvC
        L Δcka qep tL t (Γ' := Γ') a1 a2 a3 a4 a5 a6 a7 : Comp OO₁ II_prng _ _) =
      (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthStartRecvC
        L Δcka qep tL t (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) (CE₁₂ a5) (CE₁₂ a6) (CE₁₂ a7) :
        Comp OO₂ II_prng _ _) := by
  dsimp only [
    _root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthStartRecvC,
    _root_.CryptoGames.PRFPRNG.prngOps, _root_.CryptoGames.SM.orE]
  simp only [castCkaC, castCkaE, castCkaE_postLeakBucketE_auth,
    castCkaE_validGuessE, castCkaE_optNatLit]; rfl

private theorem castCkaC_prngBucketAuthMainStartRecvC (Δcka qep : ℕ) (tL : Option ℕ) {Γ'}
    (a1 a2 a3 a4 a5 a6 a7) :
    CC₁₂ (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthMainStartRecvC
        Δcka qep tL (Γ' := Γ') a1 a2 a3 a4 a5 a6 a7 : Comp OO₁ II_prng _ _) =
      (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthMainStartRecvC
        Δcka qep tL (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) (CE₁₂ a5) (CE₁₂ a6) (CE₁₂ a7) :
        Comp OO₂ II_prng _ _) := by
  dsimp only [
    _root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthMainStartRecvC,
    _root_.CryptoGames.PRFPRNG.prngOps, _root_.CryptoGames.SM.orE]
  simp only [castCkaC, castCkaE, castCkaE_validGuessE, castCkaE_optNatLit]; rfl

private theorem castCkaC_prngBucketAuthRevealC (tL : Option ℕ) {Γ'} (a1 a2 a3 a4) :
    CC₁₂ (prngBucketAuthRevealC tL (Γ' := Γ') a1 a2 a3 a4 : Comp OO₁ II_prng _ _) =
      (prngBucketAuthRevealC tL (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) : Comp OO₂ II_prng _ _) := by
  dsimp only [prngBucketAuthRevealC, _root_.CryptoGames.PRFPRNG.prngOps, _root_.CryptoGames.SM.orE]
  simp only [castCkaC, castCkaE, castCkaE_postLeakBucketE_auth, castCkaE_realPartyE]; rfl

private theorem castCkaC_prngBucketAuthForgedHdrRevealC (tL : Option ℕ) {Γ'} (a1 a2 a3 a4) :
    CC₁₂ (prngBucketAuthForgedHdrRevealC tL (Γ' := Γ') a1 a2 a3 a4 : Comp OO₁ II_prng _ _) =
      (prngBucketAuthForgedHdrRevealC tL (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) :
        Comp OO₂ II_prng _ _) := by
  dsimp only [prngBucketAuthForgedHdrRevealC]
  simp only [castCkaC, castCkaE, castCkaE_realPartyE]; rfl

private theorem castCkaE_isHonestHdrPRNGBucketE_auth {Γ'} (h hdr) :
    CE₁₂ (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.isHonestHdrPRNGBucketE
        (Γ' := Γ') h hdr : Expr OO₁ Γ' .bool) =
      (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.isHonestHdrPRNGBucketE
        (CE₁₂ h) (CE₁₂ hdr) : Expr OO₂ Γ' .bool) := Eq.refl _

private theorem castCkaE_isHonestHdrPRNGBucketE_df {Γ'} (h hdr) :
    CE₁₂ (isHonestHdrPRNGBucketE (Γ' := Γ') h hdr : Expr OO₁ Γ' .bool) =
      (isHonestHdrPRNGBucketE (CE₁₂ h) (CE₁₂ hdr) : Expr OO₂ Γ' .bool) := Eq.refl _

private theorem castCkaC_prngBucketAuthFsSendC {Γ'} (a1 a2 a3 a4 a5 a6 a7 a8) :
    CC₁₂ (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthFsSendC
        (Γ' := Γ') a1 a2 a3 a4 a5 a6 a7 a8 : Comp OO₁ II_prng _ _) =
      (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthFsSendC
        (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) (CE₁₂ a5) (CE₁₂ a6) (CE₁₂ a7) (CE₁₂ a8) :
        Comp OO₂ II_prng _ _) := Eq.refl _

private theorem castCkaC_prngBucketAuthFsRecvC (B : ℕ) {Γ'} (a1 a2 a3 a4 a5 a6 a7 a8) :
    CC₁₂ (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthFsRecvC B
        (Γ' := Γ') a1 a2 a3 a4 a5 a6 a7 a8 : Comp OO₁ II_prng _ _) =
      (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthFsRecvC B
        (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) (CE₁₂ a5) (CE₁₂ a6) (CE₁₂ a7) (CE₁₂ a8) :
        Comp OO₂ II_prng _ _) := Eq.refl _

private theorem castCkaC_prngBucketAuthCommitC {Γ'} (a1 a2 a3 a4 a5) :
    CC₁₂ (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthCommitC
        (Γ' := Γ') a1 a2 a3 a4 a5 : Comp OO₁ II_prng _ _) =
      (_root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.prngBucketAuthCommitC
        (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) (CE₁₂ a5) : Comp OO₂ II_prng _ _) := Eq.refl _

local macro "hooks_cast_rfl" : tactic =>
  `(tactic| (dsimp only [castHooksC]; congr 1 <;> first
    | exact castField7 _ _ (fun _ _ _ _ _ _ _ => Eq.refl _)
    | exact castField8 _ _ (fun _ _ _ _ _ _ _ _ => Eq.refl _)
    | exact castField5 _ _ (fun _ _ _ _ _ => Eq.refl _)
    | exact castField4 _ _ (fun _ _ _ _ => Eq.refl _)))

local macro "mk_cast_hk" nm:ident bs:bracketedBinder* " | " hk:term " | " ii:term
    " := " tac:tactic : command => `(
  private theorem $nm $bs* :
      CH₁₂ ($hk : HooksC OO₁ $ii _ _ _ _ _) = ($hk : HooksC OO₂ $ii _ _ _ _ _) := by $tac:tactic)

mk_cast_hk castHooksC_hooksCKAC (B Δcka : ℕ) (mo : Mode) | hooksCKAC B Δcka mo | II_cka :=
  (dsimp only [castHooksC, hooksCKAC]; congr 1
   · exact castField7 _ _ (castCkaC_ckaStartSendC fs₁ fs₂ Δcka mo)
   · exact castField7 _ _ (fun _ _ _ _ _ _ _ => Eq.refl _)
   · exact castField8 _ _ (castCkaC_ckaFsSendC fs₁ fs₂)
   · exact castField8 _ _ (castCkaC_ckaFsRecvC fs₁ fs₂ B)
   · exact castField5 _ _ (castCkaC_ckaCommitC fs₁ fs₂ Δcka mo)
   · exact castField4 _ _ (castCkaC_ckaRevealC fs₁ fs₂))

mk_cast_hk castHooksC_hooksCKABucketC (B Δcka : ℕ) (tL : Option ℕ) |
  hooksCKABucketC B Δcka tL | II_cka :=
  (dsimp only [castHooksC, hooksCKABucketC]; congr 1
   · exact castField7 _ _ (castCkaC_ckaStartSendC fs₁ fs₂ Δcka ⟨true, tL, 0⟩)
   · exact castField7
       (fun {Γ'} h _ _ t γ σ Tn =>
         Comp.ret ((_root_.CryptoGames.SM.Construction.ckaStartRecvBucketAnsE Δcka tL h t γ σ Tn).pair h))
       (fun {Γ'} h _ _ t γ σ Tn =>
         Comp.ret ((_root_.CryptoGames.SM.Construction.ckaStartRecvBucketAnsE Δcka tL h t γ σ Tn).pair h))
       (fun _ _ _ _ _ _ _ => by
         dsimp only [_root_.CryptoGames.SM.Construction.ckaStartRecvBucketAnsE,
           Expr.v0, Expr.v1, Expr.v2]
         simp only [castCkaC, castCkaE, castCkaE_validGuessE, castCkaE_optNatLit])
   · exact castField8 _ _ (castCkaC_ckaFsSendC fs₁ fs₂)
   · exact castField8 _ _ (castCkaC_ckaFsRecvC fs₁ fs₂ B)
   · exact castField5 _ _ (castCkaC_ckaCommitC fs₁ fs₂ Δcka ⟨true, tL, 0⟩)
   · exact castField4 _ _ (castCkaC_ckaRevealC fs₁ fs₂))

mk_cast_hk castHooksC_hooksCKAUC (B Δcka : ℕ) (mo : Mode) | hooksCKAUC B Δcka mo | II_cka :=
  hooks_cast_rfl
mk_cast_hk castHooksC_hooksPRNGC (B : ℕ) (mo : Mode) | hooksPRNGC B mo | II_prng :=
  (dsimp only [castHooksC, hooksPRNGC]; congr 1
   · exact castField7 _ _ (fun _ _ _ _ _ _ _ => by
       dsimp only [_root_.CryptoGames.SM.Construction.prngStartSendC,
         _root_.CryptoGames.PRFPRNG.prngOps]
       simp only [castCkaC, castCkaE, castCkaC_rootPRNGC]; rfl)
   · exact castField7 _ _ (fun _ _ _ _ _ _ _ => by
       dsimp only [_root_.CryptoGames.SM.Construction.prngStartRecvC,
         _root_.CryptoGames.PRFPRNG.prngOps]
       simp only [castCkaC, castCkaE]; rfl)
   · exact castField8 _ _ (fun _ _ _ _ _ _ _ _ => Eq.refl _)
   · exact castField8 _ _ (fun _ _ _ _ _ _ _ _ => Eq.refl _)
   · exact castField5 _ _ (fun _ _ _ _ _ => Eq.refl _)
   · exact castField4 _ _ (fun _ _ _ _ => by
       dsimp only [_root_.CryptoGames.SM.Construction.prngRevealC,
         _root_.CryptoGames.PRFPRNG.prngOps]
       simp only [castCkaC, castCkaE, castCkaE_realPartyE]; rfl))

mk_cast_hk castHooksC_hooksFSC (L B Δcka : ℕ) (mo : Mode) (j : ℕ) |
  hooksFSC L B Δcka mo j | II_fs :=
  (dsimp only [castHooksC, hooksFSC]; congr 1
   · exact castField7 _ _ (fun _ _ _ _ _ _ _ => by
       dsimp only [_root_.CryptoGames.SM.Construction.fsStartSendC,
         _root_.CryptoGames.PRFPRNG.prngOps]
       simp only [castCkaC, castCkaE, castCkaC_rootFSC]; rfl)
   · exact castField7 _ _ (fun _ _ _ _ _ _ _ => by
       dsimp only [_root_.CryptoGames.SM.Construction.fsStartRecvC,
         _root_.CryptoGames.PRFPRNG.prngOps]
       simp only [castCkaC, castCkaE]; rfl)
   · exact castField8 _ _ (fun _ _ _ _ _ _ _ _ => Eq.refl _)
   · exact castField8 _ _ (fun _ _ _ _ _ _ _ _ => Eq.refl _)
   · exact castField5 _ _ (fun _ _ _ _ _ => Eq.refl _)
   · exact castField4 _ _ (fun _ _ _ _ => by
       dsimp only [_root_.CryptoGames.SM.Construction.fsRevealC,
         _root_.CryptoGames.PRFPRNG.prngOps]
       simp only [castCkaC, castCkaE, castCkaE_realPartyE]; rfl))

mk_cast_hk castHooksC_hooksPRNGBucketAuthMainC (L B Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) |
  hooksPRNGBucketAuthMainC L B Δcka qep tL t | II_prng :=
  (dsimp only [castHooksC, hooksPRNGBucketAuthMainC,
     _root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksPRNGBucketAuthC]
   congr 1
   · exact castField7 _ _ (castCkaC_prngBucketAuthStartSendC fs₁ fs₂ L tL t)
   · exact castField7 _ _ (castCkaC_prngBucketAuthMainStartRecvC fs₁ fs₂ Δcka qep tL)
   · exact castField8 _ _ (castCkaC_prngBucketAuthFsSendC fs₁ fs₂)
   · exact castField8 _ _ (castCkaC_prngBucketAuthFsRecvC fs₁ fs₂ B)
   · exact castField5 _ _ (castCkaC_prngBucketAuthCommitC fs₁ fs₂)
   · exact castField4 _ _ (castCkaC_prngBucketAuthRevealC fs₁ fs₂ tL))

mk_cast_hk castHooksC_hooksPRNGBucketAuthForgedHdrC (L B Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) |
  hooksPRNGBucketAuthForgedHdrC L B Δcka qep tL t | II_prng :=
  (dsimp only [castHooksC, hooksPRNGBucketAuthForgedHdrC,
     _root_.Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksPRNGBucketAuthC]
   congr 1
   · exact castField7 _ _ (castCkaC_prngBucketAuthStartSendC fs₁ fs₂ L tL t)
   · exact castField7 _ _ (castCkaC_prngBucketAuthStartRecvC fs₁ fs₂ L Δcka qep tL t)
   · exact castField8 _ _ (castCkaC_prngBucketAuthFsSendC fs₁ fs₂)
   · exact castField8 _ _ (castCkaC_prngBucketAuthFsRecvC fs₁ fs₂ B)
   · exact castField5 _ _ (castCkaC_prngBucketAuthCommitC fs₁ fs₂)
   · exact castField4 _ _ (castCkaC_prngBucketAuthForgedHdrRevealC fs₁ fs₂ tL))

mk_cast_hk castHooksC_hooksCKAShiftedC (B l tStar : ℕ) | hooksCKAShiftedC B l tStar | II_cka :=
  hooks_cast_rfl

mk_cast_hk castHooksC_hooksCKABucketParPaperC (B Δcka Δbucket : ℕ) (tL : Option ℕ) (par : Bool) |
  hooksCKABucketParPaperC B Δcka Δbucket tL par | II_cka :=
  (dsimp only [castHooksC, hooksCKABucketParPaperC]; congr 1
   · exact castField7 _ _ (castCkaC_ckaStartSendC fs₁ fs₂ Δcka ⟨true, tL, 0⟩)
   · exact castField7
       (fun {Γ'} h _ _ t γ σ Tn =>
         Comp.ret ((_root_.CryptoGames.SM.Construction.ckaStartRecvBucketParPaperAnsE Δbucket tL par h t γ σ Tn).pair h))
       (fun {Γ'} h _ _ t γ σ Tn =>
         Comp.ret ((_root_.CryptoGames.SM.Construction.ckaStartRecvBucketParPaperAnsE Δbucket tL par h t γ σ Tn).pair h))
       (fun _ _ _ _ _ _ _ => by
         dsimp only [_root_.CryptoGames.SM.Construction.ckaStartRecvBucketParPaperAnsE,
           Expr.v0, Expr.v1, Expr.v2]
         simp only [castCkaC, castCkaE, castCkaE_validGuessBucketParPaperE])
   · exact castField8 _ _ (castCkaC_ckaFsSendC fs₁ fs₂)
   · exact castField8 _ _ (castCkaC_ckaFsRecvC fs₁ fs₂ B)
   · exact castField5 _ _ (castCkaC_ckaCommitC fs₁ fs₂ Δcka ⟨true, tL, 0⟩)
   · exact castField4 _ _ (castCkaC_ckaRevealC fs₁ fs₂))

private theorem hps_ss (L B Δbucket qep : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) {Γ'}
    (a1 a2 a3 a4 a5 a6 a7) :
    CC₁₂ ((hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0 :
        HooksC OO₁ II_prng _ _ _ _ _).startSend (Γ' := Γ') a1 a2 a3 a4 a5 a6 a7) =
      (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0 :
        HooksC OO₂ II_prng _ _ _ _ _).startSend
        (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) (CE₁₂ a5) (CE₁₂ a6) (CE₁₂ a7) := by
  dsimp only [hooksPRNGBucketSplitPaperC, prngBucketStartSendC, _root_.CryptoGames.PRFPRNG.prngOps]
  simp only [castCkaC, castCkaE, castCkaC_rootPRNGBucketHybridC, castCkaE_postLeakBucketE_df]; rfl

private theorem hps_sr (L B Δbucket qep : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) {Γ'}
    (a1 a2 a3 a4 a5 a6 a7) :
    CC₁₂ ((hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0 :
        HooksC OO₁ II_prng _ _ _ _ _).startRecv (Γ' := Γ') a1 a2 a3 a4 a5 a6 a7) =
      (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0 :
        HooksC OO₂ II_prng _ _ _ _ _).startRecv
        (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) (CE₁₂ a5) (CE₁₂ a6) (CE₁₂ a7) := by
  dsimp only [hooksPRNGBucketSplitPaperC, prngBucketStartRecvSplitC]
  cases gMain
  · dsimp only [_root_.CryptoGames.SM.Construction.prngBucketStartRecvC,
      _root_.CryptoGames.PRFPRNG.prngOps, _root_.CryptoGames.SM.orE,
      _root_.CryptoGames.SM.isSomeE, _root_.CryptoGames.SM.Construction.prngBucketHsCache,
      _root_.CryptoGames.SM.Construction.prngBucketHsCorrRoot,
      _root_.CryptoGames.SM.Construction.resolveCorrRootE,
      _root_.CryptoGames.SM.Construction.lookupPRNGBucketFC,
      Expr.v0, Expr.v1, Expr.v2]
    simp only [Bool.false_eq_true, ↓reduceIte, castCkaC, castCkaE, castCkaE_postLeakBucketE_df,
      castCkaE_validGuessBucketParPaperE]; rfl
  · dsimp only [_root_.CryptoGames.SM.Construction.prngBucketStartRecvMainC,
      _root_.CryptoGames.PRFPRNG.prngOps, _root_.CryptoGames.SM.Construction.prngBucketHsCache,
      _root_.CryptoGames.SM.Construction.resolveCorrRootE, Expr.v0, Expr.v1, Expr.v2]
    simp only [↓reduceIte, castCkaC, castCkaE, castCkaE_validGuessBucketParPaperE]; rfl

private theorem hps_rv (tL : Option ℕ) (par gMain : Bool) {Γ'}
    (a1 : Expr OO₁ Γ' _) (a2 : Expr OO₁ Γ' _) (a3 : Expr OO₁ Γ' _) (a4 : Expr OO₁ Γ' _) :
    CC₁₂ (prngBucketRevealSplitC tL par gMain a1 a2 a3 a4 : Comp OO₁ II_prng _ _) =
      (prngBucketRevealSplitC tL par gMain (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) :
        Comp OO₂ II_prng _ _) := by
  dsimp only [prngBucketRevealSplitC]
  cases gMain
  · dsimp only [_root_.CryptoGames.SM.Construction.prngBucketRevealForgedHdrC,
      _root_.CryptoGames.PRFPRNG.prngOps]
    simp only [Bool.false_eq_true, ↓reduceIte, castCkaC, castCkaE, castCkaE_realPartyE]; rfl
  · dsimp only [_root_.CryptoGames.SM.Construction.prngBucketRevealMainC,
      _root_.CryptoGames.SM.Construction.prngBucketRevealC, _root_.CryptoGames.PRFPRNG.prngOps]
    simp only [↓reduceIte, castCkaC, castCkaE, castCkaE_postLeakBucketE_df,
      castCkaE_realPartyE]; rfl

private theorem castHooksC_hooksPRNGBucketSplitPaperC (L B Δbucket qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) :
    CH₁₂ (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0 :
        HooksC OO₁ II_prng _ _ _ _ _) =
      (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0 :
        HooksC OO₂ II_prng _ _ _ _ _) := by
  dsimp only [castHooksC]; congr 1
  · exact castField7 _ _ (hps_ss fs₁ fs₂ L B Δbucket qep tL par gMain t0)
  · exact castField7 _ _ (hps_sr fs₁ fs₂ L B Δbucket qep tL par gMain t0)
  · exact castField8 _ _ (fun _ _ _ _ _ _ _ _ => Eq.refl _)
  · exact castField8 _ _ (fun _ _ _ _ _ _ _ _ => Eq.refl _)
  · exact castField5 _ _ (fun _ _ _ _ _ => Eq.refl _)
  · exact castField4 _ _ (hps_rv fs₁ fs₂ tL par gMain)

private theorem castCkaC_bind_congr {ι : Type} {T : OracleSpec ι} {I' : Iface _ T} {Γ' t₁ t₂}
    {c₁ : Comp OO₁ I' Γ' t₁} {k₁ : Comp OO₁ I' (t₁ :: Γ') t₂}
    {c₂ : Comp OO₂ I' Γ' t₁} {k₂ : Comp OO₂ I' (t₁ :: Γ') t₂}
    (hc : CC₁₂ c₁ = c₂) (hk : CC₁₂ k₁ = k₂) :
    CC₁₂ (.bind c₁ k₁) = .bind c₂ k₂ := by
  dsimp only [castCkaC]; rw [hc, hk]

private theorem castCkaC_ite_congr {ι : Type} {T : OracleSpec ι} {I' : Iface _ T} {Γ' t}
    {b₁ : Expr OO₁ Γ' .bool} {c₁ d₁ : Comp OO₁ I' Γ' t}
    {b₂ : Expr OO₂ Γ' .bool} {c₂ d₂ : Comp OO₂ I' Γ' t}
    (hb : CE₁₂ b₁ = b₂) (hc : CC₁₂ c₁ = c₂) (hd : CC₁₂ d₁ = d₂) :
    CC₁₂ (.ite b₁ c₁ d₁) = .ite b₂ c₂ d₂ := by
  dsimp only [castCkaC]; rw [hb, hc, hd]

private theorem castCkaC_caseSum_congr {ι : Type} {T : OracleSpec ι} {I' : Iface _ T} {Γ' a b t}
    {e₁ : Expr OO₁ Γ' (.sum a b)} {l₁ : Comp OO₁ I' (a :: Γ') t} {r₁ : Comp OO₁ I' (b :: Γ') t}
    {e₂ : Expr OO₂ Γ' (.sum a b)} {l₂ : Comp OO₂ I' (a :: Γ') t} {r₂ : Comp OO₂ I' (b :: Γ') t}
    (he : CE₁₂ e₁ = e₂) (hl : CC₁₂ l₁ = l₂) (hr : CC₁₂ r₁ = r₂) :
    CC₁₂ (.caseSum e₁ l₁ r₁) = .caseSum e₂ l₂ r₂ := by
  dsimp only [castCkaC]; rw [he, hl, hr]

private theorem castCkaC_caseOpt_congr {ι : Type} {T : OracleSpec ι} {I' : Iface _ T} {Γ' a t}
    {e₁ : Expr OO₁ Γ' (.opt a)} {n₁ : Comp OO₁ I' Γ' t} {s₁ : Comp OO₁ I' (a :: Γ') t}
    {e₂ : Expr OO₂ Γ' (.opt a)} {n₂ : Comp OO₂ I' Γ' t} {s₂ : Comp OO₂ I' (a :: Γ') t}
    (he : CE₁₂ e₁ = e₂) (hn : CC₁₂ n₁ = n₂) (hs : CC₁₂ s₁ = s₂) :
    CC₁₂ (.caseOpt e₁ n₁ s₁) = .caseOpt e₂ n₂ s₂ := by
  dsimp only [castCkaC]; rw [he, hn, hs]

local macro "mk_cast_eng" nm:ident bs:bracketedBinder* " | " prog:term " | " ii:term
    " | " initTac:tactic " | " hdlTac:tactic " | " finTac:tactic : command => `(
  private theorem $nm $bs* :
      CR₁₂ ($prog : CostedReduction OO₁ $ii _ _ _ _ _ _) =
        ($prog : CostedReduction OO₂ $ii _ _ _ _ _ _) :=
    mkCostedReduction_eq (by $initTac:tactic) (by $hdlTac:tactic) (by $finTac:tactic))

mk_cast_eng cast_redCKAPrivProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (i : ℕ) |
  redCKAPrivProg L B Δcka qep maxSkip tL i | II_cka |
  (dsimp only [redCKAPrivProg, castCkaC]; rw [castCkaC_initCKAEStateC]; rfl) |
  (dsimp only [redCKAPrivProg]; rw [castCkaC_implEC, castHooksC_hooksCKAC, castConfigEC_modeCfgEC]; rfl) |
  (dsimp only [redCKAPrivProg]; exact castCkaC_privOutC fs₁ fs₂ _ _ _ _ _ (fun {_} => rfl) _ _ _)

mk_cast_eng cast_redCKAPrivUProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (i : ℕ) |
  redCKAPrivUProg L B Δcka qep maxSkip tL i | II_cka |
  (dsimp only [redCKAPrivUProg, castCkaC]; rw [castCkaC_initCKAEStateC]; rfl) |
  (dsimp only [redCKAPrivUProg]; rw [castCkaC_implEC, castHooksC_hooksCKAUC, castConfigEC_modeCfgEC]; rfl) |
  (dsimp only [redCKAPrivUProg]; exact castCkaC_privOutC fs₁ fs₂ _ _ _ _ _ (fun {_} => rfl) _ _ _)

mk_cast_eng cast_redPRNGPrivProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (i : ℕ) |
  redPRNGPrivProg L B Δcka qep maxSkip tL i | II_prng |
  (dsimp only [redPRNGPrivProg, castCkaC]; rw [castCkaC_initPRNGEStateC]; rfl) |
  (dsimp only [redPRNGPrivProg]; rw [castCkaC_implEC, castHooksC_hooksPRNGC, castConfigEC_modeCfgEC]; rfl) |
  (dsimp only [redPRNGPrivProg]; exact castCkaC_privOutC fs₁ fs₂ _ _ _ _ _ (fun {_} => rfl) _ _ _)

mk_cast_eng cast_redFSPrivUniProg (L B Δcka qep maxSkip i : ℕ) |
  redFSPrivUniProg L B Δcka qep maxSkip i | II_fs |
  (dsimp only [redFSPrivUniProg, castCkaC]; rw [castCkaC_initFSEStateC]; rfl) |
  (dsimp only [redFSPrivUniProg, implUniEC]; rw [castCkaC_implEC, castHooksC_hooksFSC, castConfigEC_modeCfgEC]; rfl) |
  (dsimp only [redFSPrivUniProg, castCkaC, _root_.CryptoGames.SM.Construction.privValidUniE, castCkaE,
     esAbort, esG, Expr.v0, Expr.v1]; rw [castCkaE_validGuessE, castCkaE_cCanonE]; rfl)

mk_cast_eng cast_redFSPrivUniCoinProg (L B Δcka qep maxSkip i : ℕ) |
  redFSPrivUniCoinProg L B Δcka qep maxSkip i | II_fs |
  (dsimp only [redFSPrivUniCoinProg, castCkaC]; rw [castCkaC_initFSEStateC]; rfl) |
  (dsimp only [redFSPrivUniCoinProg, implUniEC]; rw [castCkaC_implEC, castHooksC_hooksFSC, castConfigEC_modeCfgEC]; rfl) |
  (exact Eq.refl _)

mk_cast_eng cast_redCKAAuthDFPaperProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) |
  redCKAAuthDFPaperProg L B Δcka qep maxSkip tL t | II_cka |
  (dsimp only [redCKAAuthDFPaperProg, castCkaC]; rw [castCkaC_initCKAEStateC]; rfl) |
  (dsimp only [redCKAAuthDFPaperProg]; rw [castCkaC_implECDFPaper, castHooksC_hooksCKAC, castConfigEC_modeCfgEC]; rfl) |
  (dsimp only [redCKAAuthDFPaperProg, castCkaC]; rw [castCkaE_authOutE]; rfl)

mk_cast_eng cast_redCKAAuthDFShiftedPaperGenProg (L B Δcka qep maxSkip l tStarH tStar : ℕ) |
  redCKAAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStarH tStar | II_cka |
  (exact Eq.refl _) |
  (dsimp only [redCKAAuthDFShiftedPaperGenProg]; rw [castCkaC_implECDFShiftedPaperGen, castHooksC_hooksCKAShiftedC, castConfigEC_modeCfgEC]; rfl) |
  (dsimp only [redCKAAuthDFShiftedPaperGenProg, castCkaC]; rw [castCkaE_authOutE]; rfl)

mk_cast_eng cast_redPRNGAuthDFPaperProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) |
  redPRNGAuthDFPaperProg L B Δcka qep maxSkip tL t | II_prng |
  (dsimp only [redPRNGAuthDFPaperProg, castCkaC]; rw [castCkaC_initPRNGEStateC]; rfl) |
  (dsimp only [redPRNGAuthDFPaperProg]; rw [castCkaC_implECDFPaper, castHooksC_hooksPRNGC, castConfigEC_modeCfgEC]; rfl) |
  (dsimp only [redPRNGAuthDFPaperProg, castCkaC]; rw [castCkaE_authOutE]; rfl)

mk_cast_eng cast_redPRNGAuthDFShiftedPaperGenProg (L B Δcka qep maxSkip l tStar : ℕ) (authH : Bool) |
  redPRNGAuthDFShiftedPaperGenProg L B Δcka qep maxSkip l tStar authH | II_prng |
  (dsimp only [redPRNGAuthDFShiftedPaperGenProg, castCkaC]; rw [castCkaC_initPRNGEStateC]; rfl) |
  (dsimp only [redPRNGAuthDFShiftedPaperGenProg]; rw [castCkaC_implECDFShiftedPaperGen, castHooksC_hooksPRNGC, castConfigEC_modeCfgEC]; rfl) |
  (dsimp only [redPRNGAuthDFShiftedPaperGenProg, castCkaC]; rw [castCkaE_authOutE]; rfl)

local macro "close_bkt_tr" hkLem:ident : tactic =>
  `(tactic| (
    refine castCkaC_bind_congr fs₁ fs₂ rfl (castCkaC_ite_congr fs₁ fs₂ rfl rfl
      (castCkaC_caseOpt_congr fs₁ fs₂ (castCkaE_cEpMgmtE _ _ _ _ _) rfl
        (castCkaC_bind_congr fs₁ fs₂ ?_ (castCkaC_caseOpt_congr fs₁ fs₂ rfl rfl ?_))))
    · rw [castCkaC_vSendC, $hkLem:ident]; rfl
    · dsimp only [castCkaC, castCkaE, CryptoGames.SM.pGet, esMk, esAbort, cGsEpoch, cGsIdx,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7]
      rw [castCkaE_cRecordE]; rfl))

local macro "close_bkt_dl" hkLem:ident cfgLem:ident : tactic =>
  `(tactic| (
    refine castCkaC_bind_congr fs₁ fs₂ ?_ rfl
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    rw [castCkaC_deliverEC_fst, $hkLem:ident, $cfgLem:ident]))

local macro "close_bkt_ij" hkLem:ident cfgLem:ident : tactic =>
  `(tactic| (
    refine castCkaC_bind_congr fs₁ fs₂ ?_ rfl
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    rw [castCkaC_injectEC_fst, $hkLem:ident, $cfgLem:ident]))

local macro "close_bkt_df" hkLem:ident cfgLem:ident : tactic =>
  `(tactic| (
    refine castCkaC_bind_congr fs₁ fs₂ ?_ rfl
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    rw [castCkaC_deliverForgeEC_fst, $hkLem:ident, $cfgLem:ident]))

local macro "close_bkt_cr" caLem:ident rvLem:term : tactic =>
  `(tactic| (
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    refine castCkaC_ite_congr fs₁ fs₂ ?_ rfl ?_
    · dsimp only [castCkaE, _root_.CryptoGames.SM.orE, esAbort, esG, cGsWin]
      rw [$caLem:ident]; rfl
    · refine castCkaC_bind_congr fs₁ fs₂ ?_ (castCkaC_caseOpt_congr fs₁ fs₂ rfl rfl ?_)
      · rw [$rvLem:term]; rfl
      · dsimp only [castCkaC, castCkaE, esMk, esAbort, esG]
        rw [castCkaE_cAfterCorrE]; rfl))

local macro "close_bkt_fin" prog:ident : tactic =>
  `(tactic| (
    dsimp only [$prog:ident]
    refine castCkaC_bind_congr fs₁ fs₂ rfl (castCkaC_caseOpt_congr fs₁ fs₂ rfl rfl ?_)
    dsimp only [castCkaC, castCkaE]
    rw [castCkaE_cAuthOKE, castCkaE_optNatLit]; rfl))

private theorem cast_redCKAAuthBucketProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) :
    CR₁₂ (redCKAAuthBucketProg L B Δcka qep maxSkip tL : CostedReduction OO₁ II_cka _ _ _ _ _ _) =
      (redCKAAuthBucketProg L B Δcka qep maxSkip tL : CostedReduction OO₂ II_cka _ _ _ _ _ _) := by
  refine mkCostedReduction_eq
    (by dsimp only [redCKAAuthBucketProg, castCkaC]; rw [castCkaC_initCKAEStateC]; rfl) ?_
    (by close_bkt_fin redCKAAuthBucketProg)
  dsimp only [redCKAAuthBucketProg]
  refine castCkaC_bind_congr fs₁ fs₂ rfl
    (castCkaC_caseSum_congr fs₁ fs₂ rfl
      (castCkaC_caseSum_congr fs₁ fs₂ rfl
        (castCkaC_caseSum_congr fs₁ fs₂ rfl
          (castCkaC_caseSum_congr fs₁ fs₂ rfl ?_ rfl) ?_) ?_) ?_)
  · close_bkt_tr castHooksC_hooksCKABucketC
  · close_bkt_dl castHooksC_hooksCKABucketC castConfigEC_bucketAuthCfgEC
  · close_bkt_ij castHooksC_hooksCKABucketC castConfigEC_bucketAuthCfgEC
  · close_bkt_cr castCkaE_cCorrAllowedE castCkaC_ckaRevealC

private theorem cast_redPRNGAuthBucketHybridProg (L B Δcka qep maxSkip : ℕ)
    (tL : Option ℕ) (t : ℕ) :
    CR₁₂ (redPRNGAuthBucketHybridProg L B Δcka qep maxSkip tL t :
        CostedReduction OO₁ II_prng _ _ _ _ _ _) =
      (redPRNGAuthBucketHybridProg L B Δcka qep maxSkip tL t :
        CostedReduction OO₂ II_prng _ _ _ _ _ _) := by
  refine mkCostedReduction_eq
    (by dsimp only [redPRNGAuthBucketHybridProg, castCkaC]
        rw [castCkaC_initPRNGBucketAuthEStateC]; rfl) ?_
    (by close_bkt_fin redPRNGAuthBucketHybridProg)
  dsimp only [redPRNGAuthBucketHybridProg]
  refine castCkaC_bind_congr fs₁ fs₂ rfl (castCkaC_ite_congr fs₁ fs₂ rfl
    (castCkaC_caseSum_congr fs₁ fs₂ rfl
      (castCkaC_caseSum_congr fs₁ fs₂ rfl
        (castCkaC_caseSum_congr fs₁ fs₂ rfl
          (castCkaC_caseSum_congr fs₁ fs₂ rfl ?_ rfl) ?_) ?_) ?_)
    (castCkaC_caseSum_congr fs₁ fs₂ rfl
      (castCkaC_caseSum_congr fs₁ fs₂ rfl
        (castCkaC_caseSum_congr fs₁ fs₂ rfl
          (castCkaC_caseSum_congr fs₁ fs₂ rfl ?_ rfl) ?_) ?_) ?_))
  · close_bkt_tr castHooksC_hooksPRNGBucketAuthForgedHdrC
  · close_bkt_dl castHooksC_hooksPRNGBucketAuthForgedHdrC castConfigEC_bucketAuthCfgEC
  · refine castCkaC_bind_congr fs₁ fs₂ ?_ ?_
    · dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
      rw [castCkaC_injectEC_fst, castHooksC_hooksPRNGBucketAuthForgedHdrC,
        castConfigEC_bucketAuthCfgEC]
    · dsimp only [castCkaC, castCkaE, esG, esH, cGsWin, cGsSt, vpTcurNat,
        _root_.CryptoGames.SM.pGet, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
      rw [castCkaE_isHonestHdrPRNGBucketE_auth]; rfl
  · close_bkt_cr castCkaE_cCorrAllowedE castCkaC_prngBucketAuthForgedHdrRevealC
  · close_bkt_tr castHooksC_hooksPRNGBucketAuthMainC
  · close_bkt_dl castHooksC_hooksPRNGBucketAuthMainC castConfigEC_bucketAuthCfgEC
  · close_bkt_ij castHooksC_hooksPRNGBucketAuthMainC castConfigEC_bucketAuthCfgEC
  · close_bkt_cr castCkaE_cCorrAllowedE castCkaC_prngBucketAuthRevealC

private theorem cast_redCKAAuthDFPaperBucketProgGen (L B Δcka Δbucket qep maxSkip : ℕ)
    (tL : Option ℕ) (par : Bool) :
    CR₁₂ (redCKAAuthDFPaperBucketProgGen L B Δcka Δbucket qep maxSkip tL par :
        CostedReduction OO₁ II_cka _ _ _ _ _ _) =
      (redCKAAuthDFPaperBucketProgGen L B Δcka Δbucket qep maxSkip tL par :
        CostedReduction OO₂ II_cka _ _ _ _ _ _) := by
  refine mkCostedReduction_eq
    (by dsimp only [redCKAAuthDFPaperBucketProgGen, castCkaC]; rw [castCkaC_initCKAEStateC]; rfl) ?_
    (by close_bkt_fin redCKAAuthDFPaperBucketProgGen)
  dsimp only [redCKAAuthDFPaperBucketProgGen]
  refine castCkaC_bind_congr fs₁ fs₂ rfl (castCkaC_caseSum_congr fs₁ fs₂ rfl
    (castCkaC_caseSum_congr fs₁ fs₂ rfl
      (castCkaC_caseSum_congr fs₁ fs₂ rfl
        (castCkaC_caseSum_congr fs₁ fs₂ rfl
          (castCkaC_caseSum_congr fs₁ fs₂ rfl ?_ rfl) ?_) ?_) ?_) ?_)
  · close_bkt_tr castHooksC_hooksCKABucketParPaperC
  · close_bkt_dl castHooksC_hooksCKABucketParPaperC castConfigEC_bucketParPaperAuthCfgEC
  · close_bkt_ij castHooksC_hooksCKABucketParPaperC castConfigEC_bucketParPaperAuthCfgEC
  · close_bkt_cr castCkaE_cCorrAllowedPaperE castCkaC_ckaRevealC
  · close_bkt_df castHooksC_hooksCKABucketParPaperC castConfigEC_bucketParPaperAuthCfgEC

private theorem cast_redPRNGAuthDFPaperBucketSplitProgGen (L B Δcka Δbucket qep maxSkip : ℕ)
    (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) :
    CR₁₂ (redPRNGAuthDFPaperBucketSplitProgGen L B Δcka Δbucket qep maxSkip tL par gMain t0 :
        CostedReduction OO₁ II_prng _ _ _ _ _ _) =
      (redPRNGAuthDFPaperBucketSplitProgGen L B Δcka Δbucket qep maxSkip tL par gMain t0 :
        CostedReduction OO₂ II_prng _ _ _ _ _ _) := by
  refine mkCostedReduction_eq
    (by dsimp only [redPRNGAuthDFPaperBucketSplitProgGen, castCkaC]
        rw [castCkaC_initPRNGBucketHybridEStateC]; rfl) ?_
    (by close_bkt_fin redPRNGAuthDFPaperBucketSplitProgGen)
  dsimp only [redPRNGAuthDFPaperBucketSplitProgGen]
  refine castCkaC_bind_congr fs₁ fs₂ rfl (castCkaC_caseSum_congr fs₁ fs₂ rfl
    (castCkaC_caseSum_congr fs₁ fs₂ rfl
      (castCkaC_caseSum_congr fs₁ fs₂ rfl
        (castCkaC_caseSum_congr fs₁ fs₂ rfl
          (castCkaC_caseSum_congr fs₁ fs₂ rfl ?_ rfl) ?_) ?_) ?_) ?_)
  · close_bkt_tr castHooksC_hooksPRNGBucketSplitPaperC
  · close_bkt_dl castHooksC_hooksPRNGBucketSplitPaperC castConfigEC_bucketParPaperAuthCfgEC
  · refine castCkaC_bind_congr fs₁ fs₂ ?_ ?_
    · dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
      rw [castCkaC_injectEC_fst, castHooksC_hooksPRNGBucketSplitPaperC,
        castConfigEC_bucketParPaperAuthCfgEC]
    · dsimp only [castCkaC, castCkaE, _root_.CryptoGames.SM.orE, esG, esH, cGsWin, cGsSt, vpTcurNat,
        _root_.CryptoGames.SM.pGet, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
      rw [castCkaE_isHonestHdrPRNGBucketE_df]; rfl
  · close_bkt_cr castCkaE_cCorrAllowedPaperE (hps_rv fs₁ fs₂ tL par gMain)
  · close_bkt_df castHooksC_hooksPRNGBucketSplitPaperC castConfigEC_bucketParPaperAuthCfgEC
end EngineCast

end CastOps

section Group3
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem dynFig8SingleRed_of_ret_init {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {aIn aOut out : Ty (atomicSig ℓ Pt)} {R : CostedReduction O I G Cd .unit aIn aOut out}
    {e : Expr O [.unit] (.prod aIn R.σ)} (hInit : R.init = .ret e)
    {idA idB : IdentityKey} {adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote} :
    (dynFig8SingleRed R).eval adv ((idA, idB), ()) = R.eval adv () := by
  refine mkInitOnlyDynRed_eval R (dynPureAuxInit R.init) R rfl idA idB () ?_ rfl rfl adv
  rw [hInit]
  simp only [dynPureAuxInit, Comp.renameM, Comp.eval, Expr.eval, Expr.v0, Env.get, pure_bind]
  rw [Expr.renameM_eval e (ρ₁ := .cons () .nil)
    (fun ⦃_⦄ v => by cases v with | zero => rfl | succ w => nomatch w)]

private theorem dynFig8SingleRed_compileSmAtomic_eval (ℓ : ℕ) (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (R) (idA idB : IdentityKey) (adv : Unit → _) :
    (dynFig8SingleRed
      (compileSmAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam R)).eval
        adv ((idA, idB), ()) =
      (compileSmAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam R).eval adv () := by
  unfold compileSmAtomic guardRed; split_ifs
  · rw [dynFig8SingleRed_compilePureAuxRed_eq]
    apply dynPureAuxRed_eval_same <;> first
      | exact fig8SplitIn_eval ℓ Pt C Dh encPt encT (idsOf idA idB) lam | rfl
  · exact dynFig8SingleRed_of_ret_init rfl

private theorem dynFig8SingleRed_compileSmDFAtomic_eval (ℓ : ℕ) (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (R) (idA idB : IdentityKey) (adv : Unit → _) :
    (dynFig8SingleRed
      (compileSmDFAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam R)).eval
        adv ((idA, idB), ()) =
      (compileSmDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam R).eval adv () := by
  unfold compileSmDFAtomic guardRed; split_ifs
  · rw [dynFig8SingleRed_compilePureAuxRed_eq]
    apply dynPureAuxRed_eval_same <;> first
      | exact fig8SplitIn_eval ℓ Pt C Dh encPt encT (idsOf idA idB) lam | rfl
  · exact dynFig8SingleRed_of_ret_init rfl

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

private abbrev castFig8R {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι κ : Type} {T : OracleSpec ι} {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} {B0 : ℕ}
    {I₁ : Iface (ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × Plain ℓ)
        (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)) T}
    {G : OracleSpec κ} {C₁ : GameCodec _ G} (idA idB : IdentityKey)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
      I₁ G C₁ .unit .unit .bool .bool) :
    CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT
      (idsOf defaultIdKey defaultIdKey) lam B0) I₁ G C₁ .unit .unit .bool .bool :=
  castCkaR
    (fsIS₁ := (fsAtomicB C ℓ encT (idsOf idA idB) B0).initSender)
    (fsIR₁ := (fsAtomicB C ℓ encT (idsOf idA idB) B0).initReceiver)
    (fsS₁ := (fsAtomicB C ℓ encT (idsOf idA idB) B0).send)
    (fsR₁ := (fsAtomicB C ℓ encT (idsOf idA idB) B0).receive)
    (fsIS₂ := (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0).initSender)
    (fsIR₂ := (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0).initReceiver)
    (fsS₂ := (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0).send)
    (fsR₂ := (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0).receive) R

section ShallowAtomic
variable {ℓ : ℕ} {ι κ : Type} {T : OracleSpec ι} {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} {B0 : ℕ}
  {I₁ : Iface (ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
      (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
      (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × Plain ℓ)
      (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)) T}
  {I₂ : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ}
  {C₁ : GameCodec _ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}
  (idA idB : IdentityKey)
  (sM : (s : I₁.smp.Samp) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
      [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
  (qM : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
      [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))
  (adAIn : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.unit] .unit)
  (adQ : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [C₂.Q] (mapTy (fSortCKA ℓ Pt) C₁.Q))
  (adR : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [mapTy (fSortCKA ℓ Pt) C₁.R, C₂.Q] C₂.R)
  (adAOut : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.bool] .bool)
  (adOut : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.bool] .bool)
  (dfltR : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] C₂.R)
  (dfltOut : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] .bool)
  (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT
    (idsOf defaultIdKey defaultIdKey) lam B0) I₁ G C₁ .unit .unit .bool .bool)
  (R_id : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
    I₁ G C₁ .unit .unit .bool .bool)

omit [SampleableType Pt] in
private theorem compilePureAuxComp_castCkaC_fig8 {Δ u}
    (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0) I₁ Δ u) :
    (compilePureAuxComp
        (M := PureAuxBundle.mk (O₁ := fig8CkaOpsShallow ℓ Pt C Dh encPt encT
            (idsOf defaultIdKey defaultIdKey) lam B0) (fSortCKA ℓ Pt)
          (ckaOpMacro ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0) sM qM)
        (castCkaC (fsIS₁ := (fsAtomicB C ℓ encT (idsOf idA idB) B0).initSender)
          (fsIR₁ := (fsAtomicB C ℓ encT (idsOf idA idB) B0).initReceiver)
          (fsS₁ := (fsAtomicB C ℓ encT (idsOf idA idB) B0).send)
          (fsR₁ := (fsAtomicB C ℓ encT (idsOf idA idB) B0).receive)
          (fsIS₂ := (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0).initSender)
          (fsIR₂ := (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0).initReceiver)
          (fsS₂ := (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0).send)
          (fsR₂ := (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0).receive) c) :
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
          (Computational.Proofs.ReductionDsl.MacroLift.mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Δ)
          (mapTy (fSortCKA ℓ Pt) u)) =
      compilePureAuxComp
        (M := PureAuxBundle.mk (O₁ := fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
          (fSortCKA ℓ Pt) (ckaOpMacro ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0) sM qM) c :=
  compilePureAuxComp_castCkaC
    (fsIS₁ := (fsAtomicB C ℓ encT (idsOf idA idB) B0).initSender)
    (fsIR₁ := (fsAtomicB C ℓ encT (idsOf idA idB) B0).initReceiver)
    (fsS₁ := (fsAtomicB C ℓ encT (idsOf idA idB) B0).send)
    (fsR₁ := (fsAtomicB C ℓ encT (idsOf idA idB) B0).receive)
    (fsIS₂ := (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0).initSender)
    (fsIR₂ := (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0).initReceiver)
    (fsS₂ := (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0).send)
    (fsR₂ := (fsAtomicB C ℓ encT (idsOf defaultIdKey defaultIdKey) B0).receive)
    (fSortCKA ℓ Pt) (ckaOpMacro ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0)
    (ckaOpMacro ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0)
    (ckaOpMacro_idOf_eq (ℓ := ℓ) C Dh encPt encT (idsOf defaultIdKey defaultIdKey)
      (idsOf idA idB) lam B0) sM qM c

private theorem compilePureAuxRed_congr_mk
    {S₁ S₂ : Sig} {O₁ O₁' : Ops S₁} {O₂ : Ops S₂} {ι κ : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {G : OracleSpec κ}
    {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G} {auxT : Ty S₂}
    {fSort : S₁.Base → Ty S₂}
    {opM₁ : ∀ o, Expr O₂ [mapTy fSort (O₁.dom o), auxT] (mapTy fSort (O₁.cod o))}
    {opM₂ : ∀ o, Expr O₂ [mapTy fSort (O₁'.dom o), auxT] (mapTy fSort (O₁'.cod o))}
    {sM : ∀ s, Comp O₂ I₂ [mapTy fSort (I₁.smp.sDom s), auxT] (mapTy fSort (I₁.smp.sTy s))}
    {qM : ∀ g, Comp O₂ I₂ [mapTy fSort (I₁.dom g), auxT] (mapTy fSort (I₁.cod g))}
    {rIn₁ aIn₁ aOut₁ out₁ : Ty S₁} {rIn₂ aIn₂ aOut₂ out₂ : Ty S₂}
    (A : PureAuxAdapters fSort O₂ C₁ C₂ auxT rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (σ : Ty S₁)
    (i₁ : Comp O₁ I₁ [rIn₁] (.prod aIn₁ σ))
    (h₁ : Comp O₁ I₁ [σ, C₁.Q] (.prod C₁.R σ))
    (f₁ : Comp O₁ I₁ [σ, aOut₁] out₁)
    (i₂ : Comp O₁' I₁ [rIn₁] (.prod aIn₁ σ))
    (h₂ : Comp O₁' I₁ [σ, C₁.Q] (.prod C₁.R σ))
    (f₂ : Comp O₁' I₁ [σ, aOut₁] out₁)
    (hi : (compilePureAuxComp (PureAuxBundle.mk fSort opM₁ sM qM) i₁ :
        Comp O₂ I₂ (Computational.Proofs.ReductionDsl.MacroLift.mapCtx fSort auxT [rIn₁])
          (mapTy fSort (.prod aIn₁ σ))) =
      compilePureAuxComp (PureAuxBundle.mk fSort opM₂ sM qM) i₂)
    (hh : (compilePureAuxComp (PureAuxBundle.mk fSort opM₁ sM qM) h₁ :
        Comp O₂ I₂ (Computational.Proofs.ReductionDsl.MacroLift.mapCtx fSort auxT [σ, C₁.Q])
          (mapTy fSort (.prod C₁.R σ))) =
      compilePureAuxComp (PureAuxBundle.mk fSort opM₂ sM qM) h₂)
    (hf : (compilePureAuxComp (PureAuxBundle.mk fSort opM₁ sM qM) f₁ :
        Comp O₂ I₂ (Computational.Proofs.ReductionDsl.MacroLift.mapCtx fSort auxT [σ, aOut₁])
          (mapTy fSort out₁)) =
      compilePureAuxComp (PureAuxBundle.mk fSort opM₂ sM qM) f₂) :
    compilePureAuxRed (PureAuxBundle.mk fSort opM₁ sM qM) A ⟨σ, i₁, h₁, f₁⟩ =
      compilePureAuxRed (PureAuxBundle.mk fSort opM₂ sM qM) A ⟨σ, i₂, h₂, f₂⟩ := by
  dsimp only [compilePureAuxRed]
  exact mkCostedReduction_eq (by rw [hi]) (by rw [hh]) (by rw [hf])

omit [SampleableType Pt] in
private theorem compilePureAuxRed_castFig8R :
    compilePureAuxRed
      (PureAuxBundle.mk (fSortCKA ℓ Pt)
        (ckaOpMacro ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0) sM qM)
      ({ splitIn := fig8SplitIn ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam
         adaptAIn := adAIn, adaptQ := adQ, adaptR := adR, adaptAOut := adAOut, adaptOut := adOut } :
        PureAuxAdapters (fSortCKA ℓ Pt) (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂
          (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
      (castFig8R idA idB R_id) =
    compilePureAuxRed
      (PureAuxBundle.mk (fSortCKA ℓ Pt)
        (ckaOpMacro ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0) sM qM)
      ({ splitIn := fig8SplitIn ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam
         adaptAIn := adAIn, adaptQ := adQ, adaptR := adR, adaptAOut := adAOut, adaptOut := adOut } :
        PureAuxAdapters (fSortCKA ℓ Pt) (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂
          (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool) R_id := by
  rcases R_id with ⟨σ, i, h, f⟩
  exact compilePureAuxRed_congr_mk _ σ _ _ _ i h f
    (compilePureAuxComp_castCkaC_fig8 (B0 := B0) idA idB sM qM i)
    (compilePureAuxComp_castCkaC_fig8 (B0 := B0) idA idB sM qM h)
    (compilePureAuxComp_castCkaC_fig8 (B0 := B0) idA idB sM qM f)

omit [SampleableType Pt] in
private theorem eval_compileAtomic_of_castCkaR (hCast : castFig8R idA idB R_id = R₀)
    (adv : Unit → _) :
    (dynFig8SingleRed (guardRed (ℓ < 10 ^ 6)
      (compilePureAuxRed
        (PureAuxBundle.mk (fSortCKA ℓ Pt)
          (ckaOpMacro ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0) sM qM)
        ({ splitIn := fig8SplitIn ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam
           adaptAIn := adAIn, adaptQ := adQ, adaptR := adR, adaptAOut := adAOut, adaptOut := adOut } :
          PureAuxAdapters (fSortCKA ℓ Pt) (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂
            (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool) R₀)
      .unit dfltR dfltOut)).eval adv ((idA, idB), ()) =
    (guardRed (ℓ < 10 ^ 6)
      (compilePureAuxRed
        (PureAuxBundle.mk (fSortCKA ℓ Pt)
          (ckaOpMacro ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0) sM qM)
        ({ splitIn := fig8SplitIn ℓ Pt C Dh encPt encT (idsOf idA idB) lam
           adaptAIn := adAIn, adaptQ := adQ, adaptR := adR, adaptAOut := adAOut, adaptOut := adOut } :
          PureAuxAdapters (fSortCKA ℓ Pt) (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂
            (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool) R_id)
      .unit dfltR dfltOut).eval adv () := by
  subst hCast
  unfold guardRed; split_ifs
  · rw [compilePureAuxRed_castFig8R (B0 := B0) idA idB sM qM adAIn adQ adR adAOut adOut R_id,
      dynFig8SingleRed_compilePureAuxRed_eq]
    apply dynPureAuxRed_eval_same <;> first
      | exact fig8SplitIn_eval ℓ Pt C Dh encPt encT (idsOf idA idB) lam | rfl
  · exact dynFig8SingleRed_of_ret_init rfl

omit [SampleableType Pt] in
private theorem isFig8SinglePair_of_compile (hCast : castFig8R idA idB R_id = R₀)
    (hh : (Comp.ret (I := I₂) (Γ := [.unit, C₂.Q])
      (Expr.pair (Expr.wkClosed dfltR) .unit)).cost ≤ 10)
    (hf : (Comp.ret (I := I₂) (Γ := [.unit, .bool]) (Expr.wkClosed dfltOut)).cost ≤ 10) :
    IsFig8SinglePair idA idB
      (guardRed (ℓ < 10 ^ 6)
        (compilePureAuxRed
          (PureAuxBundle.mk (fSortCKA ℓ Pt)
            (ckaOpMacro ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam B0) sM qM)
          ({ splitIn := fig8SplitIn ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam
             adaptAIn := adAIn, adaptQ := adQ, adaptR := adR, adaptAOut := adAOut, adaptOut := adOut } :
            PureAuxAdapters (fSortCKA ℓ Pt) (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂
              (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool) R₀)
        .unit dfltR dfltOut)
      (guardRed (ℓ < 10 ^ 6)
        (compilePureAuxRed
          (PureAuxBundle.mk (fSortCKA ℓ Pt)
            (ckaOpMacro ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0) sM qM)
          ({ splitIn := fig8SplitIn ℓ Pt C Dh encPt encT (idsOf idA idB) lam
             adaptAIn := adAIn, adaptQ := adQ, adaptR := adR, adaptAOut := adAOut, adaptOut := adOut } :
            PureAuxAdapters (fSortCKA ℓ Pt) (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂
              (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool) R_id)
        .unit dfltR dfltOut) := by
  subst hCast
  unfold guardRed; split_ifs
  · rw [compilePureAuxRed_castFig8R (B0 := B0) idA idB sM qM adAIn adQ adR adAOut adOut R_id]
    dsimp only [compilePureAuxRed]
    exact Or.inl ⟨_, _, _, _, rfl, rfl⟩
  · dsimp only [dummyRed, Expr.wkClosed]; exact Or.inr ⟨_, _, hh, hf, rfl, rfl⟩
end ShallowAtomic

local macro "mk_eval_cast" nm:ident compFn:ident : command => `(
  private theorem $nm (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
      (encT : Pt → PublicKey) (lam : Pt) (B0 : ℕ) (idA idB : IdentityKey) (R₀ R_id)
      (hCast : castFig8R idA idB R_id = R₀) (adv : Unit → _) :
      (dynFig8SingleRed ($compFn ℓ Pt C Dh encPt encT
        (idsOf defaultIdKey defaultIdKey) lam B0 R₀)).eval adv ((idA, idB), ()) =
        ($compFn ℓ Pt C Dh encPt encT (idsOf idA idB) lam B0 R_id).eval adv () :=
    eval_compileAtomic_of_castCkaR idA idB _ _ _ _ _ _ _ _ _ R₀ R_id hCast adv)

mk_eval_cast eval_cka_cast compileCkaAtomic
mk_eval_cast eval_prng_cast compilePrngAtomic
mk_eval_cast eval_fs_cast compileFsAtomic
mk_eval_cast eval_ckaDF_cast compileCkaDFAtomic
mk_eval_cast eval_prngDF_cast compilePrngDFAtomic

local macro "close_clamped_fig8" qep:ident q:ident hRaw:term : tactic =>
  `(tactic| (
    rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]; exact $hRaw ($qep + 1)
    · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds,
        clampDFRed]
      split_ifs
      · exact $hRaw (($q + 4) + 1)
      · exact dynFig8SingleRed_of_ret_init rfl))

local macro "close_fig8_pair" idA:ident idB:ident qep:ident q:ident hcast:term : tactic =>
  `(tactic| (
    rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
      exact isFig8SinglePair_of_compile $idA $idB _ _ _ _ _ _ _ _ _ _ _ ($hcast ($qep + 1))
        (by simp [Comp.cost, Expr.cost, Expr.wkClosed])
        (by simp [Comp.cost, Expr.cost, Expr.wkClosed])
    · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]; split_ifs
      · exact isFig8SinglePair_of_compile $idA $idB _ _ _ _ _ _ _ _ _ _ _ ($hcast (($q + 4) + 1))
          (by simp [Comp.cost, Expr.cost, Expr.wkClosed])
          (by simp [Comp.cost, Expr.cost, Expr.wkClosed])
      · exact Or.inr ⟨_, _, by simp [Comp.cost, Expr.cost], by simp [Comp.cost, Expr.cost],
          rfl, rfl⟩))

local macro "mk_dyn_fig8" nm:ident nmEval:ident nmOps:ident fld:ident opsLem:ident
    evalFn:term:max bs:bracketedBinder* " ; " args:ident* : command => `(
  @[expose] def $nm (ℓ : ℕ) (C : Crypto) (K : MlKem)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
      (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) $bs* :=
    dynFig8SingleRed ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh
      encPt encT decT lam qep q).fig8.$fld $args*)

  theorem $nmEval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
      (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) $bs* (adv : Unit → _) :
      ($nm (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q $args*).eval adv ((idA, idB), ()) =
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          qep q).fig8.$fld $args*).eval adv () := by
    dsimp only [$nm:term]
    revert ℓ C K idA idB Dh encPt encT decT lam qep q $args* adv
    exact $evalFn

  theorem $nmOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
      (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) $bs* :
      RedOps (fun o => fig8UnliftedOpB o = true)
        ($nm (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q $args*) :=
    redOps_dynFig8SingleRed
      ($opsLem ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q $args*))

local macro "mk_dyn_top" nm:ident nmEval:ident nmOps:ident fld:ident opsLem:ident
    evalFn:term:max bs:bracketedBinder* " ; " args:ident* : command => `(
  @[expose] def $nm (ℓ : ℕ) (C : Crypto) (K : MlKem)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
      (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) $bs* :=
    dynFig8SingleRed ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh
      encPt encT decT lam qep q).$fld $args*)

  theorem $nmEval (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
      (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) $bs* (adv : Unit → _) :
      ($nm (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q $args*).eval adv ((idA, idB), ()) =
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          qep q).$fld $args*).eval adv () := by
    dsimp only [$nm:term]
    revert ℓ C K idA idB Dh encPt encT decT lam qep q $args* adv
    exact $evalFn

  theorem $nmOps (ℓ : ℕ) (C : Crypto) (K : MlKem)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
      (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) $bs* :
      RedOps (fun o => fig8UnliftedOpB o = true)
        ($nm (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q $args*) :=
    redOps_dynFig8SingleRed
      ($opsLem ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q $args*))

local macro "mk_fig8_cast" nm:ident nmEval:ident nmOps:ident nmPair:ident fld:ident
    opsLem:ident evalCast:ident castLem:ident bs:bracketedBinder* " ; " args:ident* : command => `(
  mk_dyn_fig8 $nm $nmEval $nmOps $fld $opsLem
    (fun ℓ C _ idA idB Dh encPt encT _ lam qep q $args* adv => by
      close_clamped_fig8 qep q (fun qep' => $evalCast ℓ C Dh encPt encT lam
        ((q + 1) * (maxForwardJumps + 1)) idA idB _ _
        ($castLem _ _ (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps $args*) adv))
    $bs* ; $args*

  theorem $nmPair {ℓ : ℕ} (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
      (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) $bs* :
      IsFig8SinglePair idA idB
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
          lam qep q).fig8.$fld $args*)
        ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
          lam qep q).fig8.$fld $args*) := by
    close_fig8_pair idA idB qep q (fun qep' => $castLem _ _ (q + 1)
      ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps $args*))

mk_dyn_fig8 dynFig8ChallSim dynFig8ChallSim_eval dynFig8ChallSim_redOps challSim
  clamped_fig8_challSim_redOps
  (fun ℓ C _ idA idB Dh encPt encT _ lam _ _ adv => by
    rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily; split_ifs <;>
      (rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
       dsimp only [clampSessionCostedReductions, clampFig8CostedReds]
       exact dynFig8SingleRed_compileSmAtomic_eval ℓ C Dh encPt encT lam _ idA idB adv)) ;

mk_dyn_fig8 dynFig8PrivRedB dynFig8PrivRedB_eval dynFig8PrivRedB_redOps privRedB
  clamped_fig8_privRedB_redOps
  (fun ℓ C _ idA idB Dh encPt encT _ lam qep q _ adv => by
    close_clamped_fig8 qep q (fun _ =>
      dynFig8SingleRed_compileSmAtomic_eval ℓ C Dh encPt encT lam _ idA idB adv))
  (i : ℕ) ; i

mk_fig8_cast dynFig8RedCKAAuth dynFig8RedCKAAuth_eval dynFig8RedCKAAuth_redOps
  isFig8SinglePair_redCKAAuth redCKAAuth clamped_fig8_redCKAAuth_redOps
  eval_cka_cast cast_redCKAAuthBucketProg (tL : Option ℕ) ; tL
mk_fig8_cast dynFig8RedPRNGAuth dynFig8RedPRNGAuth_eval dynFig8RedPRNGAuth_redOps
  isFig8SinglePair_redPRNGAuth redPRNGAuth clamped_fig8_redPRNGAuth_redOps
  eval_prng_cast cast_redPRNGAuthBucketHybridProg (tL : Option ℕ) (t : ℕ) ; tL t
mk_fig8_cast dynFig8RedCKAPriv dynFig8RedCKAPriv_eval dynFig8RedCKAPriv_redOps
  isFig8SinglePair_redCKAPriv redCKAPriv clamped_fig8_redCKAPriv_redOps
  eval_cka_cast cast_redCKAPrivProg (tL : Option ℕ) (i : ℕ) ; tL i
mk_fig8_cast dynFig8RedCKAPrivU dynFig8RedCKAPrivU_eval dynFig8RedCKAPrivU_redOps
  isFig8SinglePair_redCKAPrivU redCKAPrivU clamped_fig8_redCKAPrivU_redOps
  eval_cka_cast cast_redCKAPrivUProg (tL : Option ℕ) (i : ℕ) ; tL i
mk_fig8_cast dynFig8RedPRNGPriv dynFig8RedPRNGPriv_eval dynFig8RedPRNGPriv_redOps
  isFig8SinglePair_redPRNGPriv redPRNGPriv clamped_fig8_redPRNGPriv_redOps
  eval_prng_cast cast_redPRNGPrivProg (tL : Option ℕ) (i : ℕ) ; tL i
mk_fig8_cast dynFig8RedFSPriv dynFig8RedFSPriv_eval dynFig8RedFSPriv_redOps
  isFig8SinglePair_redFSPriv redFSPriv clamped_fig8_redFSPriv_redOps
  eval_fs_cast cast_redFSPrivUniProg (i : ℕ) ; i
mk_fig8_cast dynFig8RedFSPrivCoin dynFig8RedFSPrivCoin_eval dynFig8RedFSPrivCoin_redOps
  isFig8SinglePair_redFSPrivCoin redFSPrivCoin clamped_fig8_redFSPrivCoin_redOps
  eval_fs_cast cast_redFSPrivUniCoinProg (i : ℕ) ; i

mk_dyn_top dynChallSimDF dynChallSimDF_eval dynChallSimDF_redOps challSimDF
  clamped_challSimDF_redOps
  (fun ℓ C _ idA idB Dh encPt encT _ lam _ _ adv => by
    rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily; split_ifs <;>
      (rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
       dsimp only [clampSessionCostedReductions]
       exact dynFig8SingleRed_compileSmDFAtomic_eval ℓ C Dh encPt encT lam _ idA idB adv)) ;

mk_dyn_top dynBCka dynBCka_eval dynBCka_redOps B_cka clamped_B_cka_redOps
  (fun ℓ C _ idA idB Dh encPt encT _ lam qep q tL t adv => by
    let B0 := (q + 1) * (maxForwardJumps + 1)
    have hRaw : ∀ qep',
        (dynFig8SingleRed (redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam qep' q tL t)).eval adv ((idA, idB), ()) =
          (redCKAAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf idA idB) lam qep' q tL t).eval adv () := by
      intro qep'; unfold redCKAAuthDFCasePaperAtomicProg; dsimp only []; split_ifs
      · exact eval_ckaDF_cast ℓ C Dh encPt encT lam B0 idA idB _ _
          (cast_redCKAAuthDFShiftedPaperGenProg _ _ (q + 1) B0 0 qep' maxForwardJumps
            (t - 1) 0 t) adv
      · exact eval_ckaDF_cast ℓ C Dh encPt encT lam B0 idA idB _ _
          (cast_redCKAAuthDFShiftedPaperGenProg _ _ (q + 1) B0 1 qep' maxForwardJumps
            (t - 2) t t) adv
      · exact eval_ckaDF_cast ℓ C Dh encPt encT lam B0 idA idB _ _
          (cast_redCKAAuthDFPaperProg _ _ (q + 1) B0 1 qep' maxForwardJumps tL t) adv
    close_clamped_fig8 qep q hRaw) (tL : Option ℕ) (t : ℕ) ; tL t

mk_dyn_top dynBPrng dynBPrng_eval dynBPrng_redOps B_prng clamped_B_prng_redOps
  (fun ℓ C _ idA idB Dh encPt encT _ lam qep q tL t adv => by
    let B0 := (q + 1) * (maxForwardJumps + 1)
    have hRaw : ∀ qep',
        (dynFig8SingleRed (redPRNGAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam qep' q tL t)).eval adv ((idA, idB), ()) =
          (redPRNGAuthDFCasePaperAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf idA idB) lam qep' q tL t).eval adv () := by
      intro qep'; unfold redPRNGAuthDFCasePaperAtomicProg; dsimp only []; split_ifs
      · exact eval_prngDF_cast ℓ C Dh encPt encT lam B0 idA idB _ _
          (cast_redPRNGAuthDFShiftedPaperGenProg _ _ (q + 1) B0 0 qep' maxForwardJumps
            (t - 1) t false) adv
      · exact eval_prngDF_cast ℓ C Dh encPt encT lam B0 idA idB _ _
          (cast_redPRNGAuthDFShiftedPaperGenProg _ _ (q + 1) B0 1 qep' maxForwardJumps
            (t - 2) t true) adv
      · exact eval_prngDF_cast ℓ C Dh encPt encT lam B0 idA idB _ _
          (cast_redPRNGAuthDFPaperProg _ _ (q + 1) B0 1 qep' maxForwardJumps tL t) adv
    close_clamped_fig8 qep q hRaw) (tL : Option ℕ) (t : ℕ) ; tL t

mk_dyn_top dynBCkaU dynBCkaU_eval dynBCkaU_redOps B_cka_u clamped_B_cka_u_redOps
  (fun ℓ C _ idA idB Dh encPt encT _ lam qep q tL par adv => by
    let B0 := (q + 1) * (maxForwardJumps + 1)
    have hRaw : ∀ qep',
        (dynFig8SingleRed (redCKAAuthDFPaperBucketAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam qep' q tL par)).eval adv ((idA, idB), ()) =
          (redCKAAuthDFPaperBucketAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf idA idB) lam qep' q tL par).eval adv () := by
      intro qep'; unfold redCKAAuthDFPaperBucketAtomicProg
      exact eval_ckaDF_cast ℓ C Dh encPt encT lam B0 idA idB _ _
        (cast_redCKAAuthDFPaperBucketProgGen _ _ (q + 1) B0 1 (3 + 1) qep' maxForwardJumps
          tL par) adv
    close_clamped_fig8 qep q hRaw) (tL : Option ℕ) (par : Bool) ; tL par

mk_dyn_top dynBPrngU dynBPrngU_eval dynBPrngU_redOps B_prng_u clamped_B_prng_u_redOps
  (fun ℓ C _ idA idB Dh encPt encT _ lam qep q tL par t adv => by
    let B0 := (q + 1) * (maxForwardJumps + 1)
    have hRaw : ∀ qep',
        (dynFig8SingleRed (redPRNGAuthDFPaperBucketHybridAtomicProg (Pt := Pt) Dh encPt C ℓ encT
          (idsOf defaultIdKey defaultIdKey) lam qep' q tL par t)).eval adv ((idA, idB), ()) =
          (redPRNGAuthDFPaperBucketHybridAtomicProg (Pt := Pt) Dh encPt C ℓ encT
            (idsOf idA idB) lam qep' q tL par t).eval adv () := by
      intro qep'; unfold redPRNGAuthDFPaperBucketHybridAtomicProg; dsimp only []; split_ifs
      · exact eval_prngDF_cast ℓ C Dh encPt encT lam B0 idA idB _ _
          (cast_redPRNGAuthDFPaperBucketSplitProgGen _ _
            (q + 1) B0 1 (3 + 1) qep' maxForwardJumps tL par false t) adv
      · exact eval_prngDF_cast ℓ C Dh encPt encT lam B0 idA idB _ _
          (cast_redPRNGAuthDFPaperBucketSplitProgGen _ _
            (q + 1) B0 1 (3 + 1) qep' maxForwardJumps tL par true (t - 1)) adv
      · unfold dummyPrngStage2AtomicProg
        exact eval_prngDF_cast ℓ C Dh encPt encT lam 0 idA idB _ _
          (by unfold dummyPrngDFShallowProg; rfl) adv
    close_clamped_fig8 qep q hRaw) (tL : Option ℕ) (par : Bool) (t : ℕ) ; tL par t

end Group3

end Computational.Proofs.WordRAM.Session.DynIdsCompile
