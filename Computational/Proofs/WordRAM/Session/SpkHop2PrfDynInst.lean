/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.MainSecurity.BitCodecProofs  -- proof-setup: allow-public-import lawfulBitCodec_bitVec and encode_bitVec_length appear in public Regime A/B witness theorems
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynSessionRAMReds, dynHop2PrgRedKTier1, and dynHop2PrfRedKTier1 appear in public agreement theorems
public import Computational.Proofs.WordRAM.Session.DynSessionBounded  -- proof-setup: allow-public-import dynSessionMapsAt appears in public agreement theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit  -- proof-setup: allow-public-import Hop2CoinRuntimeBounds, Hop2BaseRuntimeBounds, mkHop2CoinParamsTight, and mkHop2PtPrfParamsTight appear in public theorems
public import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim  -- proof-setup: allow-public-import v1SpkHaltedTier1 and spkHopBudgetN appear in public theorems
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.ChainLink
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK
import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit
import Computational.Proofs.WordRAM.Session.SpkHop2PrgInst
import Computational.Proofs.WordRAM.Session.SpkHop2StepTrackSOK
import Computational.Proofs.WordRAM.Session.SpkHop2WOpBound
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Dynamic `#28` & `#29` (`dynHop2PrgRedKTier1`, `dynHop2PrfRedKTier1`) `DynSessionLinkSlices` Closure & Concrete Regime A / B Witnesses (`Session/SpkHop2PrfDynInst`)

**Not trusted.** Closes both dynamic-ID Hop-2 simulation obligations required by `#61`
(`SESS-CHAIN-1`, `SC1`) and `#67` (`COMP-SESS-1`, `DynSessionLinkSlices` in
`DynSessionBounded.lean:578-592, 662-665`) with **`0` residual hypotheses**, zero file overlap with
`B49`'s static `SpkHop2PrgInst` / `SpkHop2PrfInst`, and full reuse of `B49`'s `SpkHop2*` `SessOK` +
`SpkHop2WOpBound` infrastructure:

1. **Dynamic inline-`.ptEq` parameter builders (`§1`)**:
   * `dynHop2PrgParamsTier1` (`mkHop2CoinParamsTight` on `dynHop2PrgRedKTier1`, matching
     `DynSessionLinkSlices.hop2PrgParams` directly).
   * `dynHop2PrfParamsTier1` (`mkHop2PtPrfParamsTight` on `dynHop2PrfRedKTier1`, matching
     `DynSessionLinkSlices.hop2PrfParams` directly).
2. **Dynamic `size`, phase-`cost`, game-query, and `wOpSampNonPtEq` bounds (`§2`)**:
   * `dynPatchInitOnlyRed_size_le`, `dynHop2PrgRedKTier1_size_and_costs`,
     `dynHop2PrfRedKTier1_size_and_costs`, `dynHop2PrfRedKTier1_totalQueries_le`,
     `dynHop2PrgRedKTier1_wOpSampNonPtEq_le`, `dynHop2PrfRedKTier1_wOpSampNonPtEq_le`.
3. **Dynamic `noPtEqC` preservation & `Hop2{Coin,Base}RuntimeBounds` (`§3`)**:
   * Transfers `B49`'s `ok_hop2InitBodyTrackC` / `ok_hop2InitPrfTrackC` across `dynPatchInitOnlyRed`
     via `sess{Coin,Base}TightRuntimeBounds_dynPatchInitOnlyRed` + `unqueryPtEqC_liftReC_of_noPtEqC`,
     and combines with `B49`'s `ok_hop2StepTrackC` + `ok_hop2Finish` (`handle` and `finish` are
     unchanged by `dynPatchInitOnlyRed`) to discharge `dynHop2PrgRedKTier1_runtimeBounds` and
     `dynHop2PrfRedKTier1_runtimeBounds`.
4. **Zero-residual dynamic `PrgEq` / `AdvEq` closures (`§4`)**:
   * `dynHop2PrgRedKTier1_compileCoin` & `dynSessionMapsAt_hop2PrgRedK_agree`
     (`DynSessionLinkSlices.agree_rest` line `662-663`).
   * `dynHop2PrfRedKTier1_compileAdv` & `dynSessionMapsAt_hop2PrfRedK_agree`
     (`DynSessionLinkSlices.agree_rest` line `664-665`).
   * `dynSessionMapsAt_hop2_both_agree` (joint `PrgEq ∧ AdvEq` on a single `dynSessionMapsAt`
     instantiating both `dynHop2PrgParamsTier1` and `dynHop2PrfParamsTier1`).
5. **Named concrete `Pt := BitVec 256` Regime A (`ℓ = 999999` & `ℓ = 256`) and Regime B
   (`w = 192, n = 2 ^ 130, ℓ = 999999`) witnesses (`§5`)**:
   * `spkHop2PrfDynInst_regimeA_witness`, `spkHop2PrfDynInst_regimeA_256_witness`, and
     `spkHop2PrfDynInst_regimeB_witness` (`0` propositional hypotheses, zero `ramWireMax`),
     discharging both `Hop2CoinRuntimeBounds` and `Hop2BaseRuntimeBounds` and instantiating
     `compileHop2Prg_runCoin`, `compileHop2Prf_runAdv`, `dynSessionMapsAt_hop2PrgRedK_agree`, and
     `dynSessionMapsAt_hop2PrfRedK_agree`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes SessAdv evalSpkSwapPrfHybrid evalSpkSwapPrgHybrid spkHopBudgetN
  spkSwapHybridCount)
open CryptoVerification.E2E.RAM (PtPrfG SessG SessPrimArgs gameOf runAdv runCoin sessionRAMTimeMax
  sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp B BV256 Comp CostedReduction Env Expr GameCodec GhostStT Iface Ops
  PtT Sig Ty Var atomicPureOps atomicSessionOps atomicSig bits coinOnlyIface e2eSessionCodec
  extractPtPrfBaseIface extractPtPrfIface smQT smRT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 liftExpr liftTy
  renComp renExpr sessGroupOp sessPureOp sessSpqrKemOp wk1Comp wk1Expr)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (hop2GameTrackRed
  size_hop2StepTrackC spkHop2PrfProgHaltedReal spkHop2PrfProgHaltedTier1
  spkHop2PrgProgHaltedReal spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (cost_hop2InitBodyTrackC
  cost_hop2InitPrfTrackC hop2HaltedStTy hop2InitBodyTrackC hop2InitPrfTrackC hop2StepTrackC
  hstBase hstMk queries_hop2InitPrfTrackC queries_hop2StepTrackC size_hop2InitBodyTrackC_le
  size_hop2InitPrfTrackC_le)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE
  initV1BraidStAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (dummyBoolSessionRed_totalQueries
  idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (auxBad auxMk compCoinToPrf
  draw256Coin drawBoolCoin hop2ChallTy hop2InitAliceE2EE hop2InitGsE2EE prfOracleMode prgCoinMode
  sGroupOp sPureOp stAux stMk)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE liftRed
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_hop2PrfRedK_of_lt
  mkSpkCostedRedsHalted_hop2PrgRedK_of_lt qepClamp)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv appendEnv_get_wkBotVar
  defaultIdKey dynExtOps dynIdKeyE dynInTy elimDynComp elimDynExpr elimDynExpr_eval instDynComp
  instDynComp_liftStaticC instDynExpr instDynExpr_liftStaticE liftStaticC liftStaticE noLIdsC
  noLIdsE pureOpLiftSession ren2 wkBotVar)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrfRedKTier1
  dynHop2PrfRedKTier1_eval dynHop2PrfRedKTier1_totalCost_le dynHop2PrgRedKTier1
  dynHop2PrgRedKTier1_eval dynHop2PrgRedKTier1_totalCost_le dynPatchInitOnlyRed elimDynInitOnlyRed
  instDynExpr_patchIdsInExpr_of_noIdPairLet liftRed_dynHop2PrfRedKTier1_totalQueries_eq
  liftRed_dynHop2PrgRedKTier1_totalQueries_eq mkInitOnlyDynRed noLIdsC_patchIdsInComp
  noLIdsE_patchIdsInExpr patchIdPairBound patchIdPairExpr patchIdPairFst patchIdsInComp
  patchIdsInExpr redOps_dynPatchInitOnlyRed valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS dynSessionRAMReds)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynPatchInitOnlyRed_totalQueries_eq
  dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK compFitsW_renameM dynX_renameM wireEval_renameM)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb dropSamplePtC isSamplePt
  liftSessBaseRed liftSessBaseRed_totalQueries liftSessCoinBaseRed liftSessCoinBaseRed_totalQueries
  noSamp noSamplePt_sessCoinPt_liftC noSamplePt_sessPt_liftC ptStbl ptStblC sessBaseIface
  sessBaseReSampFn sessCoinBaseIface sessCoinBaseReSampFn sessCoinPtIface sessPtIface sessTblC
  withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq PrgEq)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessOkOpB)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams
  compileSessBaseAdv compileSessCoinBase extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK (Hop2Reach embedAtomicSmp_empty_eq
  fits_of_lt64 hop2PrfModeCerts hop2PrgModeCerts hop2_fits_bundle ok_hop2Finish
  ok_hop2InitBodyTrackC ok_hop2InitPrfTrackC valFitsW_smQT)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit (noPtEqC_renameM noPtEqE_liftExpr
  noPtEqE_renameM renComp_eq_renameM wk1Expr_eq_renameM)
open Computational.Proofs.WordRAM.Session.SpkHop2PrgInst (drSimFullCerts_inst
  hop2RecvExprCerts_inst hop2_wire4096_fit)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (Hop2BaseRuntimeBounds
 Hop2CoinRuntimeBounds Hop2LiftCtx compileHop2Prf_runAdv compileHop2Prg_runCoin
 hop2BaseRuntimeBounds_of_sessOK hop2CoinLiftCtx hop2CoinRuntimeBounds_of_sessOK hop2PtPrfLiftCtx
 mkHop2CoinParamsTight mkHop2PtPrfParamsTight noPtEqC ptEqTagBase? ptEqTagCoin? unqueryPtEqC
 unqueryPtEqC_liftReC_of_noPtEqC unqueryPtEqR wOpSampNonPtEq)
open Computational.Proofs.WordRAM.Session.SpkHop2StepTrackSOK (ok_hop2StepTrackC)
open Computational.Proofs.WordRAM.Session.SpkHop2WOpBound (
  v1SpkHaltedTier1_hop2PrfRedK_wOpSampNonPtEq_le v1SpkHaltedTier1_hop2PrgRedK_wOpSampNonPtEq_le)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (
  v1SpkHaltedTier1_hop2PrfRedK_redOps_spqrSplit v1SpkHaltedTier1_hop2PrfRedK_size_and_costs
  v1SpkHaltedTier1_hop2PrgRedK_redOps_spqrSplit v1SpkHaltedTier1_hop2PrgRedK_size_and_costs)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (noPtEqE noSamp_liftC_local
  sessBasePtPrf_gsuppFiniteAll_tight sessCoinBase_gsuppFiniteAll_tight
  spkFlatInputTy2048_dynInTy_bv256 spkFlatInputTy2048_dynInTy_hop2Chall spkTight_transfer_init)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessXF spkSessXI spkSessXS)

namespace Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst

/-! ## §1. Concrete Dynamic `SessCoinBaseRedParams` & `SessBaseRedParams` Builders (`#28` & `#29`) -/

/-- Concrete inline-`.ptEq` `SessCoinBaseRedParams` for `dynHop2PrgRedKTier1 … j` at `B = 35`,
matching `DynSessionLinkSlices.hop2PrgParams` (`DynSessionBounded.lean:578-584`). -/
@[expose] def dynHop2PrgParamsTier1 {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q j : ℕ) :
    SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
  mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q
    (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)

/-- Concrete inline-`.ptEq` `SessBaseRedParams` for `dynHop2PrfRedKTier1 … j` at `B = 35`,
matching `DynSessionLinkSlices.hop2PrfParams` (`DynSessionBounded.lean:585-592`). -/
@[expose] def dynHop2PrfParamsTier1 {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q j : ℕ) :
    SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) :=
  mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)

/-! ## §2. Dynamic `size`, Phase-`cost`, Game-Query, and `wOpSampNonPtEq` Bounds -/

section DynSizeCostAndQueryBounds

private theorem bits_pos_local (n : ℕ) : 1 ≤ bits n := by
  unfold bits; omega

private theorem expr_size_pos {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : 1 ≤ e.size := by
  induction e with
  | nat n => dsimp only [Expr.size]; exact bits_pos_local n
  | _ => simp only [Expr.size]; omega

private theorem liftStaticE_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      (liftStaticE e).size = e.size := by
  intro Γ t e; induction e <;> simp [liftStaticE, Expr.size, *]

private theorem liftStaticC_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      (liftStaticC c).size = c.size := by
  intro Γ t c; induction c <;> simp [liftStaticC, Comp.size, liftStaticE_size, *]

private theorem patchIdPairBound_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {v₁ v₂ r : Ty (atomicSig ℓ Pt)}
    (k₁ : Expr O Γ v₁) (k₂ : Expr O Γ v₂) (restE : Expr O Γ r) :
    ∀ a', patchIdPairBound k₁ k₂ restE = some a' →
      a'.size ≤ 18 * (.pair (.pair k₁ k₂) restE : Expr O Γ _).size := by
  cases v₁ with
  | base b₁ =>
    cases b₁ with
    | idKey =>
      cases v₂ with
      | base b₂ =>
        cases b₂ with
        | idKey =>
          intro a' ha'
          cases ha'
          have hs1 := expr_size_pos k₁
          have hs2 := expr_size_pos k₂
          simp only [dynIdKeyE, Expr.size, liftStaticE_size, dynExtOps]
          omega
        | _ => intro _ h; cases h
      | _ => intro _ h; cases h
    | _ => intro _ h; cases h
  | _ => intro _ h; cases h

private theorem patchIdPairExpr_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)} (a : Expr O Γ u) :
    ∀ a', patchIdPairExpr a = some a' → a'.size ≤ 18 * a.size := by
  cases a with
  | pair p restE =>
    cases p with
    | pair k₁ k₂ => exact patchIdPairBound_size k₁ k₂ restE
    | _ => intro _ h; cases h
  | _ => intro _ h; cases h

private theorem patchIdsInExpr_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      (patchIdsInExpr e).size ≤ 18 * e.size := by
  intro Γ t e
  induction e with
  | pair a b iha ihb =>
      simp only [patchIdsInExpr, Expr.size]; omega
  | fst a iha =>
      simp only [patchIdsInExpr, Expr.size]; omega
  | letE a b iha ihb =>
      dsimp only [patchIdsInExpr]
      cases hp : patchIdPairExpr a with
      | some a' =>
          have hs := patchIdPairExpr_size a a' hp
          simp only [Expr.size, liftStaticE_size]; omega
      | none =>
          simp only [Expr.size]; omega
  | _ =>
      simp only [patchIdsInExpr, liftStaticE_size]; omega

private theorem patchIdsInComp_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      (patchIdsInComp c).size ≤ 18 * c.size := by
  intro Γ t c
  induction c with
  | ret e =>
      have hs := patchIdsInExpr_size e
      simp only [patchIdsInComp, Comp.size]; omega
  | bind c k ihc ihk =>
      simp only [patchIdsInComp, Comp.size]; omega
  | _ =>
      simp only [patchIdsInComp, liftStaticC_size]; omega

private theorem elimDynExpr_size_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) (h : noLIdsE e = true) :
    (elimDynExpr L e).size ≤ e.size := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp [elimDynExpr, Expr.size]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
      simp only [noLIdsE] at h; have := ih h; simp only [elimDynExpr, Expr.size]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb | tget a b iha ihb
  | letE a b iha ihb =>
      simp only [noLIdsE, Bool.and_eq_true] at h
      have := iha h.1; have := ihb h.2
      simp only [elimDynExpr, Expr.size]; omega
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
      simp only [noLIdsE, Bool.and_eq_true] at h
      have := iha h.1.1; have := ihb h.1.2; have := ihc h.2
      simp only [elimDynExpr, Expr.size]; omega
  | op o a ih =>
      rcases o with o | (_ | _)
      · simp only [noLIdsE] at h; have := ih h; simp only [elimDynExpr, Expr.size]; omega
      · simp only [noLIdsE] at h
        have := ih h
        cases ‹Bool› <;>
          simp only [elimDynExpr, ↓reduceIte, Bool.false_eq_true, Expr.size, dynExtOps] <;>
          omega
      · simp only [noLIdsE] at h; exact nomatch h

private theorem elimDynComp_size_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (L : PureOpLift ℓ Pt O) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (h : noLIdsC c = true) :
    (elimDynComp L c).size ≤ c.size := by
  induction c with
  | ret e =>
      have := elimDynExpr_size_le_of_noLIds L e h
      simp only [elimDynComp, Comp.size]; omega
  | sample _ e | query _ e =>
      have := elimDynExpr_size_le_of_noLIds L e h
      simp only [elimDynComp, Comp.size]; omega
  | bind c k ihc ihk =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := ihc h.1; have := ihk h.2
      simp only [elimDynComp, Comp.size]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := elimDynExpr_size_le_of_noLIds L b h.1.1
      have := ihc h.1.2; have := ihd h.2
      simp only [elimDynComp, Comp.size]; omega
  | iter n e body ih | findM n e body ih | anyM n e body ih | mapM n e body ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := elimDynExpr_size_le_of_noLIds L e h.1
      have := ih h.2
      simp only [elimDynComp, Comp.size]; omega
  | consumeFirstM n l p mk ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := elimDynExpr_size_le_of_noLIds L l h.1.1
      have := ih h.1.2
      have := elimDynExpr_size_le_of_noLIds L mk h.2
      simp only [elimDynComp, Comp.size]; omega
  | foldM n l z f ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := elimDynExpr_size_le_of_noLIds L l h.1.1
      have := elimDynExpr_size_le_of_noLIds L z h.1.2
      have := ih h.2
      simp only [elimDynComp, Comp.size]; omega

private theorem expr_renameM_size {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      {t : Ty S} (e : Expr O Γ t), (e.renameM ξ).size = e.size := by
  intro Γ Δ ξ t e; induction e generalizing Δ <;> simp [Expr.renameM, Expr.size, *]

private theorem comp_renameM_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      {t : Ty S} (c : Comp O I Γ t), (c.renameM ξ).size = c.size := by
  intro Γ Δ ξ t c
  induction c generalizing Δ <;> simp [Comp.renameM, Comp.size, *]

/-- Syntactic `size` and phase `cost` preservation across `dynPatchInitOnlyRed`. -/
theorem dynPatchInitOnlyRed_size_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out) :
    (dynPatchInitOnlyRed L R₀).size ≤ R₀.size + 18 * R₀.init.size + 16 ∧
    (dynPatchInitOnlyRed L R₀).handle.cost = R₀.handle.cost ∧
    (dynPatchInitOnlyRed L R₀).finish.cost = R₀.finish.cost := by
  have hNo := noLIdsC_patchIdsInComp R₀.init
  have hPsz := patchIdsInComp_size R₀.init
  have hEsz := elimDynComp_size_le_of_noLIds L (patchIdsInComp R₀.init) hNo
  refine ⟨?_, rfl, rfl⟩
  simp only [dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, CostedReduction.size,
    Comp.size, Expr.size, Expr.v0, Expr.v1, comp_renameM_size]
  omega

private theorem init_cost_le_of_dynPatchInitOnlyRed_totalCost {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out) (q c : ℕ)
    (h : (dynPatchInitOnlyRed L R₀).totalCost q ≤ R₀.totalCost q + c) :
    (dynPatchInitOnlyRed L R₀).init.cost ≤ R₀.init.cost + c := by
  dsimp only [CostedReduction.totalCost, dynPatchInitOnlyRed, elimDynInitOnlyRed,
    mkInitOnlyDynRed] at h ⊢
  omega

/-- **Exact `size` and phase-`cost` bounds on `dynHop2PrgRedKTier1 … k` (`k < spkSwapHybridCount`).** -/
theorem dynHop2PrgRedKTier1_size_and_costs {ℓ w n qep q : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {k : ℕ} (hk : k < spkSwapHybridCount) :
    let R := dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k
    R.size ≤ 2 ^ 25 ∧
      R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
      R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧
      R.finish.cost ≤ 2 ^ 22 := by
  intro R
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; omega
  have hbk : bits k ≤ 4 := (bits_mono (by omega : k ≤ 15)).trans (by decide : bits 15 ≤ 4)
  obtain ⟨_, hbq, hbq1, hbc, _⟩ :=
    Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps.session_q_and_bits_bounds hWin hW
  obtain ⟨_, _, hStatHdl, hStatFin⟩ := v1SpkHaltedTier1_hop2PrgRedK_size_and_costs (Pt := Pt)
    hWin hW hℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam hk
  dsimp only [v1SpkHaltedTier1] at hStatHdl hStatFin
  rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hk] at hStatHdl hStatFin
  let R₀ := spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
    lam ℓ q (qepClamp qep q) k
  have hEqT : R₀ = spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey
      defaultIdKey lam ℓ q (qepClamp qep q) k := by
    dsimp only [R₀]; unfold spkHop2PrgProgHaltedTier1; simp only [hℓ, hk16, and_self, ↓reduceIte]
  obtain ⟨hSz, hcS, hcF⟩ := dynPatchInitOnlyRed_size_le
    (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
  have hcI := init_cost_le_of_dynPatchInitOnlyRed_totalCost
    (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀ q 9
    (dynHop2PrgRedKTier1_totalCost_le (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k)
  have hInitSz : R₀.init.size ≤ 6000 := by
    rw [hEqT]
    exact size_hop2InitBodyTrackC_le C K Dh encPt encT decT defaultIdKey defaultIdKey lam k
  have hR₀_sz : R₀.size ≤ 7650000 := by
    rw [hEqT]
    dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed]
    have hinit_sz : (prgCoinMode.embedCoin
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
          defaultIdKey defaultIdKey lam k)).size ≤ 6000 :=
      size_hop2InitBodyTrackC_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam k
    have hstep_sz := size_hop2StepTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT lam prgCoinMode q (qepClamp qep q) k
    dsimp only [CostedReduction.size, auxBad, stAux, hstBase, Comp.size, Expr.size, Expr.v0]
    generalize (prgCoinMode.embedCoin (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT
      decT defaultIdKey defaultIdKey lam k)).size = si at hinit_sz ⊢
    generalize (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam prgCoinMode
      q (qepClamp qep q) k).size = sh at hstep_sz ⊢
    omega
  have hR₀_init_cost : R₀.init.cost ≤ 2110000 := by
    rw [hEqT]
    dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed, prgCoinMode]
    exact cost_hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT defaultIdKey defaultIdKey lam k
  dsimp only [R₀] at hSz hcI hcS hcF hInitSz hR₀_sz hR₀_init_cost
  dsimp only [R, dynHop2PrgRedKTier1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h25 : 7650000 + 18 * 6000 + 16 ≤ 2 ^ 25 := by decide
    omega
  · have h29 : 2110000 + 9 ≤ 2 ^ 29 := by decide
    nlinarith
  · rw [hcS]; exact hStatHdl
  · rw [hcF]; exact hStatFin

/-- **Exact `size` and phase-`cost` bounds on `dynHop2PrfRedKTier1 … k` (`k < spkSwapHybridCount`).** -/
theorem dynHop2PrfRedKTier1_size_and_costs {ℓ w n qep q : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {k : ℕ} (hk : k < spkSwapHybridCount) :
    let R := dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k
    R.size ≤ 2 ^ 25 ∧
      R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
      R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧
      R.finish.cost ≤ 2 ^ 22 := by
  intro R
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; omega
  have hbk : bits k ≤ 4 := (bits_mono (by omega : k ≤ 15)).trans (by decide : bits 15 ≤ 4)
  obtain ⟨_, hbq, hbq1, hbc, _⟩ :=
    Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps.session_q_and_bits_bounds hWin hW
  obtain ⟨_, _, hStatHdl, hStatFin⟩ := v1SpkHaltedTier1_hop2PrfRedK_size_and_costs (Pt := Pt)
    hWin hW hℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam hk
  dsimp only [v1SpkHaltedTier1] at hStatHdl hStatFin
  rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hk] at hStatHdl hStatFin
  let R₀ := spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
    lam ℓ q (qepClamp qep q) k
  have hEqT : R₀ = spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey
      defaultIdKey lam ℓ q (qepClamp qep q) k := by
    dsimp only [R₀]; unfold spkHop2PrfProgHaltedTier1; simp only [hℓ, hk16, and_self, ↓reduceIte]
  obtain ⟨hSz, hcS, hcF⟩ := dynPatchInitOnlyRed_size_le
    (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
  have hcI := init_cost_le_of_dynPatchInitOnlyRed_totalCost
    (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀ q 9
    (dynHop2PrfRedKTier1_totalCost_le (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k)
  have hInitSz : R₀.init.size ≤ 6100 := by
    rw [hEqT]
    exact size_hop2InitPrfTrackC_le C K Dh encPt encT decT defaultIdKey defaultIdKey lam k
  have hR₀_sz : R₀.size ≤ 7650000 := by
    rw [hEqT]
    dsimp only [spkHop2PrfProgHaltedReal]
    have hinit_sz := size_hop2InitPrfTrackC_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam k
    have hstep_sz := size_hop2StepTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT lam prfOracleMode q (qepClamp qep q) k
    dsimp only [CostedReduction.size, auxBad, stAux, hstBase, Comp.size, Expr.size, Expr.v0]
    generalize (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey
      defaultIdKey lam k).size = si at hinit_sz ⊢
    generalize (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam prfOracleMode
      q (qepClamp qep q) k).size = sh at hstep_sz ⊢
    omega
  have hR₀_init_cost : R₀.init.cost ≤ 2110100 := by
    rw [hEqT]
    dsimp only [spkHop2PrfProgHaltedReal]
    exact cost_hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT defaultIdKey defaultIdKey lam k
  dsimp only [R₀] at hSz hcI hcS hcF hInitSz hR₀_sz hR₀_init_cost
  dsimp only [R, dynHop2PrfRedKTier1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h25 : 7650000 + 18 * 6100 + 16 ≤ 2 ^ 25 := by decide
    omega
  · have h29 : 2110100 + 9 ≤ 2 ^ 29 := by decide
    nlinarith
  · rw [hcS]; exact hStatHdl
  · rw [hcF]; exact hStatFin

/-- **Unconditional `≤ q` bound on game-side `extractPtPrfIface` queries of
`dynHop2PrfRedKTier1 … k` (`k < spkSwapHybridCount`).** -/
theorem dynHop2PrfRedKTier1_totalQueries_le {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {k : ℕ} (_hk : k < spkSwapHybridCount) :
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q := by
  dsimp only [dynHop2PrfRedKTier1]
  rw [dynPatchInitOnlyRed_totalQueries_eq]
  unfold spkHop2PrfProgHaltedTier1
  split_ifs
  · dsimp only [spkHop2PrfProgHaltedReal, CostedReduction.totalQueries]
    have hi := queries_hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT defaultIdKey defaultIdKey lam k
    have hs1 : (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
        prfOracleMode q (qepClamp qep q) k).queries (fun _ => 1) (fun _ => 0) ≤ 1 :=
      queries_hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
        prfOracleMode q (qepClamp qep q) k
    change (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt)
        C K Dh encPt encT decT defaultIdKey defaultIdKey lam k).queries (fun _ => 1) (fun _ => 0) +
      q * (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
        prfOracleMode q (qepClamp qep q) k).queries (fun _ => 1) (fun _ => 0) +
      0 ≤ q
    rw [hi]
    generalize (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
      prfOracleMode q (qepClamp qep q) k).queries (fun _ => 1) (fun _ => 0) = qs at hs1 ⊢
    nlinarith
  · rw [dummyBoolSessionRed_totalQueries]
    exact Nat.zero_le q

/-- **Unconditional `spkHopBudgetN q qep ℓ` bound on lifted non-`.ptEq` primitive queries
(`wOpSampNonPtEq`) of `dynHop2PrgRedKTier1 … k` (`#28`, `k < spkSwapHybridCount`).** -/
theorem dynHop2PrgRedKTier1_wOpSampNonPtEq_le {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {k : ℕ} (hk : k < spkSwapHybridCount) :
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k)).totalQueries
      (wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
      (fun _ => 0) q ≤ spkHopBudgetN q qep ℓ := by
  rw [liftSessCoinBaseRed_totalQueries]
  have heq := liftRed_dynHop2PrgRedKTier1_totalQueries_eq (Pt := Pt) ℓ C K Dh encPt encT decT lam
    qep q k (TEmbed.inr _ _) (coinEmb (sessPrimSpec ℓ Pt)) (ptStblC ℓ Pt)
    (wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
    (fun _ => 0) q
  have hstat := v1SpkHaltedTier1_hop2PrgRedK_wOpSampNonPtEq_le (ℓ := ℓ) (Pt := Pt)
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q hk
  rw [liftSessCoinBaseRed_totalQueries] at hstat
  dsimp only [v1SpkHaltedTier1] at hstat
  rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hk] at hstat
  exact (le_of_eq heq).trans hstat

/-- **Unconditional `spkHopBudgetN q qep ℓ` bound on lifted non-`.ptEq` primitive queries
(`wOpSampNonPtEq`) of `dynHop2PrfRedKTier1 … k` (`#29`, `k < spkSwapHybridCount`).** -/
theorem dynHop2PrfRedKTier1_wOpSampNonPtEq_le {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {k : ℕ} (hk : k < spkSwapHybridCount) :
    (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k)).totalQueries
      (wOpSampNonPtEq (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      (fun _ => 0) q ≤ spkHopBudgetN q qep ℓ := by
  rw [liftSessBaseRed_totalQueries]
  have heq := liftRed_dynHop2PrfRedKTier1_totalQueries_eq (Pt := Pt) ℓ C K Dh encPt encT decT lam
    qep q k (TEmbed.primL (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
    (wOpSampNonPtEq (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
      (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
    (fun _ => 0) q
  have hstat := v1SpkHaltedTier1_hop2PrfRedK_wOpSampNonPtEq_le (ℓ := ℓ) (Pt := Pt)
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q hk
  rw [liftSessBaseRed_totalQueries] at hstat
  dsimp only [v1SpkHaltedTier1] at hstat
  rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hk] at hstat
  exact (le_of_eq heq).trans hstat

end DynSizeCostAndQueryBounds

/-! ## §3. Dynamic `noPtEqC` Preservation & `Hop2{Coin,Base}RuntimeBounds` (`#28` & `#29`) -/

section DynRuntimeBounds

private def noPtEqDynE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op (Sum.inl o) a =>
      noPtEqE (Expr.op o (.var .zero :
        Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          [(atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o] _)) && noPtEqDynE a
  | _, _, .op (Sum.inr _) a => noPtEqDynE a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noPtEqDynE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => noPtEqDynE a && noPtEqDynE b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => noPtEqDynE a && noPtEqDynE b && noPtEqDynE c

private def noPtEqDynC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => noPtEqDynE e
  | _, _, .bind c k => noPtEqDynC c && noPtEqDynC k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      noPtEqDynE b && noPtEqDynC c && noPtEqDynC d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      noPtEqDynE e && noPtEqDynC b
  | _, _, .consumeFirstM _ l p mk => noPtEqDynE l && noPtEqDynC p && noPtEqDynE mk
  | _, _, .foldM _ l z f => noPtEqDynE l && noPtEqDynE z && noPtEqDynC f

private theorem noPtEqDynE_liftStaticE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ t} (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      noPtEqDynE (liftStaticE e) = noPtEqE e := by
  intro Γ t e
  induction e with
  | op o a ih =>
      dsimp only [liftStaticE, noPtEqDynE, noPtEqE]
      rw [Bool.and_true, ih]
  | _ => simp [liftStaticE, noPtEqDynE, noPtEqE, *]

private theorem noPtEqDynC_liftStaticC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ t} (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t),
      noPtEqDynC (liftStaticC c) = noPtEqC c := by
  intro Γ t c
  induction c <;> simp [liftStaticC, noPtEqDynC, noPtEqC, noPtEqDynE_liftStaticE, *]

private theorem noPtEqDynE_patchIdPairBound {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {v₁ v₂ r : Ty (atomicSig ℓ Pt)}
    (k₁ : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ v₁)
    (k₂ : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ v₂)
    (restE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ r)
    (hrest : noPtEqE restE = true) :
    ∀ a', patchIdPairBound k₁ k₂ restE = some a' → noPtEqDynE a' = true := by
  cases v₁ with
  | base b₁ =>
    cases b₁ with
    | idKey =>
      cases v₂ with
      | base b₂ =>
        cases b₂ with
        | idKey =>
          intro a' ha'
          cases ha'
          simp [dynIdKeyE, noPtEqDynE, noPtEqDynE_liftStaticE, hrest]
        | _ => intro _ h; cases h
      | _ => intro _ h; cases h
    | _ => intro _ h; cases h
  | _ => intro _ h; cases h

private theorem noPtEqDynE_patchIdsInExpr {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ t} (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      noPtEqE e = true → noPtEqDynE (patchIdsInExpr e) = true := by
  intro Γ t e
  induction e with
  | pair a b iha ihb =>
      intro h
      simp only [noPtEqE, Bool.and_eq_true] at h
      simp [patchIdsInExpr, noPtEqDynE, iha h.1, ihb h.2]
  | fst a iha =>
      intro h
      simp [patchIdsInExpr, noPtEqDynE, iha h]
  | letE a b iha ihb =>
      intro h
      simp only [noPtEqE, Bool.and_eq_true] at h
      dsimp only [patchIdsInExpr]
      cases hp : patchIdPairExpr a with
      | none =>
          simp [noPtEqDynE, iha h.1, ihb h.2]
      | some a' =>
          have ha' : noPtEqDynE a' = true := by
            cases a with
            | pair p restE =>
              cases p with
              | pair k₁ k₂ =>
                have hr : noPtEqE restE = true := by
                  simp only [noPtEqE, Bool.and_eq_true] at h; exact h.1.2
                exact noPtEqDynE_patchIdPairBound k₁ k₂ restE hr a' hp
              | _ => cases hp
            | _ => cases hp
          simp [noPtEqDynE, ha', noPtEqDynE_liftStaticE, h.2]
  | _ =>
      intro h
      simpa only [patchIdsInExpr, noPtEqDynE_liftStaticE] using h

private theorem noPtEqDynC_patchIdsInComp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ t} (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t),
      noPtEqC c = true → noPtEqDynC (patchIdsInComp c) = true := by
  intro Γ t c
  induction c with
  | ret e =>
      intro h; exact noPtEqDynE_patchIdsInExpr e h
  | bind c k ihc ihk =>
      intro h
      simp only [noPtEqC, Bool.and_eq_true] at h
      simp [patchIdsInComp, noPtEqDynC, ihc h.1, ihk h.2]
  | _ =>
      intro h
      simpa only [patchIdsInComp, noPtEqDynC_liftStaticC] using h

private theorem noPtEqE_elimDynExpr {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ t} (e : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t),
      noPtEqE (elimDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) e) =
        noPtEqDynE e := by
  intro Γ t e
  induction e with
  | op o a ih =>
      rcases o with o | (isB | odd)
      · dsimp only [elimDynExpr, noPtEqDynE, noPtEqE]
        rw [Bool.and_true, ih]
      · cases isB <;> simp [elimDynExpr, noPtEqDynE, noPtEqE, ih]
      · dsimp only [elimDynExpr, noPtEqDynE, noPtEqE]
        rw [ih]
        cases odd <;> simp [pureOpLiftSession, noPtEqE,
          Computational.Proofs.WordRAM.Session.SpkSessOKLib.isPtEqOp]
  | _ => simp [elimDynExpr, noPtEqDynE, noPtEqE, *]

private theorem noPtEqC_elimDynComp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ t} (c : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) I Γ t),
      noPtEqC (elimDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) c) =
        noPtEqDynC c := by
  intro Γ t c
  induction c <;> simp [elimDynComp, noPtEqDynC, noPtEqC, noPtEqE_elimDynExpr, *]

/-- `dynPatchInitOnlyRed` preserves `noPtEqC = true` on `.init`. -/
theorem noPtEqC_dynPatchInitOnlyRed_init {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      I G Cd rIn aIn aOut out)
    (hno : noPtEqC R₀.init = true) :
    noPtEqC
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀).init = true := by
  dsimp only [dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, noPtEqC, noPtEqE,
    Expr.v0, Expr.v1]
  rw [noPtEqC_renameM, noPtEqC_elimDynComp]
  simp [noPtEqDynC_patchIdsInComp R₀.init hno]

private theorem noPtEqC_hop2InitBodyTrackC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    (idA idB : IdentityKey) (lam : Pt) (j : ℕ) :
    noPtEqC (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam j) =
      true := by
  let Γ6 : List (Ty (atomicSig ℓ Pt)) :=
    [BV256, BV256, BV256, BV256, BV256, .bool, .prod BV256 (hop2ChallTy ℓ Pt)]
  let ck1E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ6 BV256 :=
    if j = 0 then .snd (.snd .v6) else .v0
  let initArgE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ6 _ :=
    .pair .v5 (.pair .v3 (.pair (.pair (sPureOp (.bv256Lit 0) .unit) ck1E)
      (.pair .v4 (.pair .v2 .v1))))
  have hno_arg : noPtEqE initArgE = true := by
    dsimp only [initArgE, ck1E]; split_ifs <;> rfl
  have hno_ck1 : noPtEqE ck1E = true := by
    dsimp only [ck1E]; split_ifs <;> rfl
  have hno_gs : noPtEqE
      (wk1Expr (Γ := Γ6)
        (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)
          (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB))) =
      true := by
    rw [wk1Expr_eq_renameM, noPtEqE_renameM]
    exact noPtEqE_liftExpr _
  have hno_ret : noPtEqE
      (.pair .unit
        (hstMk C K Dh encPt encT decT lam
          (stMk C K Dh encPt encT decT lam (.fst (.v6 : Expr _ Γ6 _))
            (.letE initArgE
              (wk1Expr (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                (encT := encT) (decT := decT) (lam := lam)
                (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB))))
            (auxMk .nil
              (.cons (.pair (.pair (.nat 0)
                (sGroupOp .ptDh (.pair .v3 (sGroupOp .ptDh (.pair .v2 (sGroupOp .ptBase .unit))))))
                ck1E) .nil)
              (.pair (.some (.nat 1)) (.some (.nat 0)))
              (.pair .v2 .v3) (.bool false))
            (.snd .v6))
          (initKemTrackAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) .v1)
          .nil)) = true := by
    dsimp only [hstMk, stMk, auxMk, initKemTrackAtomicE, initV1BraidStAtomicE,
      Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet,
      sGroupOp, sessGroupOp, sPureOp, sessPureOp, sessSpqrKemOp, noPtEqE]
    rw [hno_arg, hno_gs, hno_ck1]; rfl
  dsimp only [hop2InitBodyTrackC, drawBoolCoin, draw256Coin, atomicDraw256, noPtEqC, noPtEqE]
  exact hno_ret

private theorem noPtEqC_compCoinToPrf {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ t} (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t),
      noPtEqC (compCoinToPrf c) = noPtEqC c := by
  intro Γ t c
  induction c with
  | query q _ => exact Empty.elim q
  | _ => simp [compCoinToPrf, noPtEqC, *]

private theorem noPtEqC_hop2InitPrfTrackC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    (idA idB : IdentityKey) (lam : Pt) (j : ℕ) :
    noPtEqC (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam j) =
      true := by
  dsimp only [hop2InitPrfTrackC]
  rw [noPtEqC_compCoinToPrf]
  dsimp only [wk1Comp, draw256Coin, atomicDraw256, noPtEqC, noPtEqE, Expr.v0, Expr.v1, Expr.v2]
  rw [renComp_eq_renameM, noPtEqC_renameM]
  exact noPtEqC_hop2InitBodyTrackC idA idB lam j

private theorem instDynComp_patch_hop2InitBodyTrackC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    (idA idB : IdentityKey) (lam : Pt) (j : ℕ) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
          defaultIdKey defaultIdKey lam j :
          Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
            [.prod BV256 (.prod BV256 BV256)] (.prod .unit (hop2HaltedStTy ℓ Pt)))) =
      (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam j :
        Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
          [.prod BV256 (.prod BV256 BV256)] (.prod .unit (hop2HaltedStTy ℓ Pt))) := by
  cases j <;> {
    dsimp only [hop2ChallTy, hop2InitBodyTrackC, drawBoolCoin, draw256Coin, atomicDraw256, liftTy,
      stMk, hstMk, hop2InitGsE2EE, hop2InitAliceE2EE, initFixedSpkBobE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
      idKeyPairLitE, idKeyLitE, liftExpr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      wk1Expr, Comp.renameM, renExpr, patchIdsInComp, patchIdsInExpr,
      patchIdPairExpr, patchIdPairFst, patchIdPairBound,
      liftStaticC, liftStaticE, instDynComp, instDynExpr, dynIdKeyE]
    repeat rw [instDynExpr_patchIdsInExpr_of_noIdPairLet _ idA idB _ rfl]
    repeat rw [instDynExpr_liftStaticE]
    rfl
  }

private theorem instDynComp_patch_hop2InitPrfTrackC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    (idA idB : IdentityKey) (lam : Pt) (j : ℕ) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
          defaultIdKey defaultIdKey lam j)) =
      hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam j := by
  cases j <;> {
    dsimp only [hop2InitPrfTrackC, compCoinToPrf, wk1Comp, renComp,
      drawBoolCoin, draw256Coin, atomicDraw256, liftTy, hop2InitBodyTrackC,
      stMk, hstMk, hop2InitGsE2EE, hop2InitAliceE2EE, initFixedSpkBobE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
      idKeyPairLitE, idKeyLitE, liftExpr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      wk1Expr, Comp.renameM, renExpr, patchIdsInComp, patchIdsInExpr,
      patchIdPairExpr, patchIdPairFst, patchIdPairBound,
      liftStaticC, liftStaticE, instDynComp, instDynExpr, dynIdKeyE]
    repeat rw [instDynExpr_patchIdsInExpr_of_noIdPairLet _ idA idB _ rfl]
    repeat rw [instDynExpr_liftStaticE]
    rfl
  }

private theorem ok_dynPatch_init_abs {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hFinAll : GsuppFiniteAll hctx.base.J_rs hctx.base.A)
    (hPure : ∀ p : AtomicPureOp,
      qFree hctx.base.tbl ((pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam).mkPure
        (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    {rIn σ : Ty (atomicSig ℓ Pt)}
    (hStaticInFit : ∀ x₀ : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x₀)
    (Reach : σ.denote → Prop)
    (init_id : IdentityKey → IdentityKey →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp hctx.base.I₀) [rIn] (.prod .unit σ))
    (hdl₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp hctx.base.I₀) [σ, smQT] (.prod (smRT GhostStT) σ))
    (fin₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp hctx.base.I₀) [σ, .bool] .bool)
    (hNo_id : ∀ idA idB, noPtEqC (init_id idA idB) = true)
    (hPatch : ∀ idA idB,
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
        (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id idA idB)
    (hOK_id : ∀ idA idB (x₀ : rIn.denote),
      hctx.OK (fun ρ => ρ.get .zero = x₀) (init_id idA idB) (fun _ v => Reach v.2) (spkSessXI ℓ q n))
    (x : (dynInTy rIn).denote) :
    hctx.OK (fun ρ => ρ.get .zero = x)
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        (⟨σ, init_id defaultIdKey defaultIdKey, hdl₀, fin₀⟩ :
          CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
            (withAtomicSmp hctx.base.I₀) (SessG ℓ) (e2eSessionCodec ℓ Pt)
            rIn .unit .bool .bool)).init
      (fun _ v => Reach v.2) (spkSessXI ℓ q n) := by
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp hctx.base.I₀) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool :=
    ⟨σ, init_id defaultIdKey defaultIdKey, hdl₀, fin₀⟩
  have hUqId := unqueryPtEqC_liftReC_of_noPtEqC hctx.base (fun _ => hctx.hRawPtEq)
    (init_id x.1.1 x.1.2) (hNo_id x.1.1 x.1.2)
  have hUqDyn := unqueryPtEqC_liftReC_of_noPtEqC hctx.base (fun _ => hctx.hRawPtEq)
    (dynPatchInitOnlyRed L R₀).init (noPtEqC_dynPatchInitOnlyRed_init R₀ (hNo_id defaultIdKey defaultIdKey))
  have hi := hOK_id x.1.1 x.1.2 x.2
  dsimp only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC, Hop2LiftCtx.ptEqTag?] at hi ⊢
  rw [hUqId] at hi; rw [hUqDyn]
  obtain ⟨hF, hD, hR⟩ := spkTight_transfer_init n q hWin hctx.base.I₀ hctx.base.Emb
    hctx.base.tbl hctx.base.stbl hPure hctx.base.hbad hctx.base.f hctx.base.A hFinAll hctx.base.W
    hStaticInFit R₀ (init_id x.1.1 x.1.2) x.1.1 x.1.2 x.2 (hPatch x.1.1 x.1.2)
    (noSamp_liftC_local (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl isSamplePt hctx.base.hbad _)
    (noSamp_liftC_local (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl isSamplePt hctx.base.hbad _)
    (fun _ s => Reach s)
    (hi.fits (.cons x.2 .nil) rfl ⟨hStaticInFit x.2, trivial⟩)
    (hi.dyn (.cons x.2 .nil) rfl ⟨hStaticInFit x.2, trivial⟩)
    (hi.post (.cons x.2 .nil) rfl ⟨hStaticInFit x.2, trivial⟩)
  exact
    { fits := fun ρ hρ _ => by rcases ρ with _ | ⟨_, _ | _⟩; cases hρ; exact hF
      post := fun ρ hρ _ v hv => by rcases ρ with _ | ⟨_, _ | _⟩; cases hρ; exact hR v hv
      dyn := fun ρ hρ _ => by rcases ρ with _ | ⟨_, _ | _⟩; cases hρ; exact hD }

/-- **Unconditional `Hop2CoinRuntimeBounds` discharge for `dynHop2PrgRedKTier1 … j` (`#28`)**:
reuses `B49`'s `ok_hop2InitBodyTrackC`, `ok_hop2StepTrackC`, and `ok_hop2Finish` across
`dynPatchInitOnlyRed` (`0` extra `dynX`). -/
noncomputable def dynHop2PrgRedKTier1_runtimeBounds {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) {j : ℕ} (hj : j < spkSwapHybridCount) :
    Hop2CoinRuntimeBounds n q hLaw hPt768 hWin
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j) := by
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  have hw9 : 9 ≤ w := le_trans (by decide : 9 ≤ 64) hWin.1
  obtain ⟨h2qFit, h2q144, hCapFit, _, hqepFit, hnFit⟩ := hop2_fits_bundle hWin hW hℓ
  have hWire4096 := hop2_wire4096_fit hWin hℓ hW
  let hctx := hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hTag : hctx.ptEqTag? =
      ptEqTagCoin? (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) := by
    funext g; rcases g with (⟨(((p | _) | o) | _) | _, _⟩ | _) <;> try rfl
    cases o <;> rfl
  have hM := hop2PrgModeCerts hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hdr := drSimFullCerts_inst hctx.base
  have hrecv := hop2RecvExprCerts_inst hctx
  have hOps₀ : RedOps (fun o => sessOkOpB o = true)
      (spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
        lam ℓ q (qepClamp qep q) j) := by
    have h0 := v1SpkHaltedTier1_hop2PrgRedK_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
      C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q hj
    dsimp only [v1SpkHaltedTier1] at h0
    rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hj] at h0
    unfold spkHop2PrgProgHaltedTier1 at h0
    simpa only [hℓ, hj16, and_self, ↓reduceIte] using h0
  have hOpsDyn := redOps_dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
    (fun p hp => by rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩) hOps₀
  have hEqDyn : dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j =
      dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        (spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
          lam ℓ q (qepClamp qep q) j) := by
    dsimp only [dynHop2PrgRedKTier1]; unfold spkHop2PrgProgHaltedTier1
    simp only [hℓ, hj16, and_self, ↓reduceIte]
  rw [hEqDyn]
  have hbvFit : ∀ v : BitVec 256, ValFitsW w (aEnc ℓ Pt) BV256 v := fun v => by
    change Fits w (BitCodec.encode v).length; rw [encode_bv_length]; exact fits_of_lt64 hWin.1 256 (by decide)
  exact hop2CoinRuntimeBounds_of_sessOK (ℓ := ℓ)
    (rIn := dynInTy (.prod BV256 (.prod BV256 BV256))) hLaw hPt768 hWin
    (fun x => ⟨valFitsW_idsT hw9 x.1.1 x.1.2, hbvFit x.2.1, hbvFit x.2.2.1, hbvFit x.2.2.2⟩)
    (fun t ht => (valFitsW_smQT Pt hWin.1 hℓ hnFit t ht).1) _ hOpsDyn
    (fun _ rem st => Hop2Reach ℓ w Pt q rem st) (fun _ _ _ _ h => h.1)
    (fun x => by
      have hi := ok_dynPatch_init_abs (n := n) (q := q) (rIn := .prod BV256 (.prod BV256 BV256))
        hWin hctx (sessCoinBase_gsuppFiniteAll_tight hLaw w (pos_of_ramWordWindow hWin)) (fun _ => rfl)
        (fun x₀ => ⟨hbvFit x₀.1, hbvFit x₀.2.1, hbvFit x₀.2.2⟩)
        (fun st => Hop2Reach ℓ w Pt q q st)
        (fun idA idB => (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam j :
          Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
            [.prod BV256 (.prod BV256 BV256)] (.prod .unit (hop2HaltedStTy ℓ Pt))))
        (spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j).handle
        (spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j).finish
        (fun idA idB => noPtEqC_hop2InitBodyTrackC idA idB lam j)
        (fun idA idB => instDynComp_patch_hop2InitBodyTrackC idA idB lam j)
        (fun idA idB x₀ => ok_hop2InitBodyTrackC hctx idA idB q n j (P := fun ρ => ρ.get .zero = x₀)) x
      dsimp only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC] at hi; rw [hTag] at hi; exact hi)
    (fun _ rem t hrem ht => by
      have hs := ok_hop2StepTrackC hctx hM hdr hrecv hℓ hj16 hrem h2qFit h2q144 hWire4096
        hqepFit hnFit t ht (P := fun ρ => Hop2Reach ℓ w Pt q (rem + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t) (fun _ h => h)
      dsimp only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC] at hs; rw [hTag] at hs; exact hs)
    (fun _ rem b _ => by
      have hf := ok_hop2Finish hctx q n
        (P := fun ρ => Hop2Reach ℓ w Pt q rem (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
      dsimp only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC] at hf; rw [hTag] at hf; exact hf)

/-- **Unconditional `Hop2BaseRuntimeBounds` discharge for `dynHop2PrfRedKTier1 … j` (`#29`)**:
reuses `B49`'s `ok_hop2InitPrfTrackC`, `ok_hop2StepTrackC`, and `ok_hop2Finish` across
`dynPatchInitOnlyRed` (`0` extra `dynX`). -/
noncomputable def dynHop2PrfRedKTier1_runtimeBounds {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) {j : ℕ} (hj : j < spkSwapHybridCount) :
    Hop2BaseRuntimeBounds n q hLaw hPt768 hWin
      (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j) := by
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  have hw9 : 9 ≤ w := le_trans (by decide : 9 ≤ 64) hWin.1
  obtain ⟨h2qFit, h2q144, hCapFit, _, hqepFit, hnFit⟩ := hop2_fits_bundle hWin hW hℓ
  have hWire4096 := hop2_wire4096_fit hWin hℓ hW
  let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hTag : hctx.ptEqTag? =
      ptEqTagBase? (ℓ := ℓ) (Pt := Pt) (W := PtPrfG Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (I := extractPtPrfBaseIface ℓ Pt) := by
    funext g; rcases g with (⟨(((p | _) | o) | _) | _, _⟩ | _) <;> try rfl
    cases o <;> rfl
  have hM := hop2PrfModeCerts hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hdr := drSimFullCerts_inst hctx.base
  have hrecv := hop2RecvExprCerts_inst hctx
  have hOps₀ : RedOps (fun o => sessOkOpB o = true)
      (spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
        lam ℓ q (qepClamp qep q) j) := by
    have h0 := v1SpkHaltedTier1_hop2PrfRedK_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
      C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q hj
    dsimp only [v1SpkHaltedTier1] at h0
    rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hj] at h0
    unfold spkHop2PrfProgHaltedTier1 at h0
    simpa only [hℓ, hj16, and_self, ↓reduceIte] using h0
  have hOpsDyn := redOps_dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
    (fun p hp => by rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩) hOps₀
  have hEqDyn : dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j =
      dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        (spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
          lam ℓ q (qepClamp qep q) j) := by
    dsimp only [dynHop2PrfRedKTier1]; unfold spkHop2PrfProgHaltedTier1
    simp only [hℓ, hj16, and_self, ↓reduceIte]
  rw [hEqDyn]
  have hbvFit : ∀ v : BitVec 256, ValFitsW w (aEnc ℓ Pt) BV256 v := fun v => by
    change Fits w (BitCodec.encode v).length; rw [encode_bv_length]; exact fits_of_lt64 hWin.1 256 (by decide)
  exact hop2BaseRuntimeBounds_of_sessOK (ℓ := ℓ) (rIn := dynInTy BV256) hLaw hPt768 hWin
    (fun x => ⟨valFitsW_idsT hw9 x.1.1 x.1.2, hbvFit x.2⟩)
    (fun t ht => (valFitsW_smQT Pt hWin.1 hℓ hnFit t ht).1) _ hOpsDyn
    (fun _ rem st => Hop2Reach ℓ w Pt q rem st) (fun _ _ _ _ h => h.1)
    (fun x => by
      have hi := ok_dynPatch_init_abs (n := n) (q := q) (rIn := BV256)
        hWin hctx (sessBasePtPrf_gsuppFiniteAll_tight hLaw w (pos_of_ramWordWindow hWin)) (fun _ => rfl)
        hbvFit (fun st => Hop2Reach ℓ w Pt q q st)
        (fun idA idB => hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam j)
        (spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j).handle
        (spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j).finish
        (fun idA idB => noPtEqC_hop2InitPrfTrackC idA idB lam j)
        (fun idA idB => instDynComp_patch_hop2InitPrfTrackC idA idB lam j)
        (fun idA idB x₀ => ok_hop2InitPrfTrackC hLaw hWin hPt768 hCapFit C K idA idB Dh encPt encT decT lam q n j
          (P := fun ρ => ρ.get .zero = x₀)) x
      dsimp only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC] at hi; rw [hTag] at hi; exact hi)
    (fun _ rem t hrem ht => by
      have hs := ok_hop2StepTrackC hctx hM hdr hrecv hℓ hj16 hrem h2qFit h2q144 hWire4096
        hqepFit hnFit t ht (P := fun ρ => Hop2Reach ℓ w Pt q (rem + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t) (fun _ h => h)
      dsimp only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC] at hs; rw [hTag] at hs; exact hs)
    (fun _ rem b _ => by
      have hf := ok_hop2Finish hctx q n
        (P := fun ρ => Hop2Reach ℓ w Pt q rem (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
      dsimp only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC] at hf; rw [hTag] at hf; exact hf)

end DynRuntimeBounds

/-! ## §4. Zero-Residual Dynamic `#28` & `#29` `DynSessionLinkSlices` Agreements -/

/-- Direct `compileHop2Prg_runCoin` instantiation on `dynHop2PrgRedKTier1 … j`
with `Hop2CoinRuntimeBounds` discharged unconditionally (`0` residual). -/
theorem dynHop2PrgRedKTier1_compileCoin {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {j : ℕ} (hj : j < spkSwapHybridCount)
    (s : BitVec 256) (X : SessAdv ℓ) (hX : (sessionClassesAbs Pt ℓ w n q).sess X) :
    let R := dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j
    PrgEq
      (fun rc =>
        runCoin (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt)
          (gameOf (SessG ℓ))
          ((defaultIdKey, defaultIdKey), ((0 : BitVec 256), rc)) () w q (spkHopBudgetN q qep ℓ)
          (compileSessCoinBase w
            (dynHop2PrgParamsTier1 (ℓ := ℓ) (n := n) (Pt := Pt) hWin
              C K Dh encPt encT decT lam qep q j) R)
          (fun _ => X) ((idA, idB), (s, rc)))
      (fun rc => R.eval (fun _ => X) ((idA, idB), (s, rc))) := by
  intro R rc
  have hOps₀ := v1SpkHaltedTier1_hop2PrgRedK_redOps_spqrSplit
    (ℓ := ℓ) (Pt := Pt) C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q hj
  dsimp only [v1SpkHaltedTier1] at hOps₀
  rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hj] at hOps₀
  have hOpsDyn := redOps_dynPatchInitOnlyRed
    (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
    (fun p hp => by rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩) hOps₀
  obtain ⟨hSz, hcI, hcS, hcF⟩ :=
    dynHop2PrgRedKTier1_size_and_costs hWin hW hℓ C K Dh encPt encT decT lam hj
  exact compileHop2Prg_runCoin hLaw hPtFixed hWin hW hℓ
    (rIn := dynInTy (.prod BV256 (.prod BV256 BV256)))
    (fun x => ((defaultIdKey, defaultIdKey), ((0 : BitVec 256), x.2.2)))
    (spkFlatInputTy2048_dynInTy_hop2Chall ℓ w n Pt hWin.2) R hOpsDyn
    hSz hcI hcS (hcF.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q)))
    (dynHop2PrgRedKTier1_wOpSampNonPtEq_le C K Dh encPt encT decT lam qep q hj)
    (dynHop2PrgRedKTier1_runtimeBounds hLaw
      (fun p => by obtain ⟨k0, hk0, hp0⟩ := hPtFixed; rw [hp0 p]; omega)
      hWin hW hℓ C K Dh encPt encT decT lam hj)
    X hX ((idA, idB), (s, rc))

/-- **Zero-residual dynamic `#28` (`DynSessionLinkSlices.agree_rest`, line `662-663`) closure**:
dynamic-ID `M.spk.hop2PrgRedK j s X` agrees via `PrgEq` with
`evalSpkSwapPrgHybrid (R_spk.hop2PrgRedK j) s X` for any `extraTbl`, `hop2PrfParams`, and `xSFig8`
when `hop2PrgParams = dynHop2PrgParamsTier1 hWin C K Dh encPt encT decT 0 qep q`. -/
theorem dynSessionMapsAt_hop2PrgRedK_agree {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (_hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
      (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ := dynFig8XS ℓ n q)
    (hℓ : ℓ < 10 ^ 6) (_hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      extraTbl
      (dynHop2PrgParamsTier1 (ℓ := ℓ) (n := n) (Pt := Pt) hWin C K Dh encPt encT decT 0 qep q)
      hop2PrfParams
      xSFig8
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    ∀ j < spkSwapHybridCount, ∀ s X, (sessionClassesAbs Pt ℓ w n q).sess X →
      PrgEq (M.spk.hop2PrgRedK j s X) (evalSpkSwapPrgHybrid (R_spk.hop2PrgRedK j) s X) := by
  intro hw0 P_args R_dyn M R_spk j hj s X hX rc
  have hEvalEq :
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j).eval
        (fun _ => X) ((idA, idB), (s, rc)) =
      evalSpkSwapPrgHybrid (R_spk.hop2PrgRedK j) s X rc := by
    rw [dynHop2PrgRedKTier1_eval ℓ C K idA idB Dh encPt encT decT 0 qep q j (s, rc) (fun _ => X)]
    dsimp only [R_spk, v1SpkHaltedTier1, evalSpkSwapPrgHybrid]
    rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hj]
  dsimp only [M, dynSessionMapsAt, Computational.Proofs.WordRAM.Session.DynSessionBounded.dynSpkMapsAt,
    R_dyn, dynSessionRAMReds, Computational.Proofs.WordRAM.Session.DynIdsTransducers.dynSpkCompiledReds]
  rw [← hEvalEq]
  exact dynHop2PrgRedKTier1_compileCoin hLaw hPtFixed hWin hW hℓ
    C K idA idB Dh encPt encT decT 0 hj s X hX rc

/-- Direct `compileHop2Prf_runAdv` instantiation on `dynHop2PrfRedKTier1 … j`
with `Hop2BaseRuntimeBounds` discharged unconditionally (`0` residual). -/
theorem dynHop2PrfRedKTier1_compileAdv {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {j : ℕ} (hj : j < spkSwapHybridCount)
    (s : BitVec 256) (X : SessAdv ℓ) (hX : (sessionClassesAbs Pt ℓ w n q).sess X) :
    let R := dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j
    AdvEq
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt)
        (PtPrfG Pt) (gameOf (SessG ℓ))
        ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) () w q q (spkHopBudgetN q qep ℓ)
        (compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
          (dynHop2PrfParamsTier1 (ℓ := ℓ) (n := n) (Pt := Pt) hWin
            C K Dh encPt encT decT lam qep q j) R)
        (fun _ => X) ((idA, idB), s))
      (R.eval (fun _ => X) ((idA, idB), s)) := by
  intro R
  have hOps₀ := v1SpkHaltedTier1_hop2PrfRedK_redOps_spqrSplit
    (ℓ := ℓ) (Pt := Pt) C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q hj
  dsimp only [v1SpkHaltedTier1] at hOps₀
  rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hj] at hOps₀
  have hOpsDyn := redOps_dynPatchInitOnlyRed
    (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
    (fun p hp => by rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩) hOps₀
  obtain ⟨hSz, hcI, hcS, hcF⟩ :=
    dynHop2PrfRedKTier1_size_and_costs hWin hW hℓ C K Dh encPt encT decT lam hj
  exact compileHop2Prf_runAdv hLaw hPtFixed hWin hW hℓ
    ((defaultIdKey, defaultIdKey), (0 : BitVec 256))
    (spkFlatInputTy2048_dynInTy_bv256 ℓ w n Pt hWin.2) R hOpsDyn
    hSz hcI hcS (hcF.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q)))
    (dynHop2PrfRedKTier1_totalQueries_le C K Dh encPt encT decT lam qep q hj)
    (dynHop2PrfRedKTier1_wOpSampNonPtEq_le C K Dh encPt encT decT lam qep q hj)
    (dynHop2PrfRedKTier1_runtimeBounds hLaw
      (fun p => by obtain ⟨k0, hk0, hp0⟩ := hPtFixed; rw [hp0 p]; omega)
      hWin hW hℓ C K Dh encPt encT decT lam hj)
    ((idA, idB), s) X hX

/-- **Zero-residual dynamic `#29` (`DynSessionLinkSlices.agree_rest`, line `664-665`) closure**:
dynamic-ID `M.spk.hop2PrfRedK j s X` agrees via `AdvEq` with
`evalSpkSwapPrfHybrid (R_spk.hop2PrfRedK j) s X` for any `extraTbl`, `hop2PrgParams`, and `xSFig8`
when `hop2PrfParams = dynHop2PrfParamsTier1 hWin C K Dh encPt encT decT 0 qep q`. -/
theorem dynSessionMapsAt_hop2PrfRedK_agree {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (_hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0)
    (xSFig8 : ℕ := dynFig8XS ℓ n q)
    (hℓ : ℓ < 10 ^ 6) (_hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      extraTbl hop2PrgParams
      (dynHop2PrfParamsTier1 (ℓ := ℓ) (n := n) (Pt := Pt) hWin C K Dh encPt encT decT 0 qep q)
      xSFig8
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    ∀ j < spkSwapHybridCount, ∀ s X, (sessionClassesAbs Pt ℓ w n q).sess X →
      AdvEq (M.spk.hop2PrfRedK j s X) (evalSpkSwapPrfHybrid (R_spk.hop2PrfRedK j) s X) := by
  intro hw0 P_args R_dyn M R_spk j hj s X hX
  have hEvalEq :
      (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j).eval
        (fun _ => X) ((idA, idB), s) =
      evalSpkSwapPrfHybrid (R_spk.hop2PrfRedK j) s X := by
    rw [dynHop2PrfRedKTier1_eval ℓ C K idA idB Dh encPt encT decT 0 qep q j s (fun _ => X)]
    dsimp only [R_spk, v1SpkHaltedTier1, evalSpkSwapPrfHybrid]
    rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hj]
  dsimp only [M, dynSessionMapsAt, Computational.Proofs.WordRAM.Session.DynSessionBounded.dynSpkMapsAt,
    R_dyn, dynSessionRAMReds, Computational.Proofs.WordRAM.Session.DynIdsTransducers.dynSpkCompiledReds]
  rw [← hEvalEq]
  exact dynHop2PrfRedKTier1_compileAdv hLaw hPtFixed hWin hW hℓ
    C K idA idB Dh encPt encT decT 0 hj s X hX

/-- **Joint `DynSessionLinkSlices` Hop-2 closure (`PrgEq ∧ AdvEq`)**:
instantiating `dynSessionRAMReds` simultaneously with `dynHop2PrgParamsTier1` and
`dynHop2PrfParamsTier1` discharges both `DynSessionBounded.lean:662-663` and `664-665`. -/
theorem dynSessionMapsAt_hop2_both_agree {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (xSFig8 : ℕ := dynFig8XS ℓ n q)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      extraTbl
      (dynHop2PrgParamsTier1 (ℓ := ℓ) (n := n) (Pt := Pt) hWin C K Dh encPt encT decT 0 qep q)
      (dynHop2PrfParamsTier1 (ℓ := ℓ) (n := n) (Pt := Pt) hWin C K Dh encPt encT decT 0 qep q)
      xSFig8
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    (∀ j < spkSwapHybridCount, ∀ s X, (sessionClassesAbs Pt ℓ w n q).sess X →
      PrgEq (M.spk.hop2PrgRedK j s X) (evalSpkSwapPrgHybrid (R_spk.hop2PrgRedK j) s X)) ∧
    (∀ j < spkSwapHybridCount, ∀ s X, (sessionClassesAbs Pt ℓ w n q).sess X →
      AdvEq (M.spk.hop2PrfRedK j s X) (evalSpkSwapPrfHybrid (R_spk.hop2PrfRedK j) s X)) := by
  intro hw0 P_args R_dyn M R_spk
  exact
    ⟨dynSessionMapsAt_hop2PrgRedK_agree hWin hLaw hPtFixed hnMin
        C K idA idB Dh encPt encT decT qep q extraTbl
        (dynHop2PrfParamsTier1 (ℓ := ℓ) (n := n) (Pt := Pt) hWin C K Dh encPt encT decT 0 qep q)
        xSFig8 hℓ hq32 hW,
     dynSessionMapsAt_hop2PrfRedK_agree hWin hLaw hPtFixed hnMin
        C K idA idB Dh encPt encT decT qep q extraTbl
        (dynHop2PrgParamsTier1 (ℓ := ℓ) (n := n) (Pt := Pt) hWin C K Dh encPt encT decT 0 qep q)
        xSFig8 hℓ hq32 hW⟩

/-! ## §5. Concrete `Pt := BitVec 256` Regime A & Regime B (`ℓ = 999999`) Witness Theorems -/

private theorem spkHop2PrfDynInst_regime_core (w n ℓ qep q : ℕ) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hnMin : sessionWireMin ≤ n)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) (BitVec 256))
    (encPt : BitVec 256 → Bytes) (encT : BitVec 256 → PublicKey) (decT : PublicKey → Option (BitVec 256)) :
    let hLaw : LawfulBitCodec (BitVec 256) := lawfulBitCodec_bitVec 256
    let hPt768 : ∀ p : BitVec 256, (BitCodec.encode p).length ≤ 768 :=
      fun p => (encode_bitVec_length p).trans_le (by decide)
    let R_spk := v1SpkHaltedTier1 (Pt := BitVec 256) ℓ C K idA idB Dh encPt encT decT 0 qep q
    let R_dyn := dynSessionRAMReds ℓ (BitVec 256) C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
      n qep q (atomicSpqrStateSplitTbl ℓ (BitVec 256) w)
      (dynHop2PrgParamsTier1 (ℓ := ℓ) (n := n) (Pt := BitVec 256) hWin C K Dh encPt encT decT 0 qep q)
      (dynHop2PrfParamsTier1 (ℓ := ℓ) (n := n) (Pt := BitVec 256) hWin C K Dh encPt encT decT 0 qep q)
      (dynFig8XS ℓ n q)
    let M := dynSessionMapsAt (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ (BitVec 256)) w q qep idA idB R_dyn
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n ∧
    (∀ j < spkSwapHybridCount,
      Nonempty (Hop2CoinRuntimeBounds n q hLaw hPt768 hWin (dynHop2PrgRedKTier1 (Pt := BitVec 256) ℓ C K Dh encPt encT decT 0 qep q j)) ∧
      Nonempty (Hop2BaseRuntimeBounds n q hLaw hPt768 hWin (dynHop2PrfRedKTier1 (Pt := BitVec 256) ℓ C K Dh encPt encT decT 0 qep q j))) ∧
    (∀ j < spkSwapHybridCount, ∀ s X, (sessionClassesAbs (BitVec 256) ℓ w n q).sess X →
      PrgEq (M.spk.hop2PrgRedK j s X) (evalSpkSwapPrgHybrid (R_spk.hop2PrgRedK j) s X)) ∧
    (∀ j < spkSwapHybridCount, ∀ s X, (sessionClassesAbs (BitVec 256) ℓ w n q).sess X →
      AdvEq (M.spk.hop2PrfRedK j s X) (evalSpkSwapPrfHybrid (R_spk.hop2PrfRedK j) s X)) := by
  intro hLaw hPt768 R_spk R_dyn M
  have hBoth := dynSessionMapsAt_hop2_both_agree hWin hLaw ⟨256, by decide, encode_bitVec_length⟩ hnMin
    C K idA idB Dh encPt encT decT qep q (atomicSpqrStateSplitTbl ℓ (BitVec 256) w) (dynFig8XS ℓ n q) hℓ hq32 hW
  exact ⟨hW, fun j hj => ⟨⟨dynHop2PrgRedKTier1_runtimeBounds hLaw hPt768 hWin hW hℓ C K Dh encPt encT decT 0 hj⟩,
    ⟨dynHop2PrfRedKTier1_runtimeBounds hLaw hPt768 hWin hW hℓ C K Dh encPt encT decT 0 hj⟩⟩, hBoth.1, hBoth.2⟩

/-- **Regime A (`w = 64, n = 2 ^ 20, ℓ = 999999, qep = 16, q = 16, Pt = BitVec 256`)** concrete named
witness theorem at the full `ℓ = 999999` ceiling instantiating both `Hop2CoinRuntimeBounds` and
`Hop2BaseRuntimeBounds`, `compileHop2Prg_runCoin`, `compileHop2Prf_runAdv`,
`dynSessionMapsAt_hop2PrgRedK_agree`, and `dynSessionMapsAt_hop2PrfRedK_agree` simultaneously on the
concrete `dynSessionMapsAt` with `0` residual propositional hypotheses (and zero `ramWireMax`). -/
theorem spkHop2PrfDynInst_regimeA_witness
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) (BitVec 256))
    (encPt : BitVec 256 → Bytes) (encT : BitVec 256 → PublicKey)
    (decT : PublicKey → Option (BitVec 256)) :
    let hWin : RAMWordWindow 64 := ⟨by decide, by decide⟩
    let hLaw : LawfulBitCodec (BitVec 256) := lawfulBitCodec_bitVec 256
    let hPt768 : ∀ p : BitVec 256, (BitCodec.encode p).length ≤ 768 :=
      fun p => (encode_bitVec_length p).trans_le (by decide)
    let R_spk := v1SpkHaltedTier1 (Pt := BitVec 256) 999999 C K idA idB Dh encPt encT decT 0 16 16
    let R_dyn := dynSessionRAMReds 999999 (BitVec 256) C K Dh encPt encT decT 0 64 (by decide)
      (2 ^ 20) 16 16 (atomicSpqrStateSplitTbl 999999 (BitVec 256) 64)
      (dynHop2PrgParamsTier1 (ℓ := 999999) (n := 2 ^ 20) (Pt := BitVec 256) hWin
        C K Dh encPt encT decT 0 16 16)
      (dynHop2PrfParamsTier1 (ℓ := 999999) (n := 2 ^ 20) (Pt := BitVec 256) hWin
        C K Dh encPt encT decT 0 16 16)
      (dynFig8XS 999999 (2 ^ 20) 16)
    let M := dynSessionMapsAt (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs 999999 (BitVec 256))
      64 16 16 idA idB R_dyn
    RAMWidthOK 64 (2 * sessionRAMTimeMax 999999 16 16 (2 ^ 20)) (2 ^ 20) ∧
    (∀ j < spkSwapHybridCount,
      Nonempty (Hop2CoinRuntimeBounds (2 ^ 20) 16 hLaw hPt768 hWin
        (dynHop2PrgRedKTier1 (Pt := BitVec 256) 999999 C K Dh encPt encT decT 0 16 16 j)) ∧
      Nonempty (Hop2BaseRuntimeBounds (2 ^ 20) 16 hLaw hPt768 hWin
        (dynHop2PrfRedKTier1 (Pt := BitVec 256) 999999 C K Dh encPt encT decT 0 16 16 j))) ∧
    (∀ j < spkSwapHybridCount, ∀ s X,
      (sessionClassesAbs (BitVec 256) 999999 64 (2 ^ 20) 16).sess X →
      PrgEq (M.spk.hop2PrgRedK j s X) (evalSpkSwapPrgHybrid (R_spk.hop2PrgRedK j) s X)) ∧
    (∀ j < spkSwapHybridCount, ∀ s X,
      (sessionClassesAbs (BitVec 256) 999999 64 (2 ^ 20) 16).sess X →
      AdvEq (M.spk.hop2PrfRedK j s X) (evalSpkSwapPrfHybrid (R_spk.hop2PrfRedK j) s X)) := by
  exact spkHop2PrfDynInst_regime_core 64 (2 ^ 20) 999999 16 16 ⟨by decide, by decide⟩ (by dsimp only [RAMWidthOK, sessionRAMTimeMax]; decide) (by dsimp only [sessionWireMin]; decide) (by decide) (by decide) C K idA idB Dh encPt encT decT

/-- **Regime A (`w = 64, n = 2 ^ 20, ℓ = 256, qep = 16, q = 16, Pt = BitVec 256`)** companion
witness theorem at `ℓ = 256`. -/
theorem spkHop2PrfDynInst_regimeA_256_witness
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) (BitVec 256))
    (encPt : BitVec 256 → Bytes) (encT : BitVec 256 → PublicKey)
    (decT : PublicKey → Option (BitVec 256)) :
    let hWin : RAMWordWindow 64 := ⟨by decide, by decide⟩
    let hLaw : LawfulBitCodec (BitVec 256) := lawfulBitCodec_bitVec 256
    let hPt768 : ∀ p : BitVec 256, (BitCodec.encode p).length ≤ 768 :=
      fun p => (encode_bitVec_length p).trans_le (by decide)
    let R_spk := v1SpkHaltedTier1 (Pt := BitVec 256) 256 C K idA idB Dh encPt encT decT 0 16 16
    let R_dyn := dynSessionRAMReds 256 (BitVec 256) C K Dh encPt encT decT 0 64 (by decide)
      (2 ^ 20) 16 16 (atomicSpqrStateSplitTbl 256 (BitVec 256) 64)
      (dynHop2PrgParamsTier1 (ℓ := 256) (n := 2 ^ 20) (Pt := BitVec 256) hWin
        C K Dh encPt encT decT 0 16 16)
      (dynHop2PrfParamsTier1 (ℓ := 256) (n := 2 ^ 20) (Pt := BitVec 256) hWin
        C K Dh encPt encT decT 0 16 16)
      (dynFig8XS 256 (2 ^ 20) 16)
    let M := dynSessionMapsAt (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs 256 (BitVec 256))
      64 16 16 idA idB R_dyn
    RAMWidthOK 64 (2 * sessionRAMTimeMax 256 16 16 (2 ^ 20)) (2 ^ 20) ∧
    (∀ j < spkSwapHybridCount,
      Nonempty (Hop2CoinRuntimeBounds (2 ^ 20) 16 hLaw hPt768 hWin
        (dynHop2PrgRedKTier1 (Pt := BitVec 256) 256 C K Dh encPt encT decT 0 16 16 j)) ∧
      Nonempty (Hop2BaseRuntimeBounds (2 ^ 20) 16 hLaw hPt768 hWin
        (dynHop2PrfRedKTier1 (Pt := BitVec 256) 256 C K Dh encPt encT decT 0 16 16 j))) ∧
    (∀ j < spkSwapHybridCount, ∀ s X,
      (sessionClassesAbs (BitVec 256) 256 64 (2 ^ 20) 16).sess X →
      PrgEq (M.spk.hop2PrgRedK j s X) (evalSpkSwapPrgHybrid (R_spk.hop2PrgRedK j) s X)) ∧
    (∀ j < spkSwapHybridCount, ∀ s X,
      (sessionClassesAbs (BitVec 256) 256 64 (2 ^ 20) 16).sess X →
      AdvEq (M.spk.hop2PrfRedK j s X) (evalSpkSwapPrfHybrid (R_spk.hop2PrfRedK j) s X)) := by
  exact spkHop2PrfDynInst_regime_core 64 (2 ^ 20) 256 16 16 ⟨by decide, by decide⟩ (by dsimp only [RAMWidthOK, sessionRAMTimeMax]; decide) (by dsimp only [sessionWireMin]; decide) (by decide) (by decide) C K idA idB Dh encPt encT decT

/-- **Regime B (`w = 192, n = 2 ^ 130, ℓ = 999999, qep = 2 ^ 30 + 5, q = 2 ^ 30, Pt = BitVec 256`)**
concrete named witness theorem at the full `ℓ = 999999` ceiling (zero `ramWireMax` assumption!),
instantiating both `Hop2CoinRuntimeBounds` and `Hop2BaseRuntimeBounds`, `compileHop2Prg_runCoin`,
`compileHop2Prf_runAdv`, `dynSessionMapsAt_hop2PrgRedK_agree`, and
`dynSessionMapsAt_hop2PrfRedK_agree` simultaneously on the concrete `dynSessionMapsAt` with `0`
residual propositional hypotheses. -/
theorem spkHop2PrfDynInst_regimeB_witness
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) (BitVec 256))
    (encPt : BitVec 256 → Bytes) (encT : BitVec 256 → PublicKey)
    (decT : PublicKey → Option (BitVec 256)) :
    let hWin : RAMWordWindow 192 := ⟨by decide, le_rfl⟩
    let hLaw : LawfulBitCodec (BitVec 256) := lawfulBitCodec_bitVec 256
    let hPt768 : ∀ p : BitVec 256, (BitCodec.encode p).length ≤ 768 :=
      fun p => (encode_bitVec_length p).trans_le (by decide)
    let R_spk := v1SpkHaltedTier1 (Pt := BitVec 256) 999999 C K idA idB Dh encPt encT decT 0
      (2 ^ 30 + 5) (2 ^ 30)
    let R_dyn := dynSessionRAMReds 999999 (BitVec 256) C K Dh encPt encT decT 0 192 (by decide)
      (2 ^ 130) (2 ^ 30 + 5) (2 ^ 30) (atomicSpqrStateSplitTbl 999999 (BitVec 256) 192)
      (dynHop2PrgParamsTier1 (ℓ := 999999) (n := 2 ^ 130) (Pt := BitVec 256) hWin
        C K Dh encPt encT decT 0 (2 ^ 30 + 5) (2 ^ 30))
      (dynHop2PrfParamsTier1 (ℓ := 999999) (n := 2 ^ 130) (Pt := BitVec 256) hWin
        C K Dh encPt encT decT 0 (2 ^ 30 + 5) (2 ^ 30))
      (dynFig8XS 999999 (2 ^ 130) (2 ^ 30))
    let M := dynSessionMapsAt (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs 999999 (BitVec 256))
      192 (2 ^ 30) (2 ^ 30 + 5) idA idB R_dyn
    RAMWidthOK 192 (2 * sessionRAMTimeMax 999999 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 130)) (2 ^ 130) ∧
    (∀ j < spkSwapHybridCount,
      Nonempty (Hop2CoinRuntimeBounds (2 ^ 130) (2 ^ 30) hLaw hPt768 hWin
        (dynHop2PrgRedKTier1 (Pt := BitVec 256) 999999 C K Dh encPt encT decT 0
          (2 ^ 30 + 5) (2 ^ 30) j)) ∧
      Nonempty (Hop2BaseRuntimeBounds (2 ^ 130) (2 ^ 30) hLaw hPt768 hWin
        (dynHop2PrfRedKTier1 (Pt := BitVec 256) 999999 C K Dh encPt encT decT 0
          (2 ^ 30 + 5) (2 ^ 30) j))) ∧
    (∀ j < spkSwapHybridCount, ∀ s X,
      (sessionClassesAbs (BitVec 256) 999999 192 (2 ^ 130) (2 ^ 30)).sess X →
      PrgEq (M.spk.hop2PrgRedK j s X) (evalSpkSwapPrgHybrid (R_spk.hop2PrgRedK j) s X)) ∧
    (∀ j < spkSwapHybridCount, ∀ s X,
      (sessionClassesAbs (BitVec 256) 999999 192 (2 ^ 130) (2 ^ 30)).sess X →
      AdvEq (M.spk.hop2PrfRedK j s X) (evalSpkSwapPrfHybrid (R_spk.hop2PrfRedK j) s X)) := by
  exact spkHop2PrfDynInst_regime_core 192 (2 ^ 130) 999999 (2 ^ 30 + 5) (2 ^ 30) ⟨by decide, le_rfl⟩ (by dsimp only [RAMWidthOK, sessionRAMTimeMax]; decide) (by dsimp only [sessionWireMin]; decide) (by decide) (by decide) C K idA idB Dh encPt encT decT

end Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst
