/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import TblBnd appears in exported SpqrStateSplitInline
public import Computational.Proofs.WordRAM.Session.ChainLink  -- proof-setup: allow-public-import v1SpkHaltedTier1 appears in exported runtime bundles and simulation assemblers
public import Computational.Proofs.WordRAM.Session.SpkLeakUSim  -- proof-setup: allow-public-import spkLeakRedUParams appears in exported mkSpkRedParamsTier1
public import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps  -- proof-setup: allow-public-import SpkOuterCoinRedOps RedOps/size/cost/wOpSamp bridges appear in exported simulation assemblers
public import Computational.Proofs.WordRAM.Session.SpkSessQuery  -- proof-setup: allow-public-import SpkSessQuery query codes, AnsPreds, and fuel constants appear in exported Spqr parameter constructors and runtime bundles
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.AtomicT1
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.FsExtCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tier-1 SPK & Outer-Coin Simulation Assembly (`Session/SpkOuterCoinSim`)

**Not trusted.** Assembles `SpkOuterCoinSliceTier1` (`ChainLink.lean`) for all 6 reductions in
`SC4`'s slice (`spkLeakRedU`, `spkLeakRed`, `epoch0Red`, `uniformStartRed`, `hop2PrgRedK`,
`hop2PrfRedK`) on `v1SpkHaltedTier1` and `v1SessionRedsHaltedClamped`:

1. **Spqr-Enabled `ExtCode`, `RedGenOK1 35`, `DynKit`, and Complete `SimHoles` Reducers (§1)**:
   * Defines `SpqrStateSplitInline ℓ Pt w` (matching `L1`/`AR`'s inline `.spqrStateSplit` table
     contract with generous `(κc := 16384, κw := 16384, R := 32, L := 32768)` bounds fitting inside
     `spkSessHB n = n + 2 ^ 36`).
   * Proves `ExtR 32`, `OpTableOKSize`, `compReq ≤ 1024 * cm.size`, closed `RedGenOK1 35` at
     `RAMMacros.none` under `RedOps (fun o => sessOkOpB o = true)`, and concrete `DynKit`s for both
     `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)` and `sessCoinBaseIface`.
   * Proves `sessBaseAdvSimHoles_spqr_of_reduced` and `sessCoinBaseSimHoles_spqr_of_reduced`,
     discharging all codec, layout, word-width, `Δ`, `RedGenOK1 35`, `QueryCodeOKOn`,
     `GsuppFiniteAll`, `himpl`, `compQFit`, and adversary-class obligations once and leaving only
     the runtime `SessBaseRuntimeBounds` / `SessCoinRuntimeBounds` invariant bundles.
2. **Unconditional `spkLeakRedU` Compilation & `AdvEq` Agreement on `v1SpkHaltedTier1` (§2)**:
   * Proves `v1SpkHaltedTier1_spkLeakRedU_agree` unconditionally (`0` open hypotheses) from
     `SpkLeakUSim.spkLeakRedUAtomic_simHoles` and `SpkCompile.compilePureRestAdv_runAdv`.
3. **Unconditional Game-Query Bound & `spkLeakRed` `AdvEq` Assembly (§3)**:
   * Proves `v1SpkHaltedTier1_spkLeakRed_gameQueries_le` (`totalQueries (fun _ => 1) 0 q ≤ q + 1`)
     unconditionally and combines it with `SpkOuterCoinRedOps` (`RedOps`, `size`, phase `.cost`,
     and `v1SpkHaltedTier1_spkLeakRed_wOpSamp_le`) to reduce `SpkCompileAgree.spkLeakRed` directly
     to `SpqrStateSplitInline` + `SessBaseRuntimeBounds`.
4. **`OuterCoinSimHoles` & `OuterCoinCompileAgree` Assembly (§4)**:
   * Combines `SpkOuterCoinRedOps` (`epoch0Red` & `uniformStartRed` `RedOps`, `size`, and phase
     `.cost`) with `sessCoinBaseSimHoles_spqr_of_reduced` to construct `OuterCoinSimHoles` and
     `OuterCoinCompileAgree` from `SpqrStateSplitInline` + `SessCoinRuntimeBounds`.
5. **Satisfiable Inline-`.ptEq` `hop2` Bundle (`Hop2InlinePtEqTier1`) (§5)**:
   * Packages `hop2PrgRedK` and `hop2PrfRedK` (`Hop2InlinePtEqTier1`, allowing `.ptEq` to be
     evaluated inline via `BlobEq` with `0` `RAMInstr.query` instructions so primitive calls stay
     `≤ 70000 + 5500000 * q ≤ spkHopBudgetN q qep ℓ` across all `q`). The master slice
     constructor `mkSpkOuterCoinSliceTier1` and its `SpkOuterCoinRuntimeHoles` live downstream in
     `Session/SpkOuterCoinSliceTight.lean` (tight outer-coin parameters).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes PtPrfAdv SessAdv evalSpkLeakRed evalSpkLeakRedU
  evalSpkSwapPrfHybrid evalSpkSwapPrgHybrid spkHopBudgetN spkLeakRedUBudgetN spkSwapHybridCount
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.E2E.RAM (PtPrfG SessG SessPrimArgs advWire coinWire gameOf
  sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow wordsFor)
open ReductionDsl (AtomicPureOp BV256 Comp CostedReduction Expr GameCodec Iface Ops Sig Ty
  atomicPureOps atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec extractPtPrfBaseIface
  extractPtPrfIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep (spkStepHaltedC_queries)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (spkInitHaltedC_queries)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (dummyBoolSessionRed_totalQueries)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (PostLe TEmbed liftC liftC_cost_le liftRed
  postC_get)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTbl sessTblL)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_spkLeakRed
  mkSpkCostedRedsHalted_spkLeakRedU)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_bnd compOpW compSz)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryR SampR asmExtCodeC asmExtRC
  concreteCompMapCfmCode concreteCompMapCfmCode_R concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extR
  withInlineE_opTableOKSize_covers)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_liftC)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC cost_reSampC reSampI
  reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR
  atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst sEnc_eq_aEnc spqrOpFlat)
open Computational.Proofs.WordRAM.Session.AtomicT1 (DynKit HioD)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (exprCalls_of_exprOps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessPureOpSz)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (postC_sessTbl_le_one)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos)
open Computational.Proofs.WordRAM.Session.FsExtCode (sumInl_extR)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb dropSamplePtC
 dropSamplePtC_cost isSamplePt liftSessBaseRed liftSessCoinBaseRed noSamp
 noSamplePt_sessCoinPt_liftC noSamplePt_sessPt_liftC ptStbl ptStblC reSampEC sessBaseIface
 sessBaseReSampFn sessBaseReSampWireBij sessCoinBaseIface sessCoinBaseReSampFn
 sessCoinBaseReSampWireBij sessCoinPtIface sessPtIface sessTblC withAtomicSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq PrgEq)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (compileExpr_sessSpqrExtCode_ok
  pureOkOpB sessOkOpB sessSpqrExtCode sessSpqrExtCode_extOKOn_false)
open Computational.Proofs.WordRAM.Session.SpkCompile (OuterCoinCompileAgree OuterCoinRedParams
 OuterCoinSimHoles SessBaseAdvSimHoles SessBaseRedParams SessCoinBaseRedParams
 SessCoinBaseSimHoles SpkCompileAgree SpkRedParams compileOuterCoin compilePureRestAdv_runAdv
 compileSpkReds extractPtPrfBaseWireBij extractPtPrfBase_fwdU 
 postLe_sessTblC)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  gen_of_exprGen_asmOn nativeRC preReSampAtomicSampCode reSampEC_sessBase_eq
  reSampEC_sessCoinBase_eq sessLiftOpPred sessionRAMTimeMax_fits_headroom
  v1SessionRedsHaltedClamped_spkLeakRedU)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode_desOK_of_fits
  flatPtCodecCode_serNatOKP nativeWire_decodeOut spkLeakRedUAtomic_simHoles spkLeakRedUParams)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (compileSessBaseAdv_runAdv_of_wOpSamp
  reSamp_liftSessCoinBaseRed_redOps_spqrSplit v1SessionRedsHaltedClamped_epoch0Red_redOps_spqrSplit
  v1SessionRedsHaltedClamped_epoch0Red_size_and_costs
  v1SessionRedsHaltedClamped_uniformStartRed_redOps_spqrSplit
  v1SessionRedsHaltedClamped_uniformStartRed_size_and_costs
  v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit v1SpkHaltedTier1_spkLeakRed_size_and_costs
  v1SpkHaltedTier1_spkLeakRed_wOpSamp_le)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (inOK_of_len_le sessClass_allGameQueries
  sessClass_queryBound sessGameCodecCode smRBits smRMaxFlatConst smRSerCode_serNatOKP smR_decR)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (SpkFlatInputTy compNodes_dropSamplePtC_eq
 compNodes_le_size compNodes_liftC_le compQFit_true compReq_reSampC exprNodes_inlOps
 exprNodes_inrOps nativeRC_reSampR_eq sessBasePtPrfAnsPred sessBasePtPrfQueryCode
 sessBasePtPrfQueryCode_ok sessBasePtPrf_gsuppFiniteAll sessBasePtPrf_himpl_all
 sessCoinBaseAnsPred sessCoinBaseQueryCode sessCoinBaseQueryCode_ok sessCoinBase_gsuppFiniteAll
 sessCoinBase_himpl_all smQDesCode_desOK_sharp 
 spkSessDelta spkSessDst spkSessFB spkSessHB spkSessRespCap spkSessTD spkSessTS spkSessXF
 spkSessXI spkSessXS)

namespace Computational.Proofs.WordRAM.Session.SpkOuterCoinSim

/-! ## §1. Spqr-Enabled Inline Pure-Op Contract, `DynKit`s, and `SimHoles` Reducers -/

section SpqrReducers

/-- Witness of a macro-free `InlineTbl (atomicPureOps ℓ Pt)` covering `.spqrStateSplit` with
generous `(κc := 16384, κw := 16384, R := 32, L := 32768)` bounds (`64 ≤ w ≤ 192`, `B = 35`). -/
structure SpqrStateSplitInline (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) where
  tbl : InlineTbl (atomicPureOps ℓ Pt)
  ok : tbl.OK w (@sEnc (atomicSig ℓ Pt) _) 35
  covers : tbl.Covers .spqrStateSplit
  bnd : TblBnd tbl
    (fun o v => 16384 * (atomicPureOps ℓ Pt).cost o + 16384 * compSz ℓ Pt w o v)
    32 32768 w (fun o => 2 ^ 16 + 1024 * (atomicPureOps ℓ Pt).cost o)

private theorem loopBase_extR32 (ℓ : ℕ) (Pt : Type) : ExtR 32 (loopBase (atomicPureOps ℓ Pt)) where
  findB _ ra rb := by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
  anyB _ ra rb := by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
  mapB _ ra rb := by show max 5 (max ra (rb + 4)) ≤ _; omega
  foldrB _ ra rb rc := by show max 5 (max rb (max (ra + 1) (rc + 4))) ≤ _; omega
  op _ ra := by show ra ≤ _; omega

private theorem compMFTbl_orElse_bnd {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w)
    (hSpqr : SpqrStateSplitInline ℓ Pt w) :
    TblBnd ((compMFTbl ℓ Pt w).orElse hSpqr.tbl)
      (fun o v => 16384 * (atomicPureOps ℓ Pt).cost o + 16384 * compSz ℓ Pt w o v)
      32 32768 w (fun o => 2 ^ 16 + 1024 * (atomicPureOps ℓ Pt).cost o) :=
  TblBnd.orElse
    ((compMFTbl_bnd ℓ Pt w hw64 (N := w) (by omega) (Nat.le_refl w)).mono
      (fun o v => by
        exact Nat.add_le_add
          (Nat.mul_le_mul_right _ (by decide : 1377 ≤ 16384))
          (Nat.mul_le_mul_right _ (by decide : 1377 ≤ 16384)))
      (by decide : 7 ≤ 32)
      (by decide : 4221 ≤ 32768)
      (fun o => by dsimp only [compOpW]; omega))
    hSpqr.bnd

/-- `ExtR 32` for `sessSpqrExtCode` under `SpqrStateSplitInline`. -/
theorem sessSpqrExtCode_extR32 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hSpqr : SpqrStateSplitInline ℓ Pt w) :
    ExtR 32 (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl) :=
  sumInl_extR (sumInl_extR (sumInl_extR (sumInl_extR
    (withInlineE_extR _ _ (loopBase_extR32 ℓ Pt)
      (compMFTbl_orElse_bnd hw64 hSpqr) (Nat.le_refl 32)))))

/-- `OpTableOKSize` at `(16384, 16384, sessPureOpSz ℓ Pt w)` for `sessSpqrExtCode` on all
`pureOkOpB` ops (`compMFOpB` + `.spqrStateSplit`). -/
theorem sessSpqrExtCode_opTableOKSize {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hSpqr : SpqrStateSplitInline ℓ Pt w) :
    OpTableOKSize (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl).opX
      (sessLiftOpPred (fun o => pureOkOpB o = true)) 16384 16384 (sessPureOpSz ℓ Pt w) := by
  have h0 : OpTableOKSize
      (Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE
        ((compMFTbl ℓ Pt w).orElse hSpqr.tbl)).opX
      (fun o => pureOkOpB o = true) 16384 16384 (compSz ℓ Pt w) := by
    have hcov := withInlineE_opTableOKSize_covers (loopBase (atomicPureOps ℓ Pt))
      ((compMFTbl ℓ Pt w).orElse hSpqr.tbl) (compMFTbl_orElse_bnd hw64 hSpqr)
    intro o hp x
    refine hcov o ?_ x
    by_cases hs : o = .spqrStateSplit
    · subst hs; exact InlineTbl.orElse_covers (Or.inr hSpqr.covers)
    · have hMF : Computational.Proofs.WordRAM.Compile.CompMFTable.compMFOpB o = true := by
        cases o <;> first | exact absurd rfl hs | exact hp
      exact InlineTbl.orElse_covers
        (Or.inl (Computational.Proofs.WordRAM.Compile.CompMFTable.compMFOpB_covers ℓ Pt w hw64 o hMF))
  rintro ((((o₁ | _) | _) | _) | _) ho x
  · exact h0 o₁ ho x
  all_goals exact ho.elim

private theorem opQ_map_inl_nodes' {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {o : O₁.Op} :
    ∀ (opt : Option (Computational.Proofs.ReductionDsl.OpQuery.OpQ O₁ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        Computational.Proofs.ReductionDsl.OpQuery.OpQ.mk (O := O₁.sum O₂) (o := .inl o)
          io.q io.raw io.dec (io.post.inlOps (O₂ := O₂))).isSome = true),
      exprNodes (((opt.map fun io =>
        Computational.Proofs.ReductionDsl.OpQuery.OpQ.mk (O := O₁.sum O₂) (o := .inl o)
          io.q io.raw io.dec (io.post.inlOps (O₂ := O₂))).get hm).post) =
        exprNodes ((opt.get h).post)
  | some _, _, _ => exprNodes_inlOps _

private theorem opQ_map_inr_nodes' {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {o : O₂.Op} :
    ∀ (opt : Option (Computational.Proofs.ReductionDsl.OpQuery.OpQ O₂ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        Computational.Proofs.ReductionDsl.OpQuery.OpQ.mk (O := O₁.sum O₂) (o := .inr o)
          io.q io.raw io.dec (io.post.inrOps (O₁ := O₁))).isSome = true),
      exprNodes (((opt.map fun io =>
        Computational.Proofs.ReductionDsl.OpQuery.OpQ.mk (O := O₁.sum O₂) (o := .inr o)
          io.q io.raw io.dec (io.post.inrOps (O₁ := O₁))).get hm).post) =
        exprNodes ((opt.get h).post)
  | some _, _, _ => exprNodes_inrOps _

private theorem opQTbl_sum_post_exprNodes' {S : Sig} {O₁ O₂ : Ops S} {ι' : Type}
    {T' : OracleSpec ι'}
    (t₁ : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O₁ T')
    (t₂ : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O₂ T')
    (h₁ : ∀ o (h : (t₁ o).isSome = true), exprNodes (((t₁ o).get h).post) ≤ 4)
    (h₂ : ∀ o (h : (t₂ o).isSome = true), exprNodes (((t₂ o).get h).post) ≤ 4) :
    ∀ (o : (Ops.sum O₁ O₂).Op)
      (h : (Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum t₁ t₂ o).isSome = true),
      exprNodes (((Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum t₁ t₂ o).get h).post) ≤ 4
  | .inl o, h => by
      have ho : (t₁ o).isSome = true := by
        simpa [Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum] using h
      exact (opQ_map_inl_nodes' (t₁ o) ho h).le.trans (h₁ o ho)
  | .inr o, h => by
      have ho : (t₂ o).isSome = true := by
        simpa [Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum] using h
      exact (opQ_map_inr_nodes' (t₂ o) ho h).le.trans (h₂ o ho)

private theorem sessTbl_post_exprNodes' {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
      (h : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = true),
      exprNodes (((sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).get h).post) ≤ 4 :=
  opQTbl_sum_post_exprNodes' _ _
    (opQTbl_sum_post_exprNodes' _ _
      (opQTbl_sum_post_exprNodes' _ _
        (opQTbl_sum_post_exprNodes' _ _
          (fun _ h => nomatch h)
          (opQTbl_sum_post_exprNodes' _ _
            (fun o _ => by
              cases o
              dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl, Option.get,
                exprNodes]
              omega)
            (fun _ _ => by
              dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.symTbl, Option.get,
                exprNodes]
              omega)))
        (fun _ _ => by
          dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.grpTbl, Option.get, exprNodes]
          omega))
      (opQTbl_sum_post_exprNodes' _ _
        (fun o _ => by
          cases o
          dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.ptDecTbl, Option.get,
            exprNodes]
          omega)
        (fun o _ => by
          cases o <;>
            (dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.curveTbl, Option.get,
              exprNodes]; omega))))
    (fun _ _ => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.spqrTbl, Option.get, exprNodes]
      omega)

private theorem preReSampAtomicSampCode_R32 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type}
    {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (hJ : J.smp = ReductionDsl.atomicBaseSamplers ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    SampR 32 (preReSampAtomicSampCode hJ w hw0) := by
  rcases J with ⟨_, _, _, _, _, _, _, _, smp⟩
  dsimp only at hJ
  subst hJ
  exact ⟨fun _ => by change 1 + 2 ≤ 32; decide⟩

private theorem sessBasePtPrfQueryCode_R32 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryR 32 (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0) where
  req_le g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)
    · exact nomatch h
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · dsimp only [sessBasePtPrfQueryCode]
      by_cases ho : spqrOpFlat o = true
      · simp only [ho, ↓reduceDIte]; change 1 + 2 ≤ 32; decide
      · have ho' : o = .spqrChainAddEpoch := by
          cases o <;> first | rfl | exact absurd rfl ho
        subst ho'
        have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]
        change 1 + 2 ≤ 32; decide
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide

private theorem sessCoinBaseQueryCode_R32 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryR 32 (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0) where
  req_le g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)
    · exact nomatch h
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · dsimp only [sessCoinBaseQueryCode]
      by_cases ho : spqrOpFlat o = true
      · simp only [ho, ↓reduceDIte]; change 1 + 2 ≤ 32; decide
      · have ho' : o = .spqrChainAddEpoch := by
          cases o <;> first | rfl | exact absurd rfl ho
        subst ho'
        have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]
        change 1 + 2 ≤ 32; decide
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · change 1 + 2 ≤ 32; decide
    · exact nomatch g₀

theorem sessBasePtPrf_spqr_compReq_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hSpqr : SpqrStateSplitInline ℓ Pt w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ t) :
    let hw0 : 0 < w := by omega
    compReq (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl)
      (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode)
      (dropSamplePtC
        (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
        (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) cm)) ≤ 1024 * cm.size := by
  intro hw0
  have h1 := compReq_le_nodes
    (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl)
    (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
      (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)
      concreteCompMapCfmCode)
    (by decide : 4 ≤ 32)
    (sessSpqrExtCode_extR32 hw64 hSpqr)
    (asmExtRC _ _ concreteCompMapCfmCode (by decide)
      (preReSampAtomicSampCode_R32 rfl w hw0)
      (sessBasePtPrfQueryCode_R32 ℓ Pt C K Dh encPt encT decT lam w hw0)
      (concreteCompMapCfmCode_R (by decide : 7 ≤ 32)))
    (dropSamplePtC
      (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
      (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) cm))
  have hd := compNodes_dropSamplePtC_eq
    (J := sessPtIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
    (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
      (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
    (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) cm)
  rw [hd] at h1
  have h2 := compNodes_liftC_le (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
    (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
    (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
    (sessTbl_post_exprNodes' _ C K Dh encPt encT decT lam) cm
  have h3 := compNodes_le_size cm
  exact h1.trans ((Nat.mul_le_mul_left 32 h2).trans (by omega))

theorem sessCoinBase_spqr_compReq_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hSpqr : SpqrStateSplitInline ℓ Pt w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t) :
    let hw0 : 0 < w := by omega
    compReq (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl)
      (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode)
      (dropSamplePtC
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm)) ≤ 1024 * cm.size := by
  intro hw0
  have h1 := compReq_le_nodes
    (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl)
    (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
      (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)
      concreteCompMapCfmCode)
    (by decide : 4 ≤ 32)
    (sessSpqrExtCode_extR32 hw64 hSpqr)
    (asmExtRC _ _ concreteCompMapCfmCode (by decide)
      (preReSampAtomicSampCode_R32 rfl w hw0)
      (sessCoinBaseQueryCode_R32 ℓ Pt C K Dh encPt encT decT lam w hw0)
      (concreteCompMapCfmCode_R (by decide : 7 ≤ 32)))
    (dropSamplePtC
      (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
      (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm))
  have hd := compNodes_dropSamplePtC_eq
    (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
    (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm)
  rw [hd] at h1
  have h2 := compNodes_liftC_le (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
    (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)
    (sessTbl_post_exprNodes' _ C K Dh encPt encT decT lam) cm
  have h3 := compNodes_le_size cm
  exact h1.trans ((Nat.mul_le_mul_left 32 h2).trans (by omega))

private theorem queriesIn_true' {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn (fun _ : I.Tag => True) c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => trivial
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_true' c, queriesIn_true' k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_true' b

private theorem compOps_dropSamplePtC_pt {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O' : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (P : O'.Op → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O' (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      CompOps P c → CompOps P (dropSamplePtC c h)
  | _, _, .ret _, _, hc | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, h, hc => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · exact hc
      · exact hc
      · exact hc
      · exact hc
      · exact hc
      · exact nomatch h
  | _, _, .bind c k, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨compOps_dropSamplePtC_pt P c h.1 hc.1, compOps_dropSamplePtC_pt P k h.2 hc.2⟩
  | _, _, .ite _ c d, h, hc | _, _, .caseOpt _ c d, h, hc | _, _, .caseSum _ c d, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨hc.1, compOps_dropSamplePtC_pt P c h.1 hc.2.1,
        compOps_dropSamplePtC_pt P d h.2 hc.2.2⟩
  | _, _, .iter _ _ body, h, hc | _, _, .findM _ _ body, h, hc | _, _, .anyM _ _ body, h, hc
  | _, _, .mapM _ _ body, h, hc => ⟨hc.1, compOps_dropSamplePtC_pt P body h hc.2⟩
  | _, _, .consumeFirstM _ _ p _, h, hc => ⟨hc.1, compOps_dropSamplePtC_pt P p h hc.2.1, hc.2.2⟩
  | _, _, .foldM _ _ _ f, h, hc => ⟨hc.1, hc.2.1, compOps_dropSamplePtC_pt P f h hc.2.2⟩

/-- `reSampR` + `LiftCompileSessPt.liftSessBaseRed` maps `RedOps sessOkOpB` to
`sessLiftOpPred pureOkOpB`. -/
theorem reSamp_liftSessBaseRedPt_redOps_spqrSplit {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => sessOkOpB o = true) R) :
    RedOps (sessLiftOpPred (fun o => pureOkOpB o = true))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  let P_pure : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop :=
    sessLiftOpPred (fun o => pureOkOpB o = true)
  have hPost : TblPostOps P_pure (sessTblL ℓ Pt W C K Dh encPt encT decT lam) := by
    intro o ho
    rcases o with (((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
    · exact nomatch ho
    all_goals trivial
  have hOr : ∀ o, sessOkOpB o = true →
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true ∨ P_pure o := by
    intro o hQ
    rcases o with (((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _
    · exact Or.inr hQ
    all_goals exact Or.inl rfl
  have hlift := fun {Γ t} (c : Comp _ (withAtomicSmp I) Γ t) hc =>
    compOps_liftC (I := withAtomicSmp I) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam) (stbl := ptStbl ℓ Pt W I)
      hPost c (CompOps.mono hOr c hc)
  have hb : RedOps P_pure (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) :=
    ⟨compOps_dropSamplePtC_pt P_pure _ _ (hlift R.init h.1),
      compOps_dropSamplePtC_pt P_pure _ _ (hlift R.handle h.2.1),
      compOps_dropSamplePtC_pt P_pure _ _ (hlift R.finish h.2.2)⟩
  exact ⟨(compOps_reSampC f P_pure _).mpr hb.1,
    (compOps_reSampC f P_pure _).mpr hb.2.1,
    (compOps_reSampC f P_pure _).mpr hb.2.2⟩

/-- Closed `RedGenOK1 35` at `RAMMacros.none` for `sessSpqrExtCode` on `sessBaseIface …
(extractPtPrfBaseIface ℓ Pt)` under `RedOps (fun o => sessOkOpB o = true) R`. -/
theorem sessBasePtPrf_spqr_redGenOK1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w (64 * ℓ + 2 ^ 26))
    (hSpqr : SpqrStateSplitInline ℓ Pt w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) :
    let hw0 : 0 < w := by omega
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _
      (reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f) _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam)
      (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode))
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R)) := by
  intro hw0 f BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  let J_re := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt)) f
  let A_re : Computational.Proofs.WordRAM.Compile.Interface.AnsPred J_re :=
    sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam
  have hsamp : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCodeOK
      (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := J_re) w RAMMacros.none (aEnc ℓ Pt) A_re 35
      (atomicSampCodeR (I := J_re) w hw0 rfl) := by
    rw [← sEnc_eq_aEnc ℓ Pt]
    exact atomicSampCodeR_ok35' (I := J_re) (qc := BR.domCodec) (ac := BR.pairCodec) A_re hw64 rfl
  rw [reSampEC_sessBase_eq w hw0]
  exact gen_of_exprGen_asmOn
    (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl)
    (atomicSampCodeR (I := J_re) w hw0 rfl)
    (reSampQC f (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0))
    concreteCompMapCfmCode (fun _ => True)
    (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) R))
    (P := sessLiftOpPred (fun o => pureOkOpB o = true))
    (fun e he => compileExpr_sessSpqrExtCode_ok hw64 (by decide) (by omega)
      hSpqr.tbl hSpqr.ok hSpqr.covers e he)
    hsamp
    (sessBasePtPrfQueryCode_ok ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap RAMMacros.none)
    (concreteCompMapCfmCode_ok le_rfl)
    (reSamp_liftSessBaseRedPt_redOps_spqrSplit f hOps)
    ⟨queriesIn_true' _, queriesIn_true' _, queriesIn_true' _⟩
    (by decide)

/-- Closed `RedGenOK1 35` at `RAMMacros.none` for `sessSpqrExtCode` on `sessCoinBaseIface` under
`RedOps (fun o => sessOkOpB o = true) R`. -/
theorem sessCoinBase_spqr_redGenOK1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w (64 * ℓ + 2 ^ 26))
    (hSpqr : SpqrStateSplitInline ℓ Pt w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) :
    let hw0 : 0 < w := by omega
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _
      (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f) _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam)
      (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode))
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)) := by
  intro hw0 f BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  let J_re := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f
  let A_re : Computational.Proofs.WordRAM.Compile.Interface.AnsPred J_re :=
    sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam
  have hsamp : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCodeOK
      (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := J_re) w RAMMacros.none (aEnc ℓ Pt) A_re 35
      (atomicSampCodeR (I := J_re) w hw0 rfl) := by
    rw [← sEnc_eq_aEnc ℓ Pt]
    exact atomicSampCodeR_ok35' (I := J_re) (qc := BR.domCodec) (ac := BR.pairCodec) A_re hw64 rfl
  rw [reSampEC_sessCoinBase_eq w hw0]
  exact gen_of_exprGen_asmOn
    (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl)
    (atomicSampCodeR (I := J_re) w hw0 rfl)
    (reSampQC f (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0))
    concreteCompMapCfmCode (fun _ => True)
    (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))
    (P := sessLiftOpPred (fun o => pureOkOpB o = true))
    (fun e he => compileExpr_sessSpqrExtCode_ok hw64 (by decide) (by omega)
      hSpqr.tbl hSpqr.ok hSpqr.covers e he)
    hsamp
    (sessCoinBaseQueryCode_ok ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap RAMMacros.none)
    (concreteCompMapCfmCode_ok le_rfl)
    (reSamp_liftSessCoinBaseRed_redOps_spqrSplit f hOps)
    ⟨queriesIn_true' _, queriesIn_true' _, queriesIn_true' _⟩
    (by decide)

/-- Run-local `DynKit` for `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)` with `sessSpqrExtCode`. -/
@[expose] noncomputable def sessBasePtPrfSpqrDynKit (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw64 : 64 ≤ w) (hSpqr : SpqrStateSplitInline ℓ Pt w) :
    let hw0 : 0 < w := by omega
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    DynKit (I := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f)
      w RAMMacros.none (aEnc ℓ Pt)
      (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam :
        Computational.Proofs.WordRAM.Compile.Interface.AnsPred (reSampI _ f))
      (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode)) :=
  let hw0 : 0 < w := by omega
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0
  DynKit.ofSize
    (I := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) f)
    (A := (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam :
      Computational.Proofs.WordRAM.Compile.Interface.AnsPred (reSampI _ f)))
    (sessSpqrExtCode_extOKOn_false hSpqr.tbl (by decide))
    (sessBasePtPrf_gsuppFiniteAll hLaw w hw0)
    (sessSpqrExtCode_opTableOKSize hw64 hSpqr)
    (fun _ _ => 6)
    (fun g x => (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0).XQ g x + 6)
    (fun e _ => ExprOps (sessLiftOpPred (fun o => pureOkOpB o = true)) e)
    (fun e ρ he => exprCalls_of_exprOps e ρ he)
    (fun s' _ e ρ _ => by
      rw [reSampEC_sessBase_eq w hw0]
      change (atomicSampCodeR (I := reSampI
        (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
        (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w hw0)) w hw0 rfl).XS s' (e.eval ρ) + 6 ≤ 6
      have h0 :
          (atomicSampCodeR (I := reSampI
            (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
            (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
              (extractPtPrfBaseIface ℓ Pt) w hw0)) w hw0 rfl).XS s' (e.eval ρ) = 0 :=
        unifSampCodeR_XS (atomicBaseRand ℓ Pt w hw0) rfl s' (e.eval ρ)
      omega)
    (fun _ _ _ _ _ => by
      rw [reSampEC_sessBase_eq w hw0]
      exact le_rfl)

/-- Run-local `DynKit` for `sessCoinBaseIface` with `sessSpqrExtCode`. -/
@[expose] noncomputable def sessCoinBaseSpqrDynKit (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw64 : 64 ≤ w) (hSpqr : SpqrStateSplitInline ℓ Pt w) :
    let hw0 : 0 < w := by omega
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    DynKit (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
      w RAMMacros.none (aEnc ℓ Pt)
      (sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam :
        Computational.Proofs.WordRAM.Compile.Interface.AnsPred (reSampI _ f))
      (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode)) :=
  let hw0 : 0 < w := by omega
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  DynKit.ofSize
    (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
    (A := (sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam :
      Computational.Proofs.WordRAM.Compile.Interface.AnsPred (reSampI _ f)))
    (sessSpqrExtCode_extOKOn_false hSpqr.tbl (by decide))
    (sessCoinBase_gsuppFiniteAll hLaw w hw0)
    (sessSpqrExtCode_opTableOKSize hw64 hSpqr)
    (fun _ _ => 6)
    (fun g x => (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0).XQ g x + 6)
    (fun e _ => ExprOps (sessLiftOpPred (fun o => pureOkOpB o = true)) e)
    (fun e ρ he => exprCalls_of_exprOps e ρ he)
    (fun s' _ e ρ _ => by
      rw [reSampEC_sessCoinBase_eq w hw0]
      change (atomicSampCodeR (I := reSampI
        (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)) w hw0 rfl).XS
          s' (e.eval ρ) + 6 ≤ 6
      have h0 :
          (atomicSampCodeR (I := reSampI
            (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
            (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)) w hw0 rfl).XS
              s' (e.eval ρ) = 0 :=
        unifSampCodeR_XS (atomicBaseRand ℓ Pt w hw0) rfl s' (e.eval ρ)
      omega)
    (fun _ _ _ _ _ => by
      rw [reSampEC_sessCoinBase_eq w hw0]
      exact le_rfl)

/-- Concrete `SessBaseRedParams` at `B = 35` using `sessSpqrExtCode` (covering `sessOkOpB`). -/
@[expose] def mkSpkSessBaseParamsSpqr (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) (n q : ℕ)
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool) :
    SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) :=
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl
  let EC := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0)
    (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)
    concreteCompMapCfmCode
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  { B := 35
    E := E
    EC := EC
    rc := nativeRC E EC
      (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R)
      cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n)
      (spkSessXF ℓ q n) }

/-- Concrete `SessCoinBaseRedParams` at `B = 35` using `sessSpqrExtCode` (covering `sessOkOpB`). -/
@[expose] def mkSpkSessCoinParamsSpqr (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) (n q : ℕ)
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) :
    SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl
  let EC := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0)
    (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)
    concreteCompMapCfmCode
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  { B := 35
    E := E
    EC := EC
    rc := nativeRC E EC (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
      cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n)
      (spkSessXF ℓ q n) }

/-- Runtime reachability, `HioD` site-fuel, `smRBits` response-cap, and `compFitsW` invariant
bundle for a `SessG ℓ` reduction over `extractPtPrfBaseIface ℓ Pt`. -/
structure SessBaseRuntimeBounds {ℓ w : ℕ} (n q : ℕ) {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hSpqr : SpqrStateSplitInline ℓ Pt w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool) where
  Reach : rIn.denote → ℕ → R.σ.denote → Prop
  hio : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    HioD (sessBasePtPrfSpqrDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1 hSpqr)
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R))
      (fun t : (SessG ℓ).Domain => (BitCodec.encode t).length ≤ n)
      (Reach x) x q (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
  smR : ∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let R_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) R)
    ∀ v ∈ Computational.Proofs.WordRAM.Compile.Interface.gsupp (reSampI _ f)
        (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Compile.Interface.wireEval R_rs.handle
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      (smRBits t v.1).length ≤ spkSessRespCap ℓ
  fitsInit : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam)
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R)).init (.cons x .nil)
  fitsStep : ∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam)
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R)).handle
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
  fitsFin : ∀ x k s b, k ≤ q → Reach x k s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam)
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R)).finish (.cons s (.cons b .nil))
  reachInit : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let R_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) R)
    ∀ v ∈ Computational.Proofs.WordRAM.Compile.Interface.gsupp (reSampI _ f)
        (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Compile.Interface.wireEval R_rs.init (.cons x .nil)),
      Reach x q v.2
  reachStep : ∀ x k s, k < q → Reach x (k + 1) s →
    ∀ t, (BitCodec.encode t).length ≤ n →
      let hw0 : 0 < w := pos_of_ramWordWindow hWin
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0
      let R_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R)
      ∀ v ∈ Computational.Proofs.WordRAM.Compile.Interface.gsupp (reSampI _ f)
          (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Compile.Interface.wireEval R_rs.handle
            (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        Reach x k v.2

/-- Runtime reachability, `HioD` site-fuel, `smRBits` response-cap, and `compFitsW` invariant
bundle for a `SessG ℓ` reduction over `coinOnlyIface ℓ Pt`. -/
structure SessCoinRuntimeBounds {ℓ w : ℕ} (n q : ℕ) {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hSpqr : SpqrStateSplitInline ℓ Pt w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) where
  Reach : rIn.denote → ℕ → R.σ.denote → Prop
  hio : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    HioD (sessCoinBaseSpqrDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1 hSpqr)
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))
      (fun t : (SessG ℓ).Domain => (BitCodec.encode t).length ≤ n)
      (Reach x) x q (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
  smR : ∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let R_rs := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    ∀ v ∈ Computational.Proofs.WordRAM.Compile.Interface.gsupp (reSampI _ f)
        (sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Compile.Interface.wireEval R_rs.handle
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      (smRBits t v.1).length ≤ spkSessRespCap ℓ
  fitsInit : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam)
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).init (.cons x .nil)
  fitsStep : ∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam)
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).handle
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
  fitsFin : ∀ x k s b, k ≤ q → Reach x k s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam)
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).finish
      (.cons s (.cons b .nil))
  reachInit : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let R_rs := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    ∀ v ∈ Computational.Proofs.WordRAM.Compile.Interface.gsupp (reSampI _ f)
        (sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Compile.Interface.wireEval R_rs.init (.cons x .nil)),
      Reach x q v.2
  reachStep : ∀ x k s, k < q → Reach x (k + 1) s →
    ∀ t, (BitCodec.encode t).length ≤ n →
      let hw0 : 0 < w := pos_of_ramWordWindow hWin
      let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
      let R_rs := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
      ∀ v ∈ Computational.Proofs.WordRAM.Compile.Interface.gsupp (reSampI _ f)
          (sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Compile.Interface.wireEval R_rs.handle
            (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        Reach x k v.2

end SpqrReducers

/-! ## §2. Unconditional `spkLeakRedU` Compilation & `AdvEq` Agreement on `v1SpkHaltedTier1` -/

section SpkLeakRedU

end SpkLeakRedU

/-! ## §3. Unconditional Game-Query Bound & `spkLeakRed` `AdvEq` Assembly -/

section SpkLeakRed

/-- **Unconditional `q + 1` bound on game-side `extractPtPrfBaseIface` queries of
`(v1SpkHaltedTier1 …).spkLeakRed` across all `ℓ, q, qep : ℕ`.** -/
theorem v1SpkHaltedTier1_spkLeakRed_gameQueries_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spkLeakRed.totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q + 1 := by
  dsimp only [v1SpkHaltedTier1]
  rw [mkSpkCostedRedsHalted_spkLeakRed]
  change (spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q
    (Computational.Proofs.SessionCostedHalt.qepClamp qep q)).totalQueries
    (I := extractPtPrfIface ℓ Pt) (fun _ => 1) (fun _ => 0) q ≤ q + 1
  unfold spkLeakRedHaltedTier1
  split_ifs with hℓ
  · simp only [spkLeakRedRInProgHaltedReal, CostedReduction.totalQueries,
      spkInitHaltedC_queries, spkStepHaltedC_queries, Comp.queries]
    omega
  · rw [dummyBoolSessionRed_totalQueries]
    omega

end SpkLeakRed

/-! ## §4. `OuterCoinSimHoles` & `OuterCoinCompileAgree` Assembly -/

section OuterCoin

end OuterCoin

/-! ## §5. Satisfiable Inline-`.ptEq` `hop2` Bundle -/

section SliceAssembly

/-- **Tier-1 `hop2PrgRedK` & `hop2PrfRedK` compiled parameter and `PrgEq`/`AdvEq` bundle**:
carries `hop2PrgRedK : … → ℕ → SessCoinBaseRedParams …` and `hop2PrfRedK : … → ℕ →
SessBaseRedParams …` whose `ExtCodeC` evaluates `.ptEq` (`Pt × Pt → Bool`) inline in Word-RAM via
`BlobEq` (`LawfulBitCodec Pt` gives `(p₁ == p₂) = decide (aEnc ℓ Pt .pt p₁ = aEnc ℓ Pt .pt p₂)`)
with **zero** `RAMInstr.query` instructions, keeping primitive-oracle calls linear (`≤ 70000 +
5500000 * q ≤ spkHopBudgetN q qep ℓ`) across all `q` (`2 * (q + 1) + 25002 < 2 ^ 32`). -/
structure Hop2InlinePtEqTier1 {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (ℓ w n : ℕ) (_hWin : RAMWordWindow w) where
  hop2PrgRedK : (C : Crypto) → (K : MlKem) → (idA idB : IdentityKey) →
    (Dh : DHFun (BitVec 256) Pt) → (encPt : Pt → Bytes) → (encT : Pt → PublicKey) →
    (decT : PublicKey → Option Pt) → (lam : Pt) → (qep q : ℕ) →
    ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam
  hop2PrfRedK : (C : Crypto) → (K : MlKem) → (idA idB : IdentityKey) →
    (Dh : DHFun (BitVec 256) Pt) → (encPt : Pt → Bytes) → (encT : Pt → PublicKey) →
    (decT : PublicKey → Option Pt) → (lam : Pt) → (qep q : ℕ) →
    ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)
  agree_hop2Prg : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
        ∀ j < spkSwapHybridCount, ∀ s X, (sessionClassesAbs Pt ℓ w n q).sess X →
          PrgEq
            (fun rc =>
              CryptoVerification.E2E.RAM.runCoin
                (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt)
                (gameOf (SessG ℓ)) ((0 : BitVec 256), rc) () w q (spkHopBudgetN q qep ℓ)
                (Computational.Proofs.WordRAM.Session.SpkCompile.compileSessCoinBase w
                  (hop2PrgRedK C K idA idB Dh encPt encT decT 0 qep q j) (R_spk.hop2PrgRedK j))
                (fun _ => X) (s, rc))
            (evalSpkSwapPrgHybrid (R_spk.hop2PrgRedK j) s X)
  agree_hop2Prf : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
        ∀ j < spkSwapHybridCount, ∀ s X, (sessionClassesAbs Pt ℓ w n q).sess X →
          AdvEq
            (CryptoVerification.E2E.RAM.runAdv
              (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt)
              (PtPrfG Pt) (gameOf (SessG ℓ)) (0 : BitVec 256) () w q q (spkHopBudgetN q qep ℓ)
              (Computational.Proofs.WordRAM.Session.SpkCompile.compileSessBaseAdv
                (extractPtPrfBaseWireBij ℓ Pt) w
                (hop2PrfRedK C K idA idB Dh encPt encT decT 0 qep q j) (R_spk.hop2PrfRedK j))
              (fun _ => X) s)
            (evalSpkSwapPrfHybrid (R_spk.hop2PrfRedK j) s X)

end SliceAssembly

end Computational.Proofs.WordRAM.Session.SpkOuterCoinSim
