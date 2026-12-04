/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import atomicSpqrStateSplitTbl appears in public SPQR parameter and DynKit definitions
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynInTy and elimDynInitOnlyRed appear in public dynamic runtime-bound transfer theorems
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import SessOK appears in public SpkLiftCtx combinators
public import Computational.Proofs.WordRAM.Session.OuterDFSimHooks  -- proof-setup: allow-public-import outerOpHooks, SnapWFProd, and ghostJoinEval appear in public GhostSnapWFW theorems
public import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim  -- proof-setup: allow-public-import SpqrStateSplitInline, SessBaseRedParams, SessCoinBaseRedParams, and SimHoles appear in public reducers
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
import Computational.Proofs.ReductionDsl.CostAlg.IoWork
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.AutoSessRestRouter
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight `1600` SPQR + `spkOpCapTight` Reducers, `GhostSnapWFW`, `SpkLiftCtx` `SessOK` Combinators, and Generic `elimDynInitOnlyRed` Transfer (`Session/SpkSessOKLib`)

**Not trusted.** Provides the shared Word-RAM runtime-bound infrastructure for `SC4` (`C5`:
`epoch0Red`, `uniformStartRed`, `spkLeakRed`, `hop2PrgRedK`, `hop2PrfRedK`) and `SC1`'s `C9`
dynamic-ID counterparts (`DynIdsCompile`):

1. **Tight `1600`-Multiplier `atomicSpqrStateSplitTbl` & `spkOpCapTight` (`§1`)**:
   * Instantiates `InlineSpqrStateSplit.atomicSpqrStateSplitTbl ℓ Pt w` (`OpTableOKSize` at
     `(1600, 1600)`, eliminating all `SpqrStateSplitInline` hypotheses).
   * Tightens `.spqr .spqrChainNextKey` from `2 ^ 24` to `2048` (`spkOpCapTight`), keeping the
     `25,000`-step `spqrKeyAdvanceComp` loop `< 2 ^ 36` (`≪ 2 ^ 39 = spkSessXS`) while bounding
     every honest `sessPrimImpl` answer (`sessPrimImpl_encode_le_spkOpCapTight`).
   * Generalizes `SpkFlatInputTy` to `2048` bits (`SpkFlatInputTy2048`), covering all static and
     `dynInTy` inputs (`BV256`, `BV256 × BV256`, `BV256 × (BV256 × BV256)`, and `dynInTy` thereof),
     and provides unconditional `sessBaseAdvSimHoles_tight_of_runtime` and
     `sessCoinBaseSimHoles_tight_of_runtime`.
2. **`w ∈ [64, 192]`-Safe `GhostSnapWFW` & `1600`-Slope `sessGateHooks` (`§2`)**:
   * Bounds stored snapshot epochs by `q + 16` (`< 2 ^ w` and `< 2 ^ 73` across all `64 ≤ w ≤ 192`
     under `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`) so `.ghostStateSplit` and
     `.ghostStateJoin` fit at both `w = 64` and `w = 192`, `q > 2 ^ 61`.
   * Upgrades `SessLiftSOK.sessOpWeight_le_of_gate` to `(1600, 1600)` (`sessCw1600`) for
     `qFree` expressions via `NatRange.aExpr` + `ByteRange.aExpr_calls`.
3. **Unified `SpkLiftCtx` `SessOK` Combinators & Generic `elimDynInitOnlyRed` Transfer (`§3–§4`)**:
   * Packages `reSampC ∘ dropSamplePtC ∘ liftC` uniformly across `coinOnlyIface` and
     `extractPtPrfIface`, and proves a single generic runtime-bounds transfer theorem from any
     static `(idA, idB)` family to `DynIdsCompile.elimDynInitOnlyRed` (`0` extra `dynX`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes SessAdv spkHopBudgetN)
open CryptoVerification.E2E.Abstract (sessPrimAnsBudget)
open CryptoVerification.E2E.RAM (PtPrfG SessG SessPrimArgs advWire coinWire gameOf
  sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow TransducerWireSpec)
open ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort AtomicUnifBase B BV256 BV512 Comp
  CostedReduction Env Expr GameCodec GhostStT IdKey Iface Ops PK PtT Sig Ty U32 UniformSamplerTag
  Var atomicBaseSamplers atomicPureOps atomicSamplers atomicSessionOps atomicSig bits coinOnlyIface
  drRecvChainT drSenderChainT e2eSessionCodec extractPtPrfBaseIface ghostJoinEval ghostPartsT
  ghostSplitEval ghostStIo liftRen partyToBool)
open SessionPrim (SessOp SessPrimQuery instBitCodecSessCod sessPrimImpl sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_unit_length lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge exprWork_le_opCharge)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl PostLe SampQTbl TEmbed WireBij guardQ liftC
  liftC_cost_le liftE liftRed postC_get qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTbl sessTblL)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bv8_list_len encode_option_len_le
  encode_option_none_len encode_plain_len encode_prod_len sessPrimImpl_shortAnsAt
  shortAnsAt_sessPrimSigma_iff)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB compMFOpB_covers compMFTbl
  compMFTbl_bnd compOpW compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR SampR asmExtCodeC asmExtRC
  concreteCompMapCfmCode concreteCompMapCfmCode_R concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_query_inr_subset
  mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap
  encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (encode_ghostState_eq
  encode_privateKey_eq_bytesToKey32)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_OK atomicSpqrStateSplitTbl_bnd0
  atomicSpqrStateSplitTbl_covers_spqrStateSplit)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extR
  withInlineE_opTableOKSize_covers)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat OpHooks Sat Shp aExpr
  aExpr_sound valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.QueryG (PrimOKC.mono_time regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS unifSampR unifSamplersR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR
  atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (CallLe bits_mono ioW_le_opCapL opCapL)
open Computational.Proofs.WordRAM.Form1.ByteRange (aExpr_calls)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm spqrCod_adm
  symCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (aFramePt layNoNatTag_sLayPt ptBitsOf
  ptBitsOf_spec sLayPt sLayPt_layEnc_eq_sLay)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (SnapWFProd)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer curveOpDomSer_bits
  extractPtPrfChalSer extractPtPrfChalSer_bits extractPtPrfChalSer_bits_inr flatTimeConst
  grpOpDomSer grpOpDomSer_bits
  layNoNatTag lawful_wireBij_domCodec prefixedFlatSer_time_le ptDecDomSer ptDecDomSer_bits
  ptEncDomSer ptEncDomSer_bits regQ_ge13 sEnc_eq_aEnc samplePtDomSer samplePtDomSer_bits sessDomIn
  sessDomTy sessDom_bitCodec sessDom_noTbl sessOpTagBits spqrFlatOpDomSer spqrFlatOpDomSer_bits
  spqrOpFlat symOpDomSer symOpDomSer_bits valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.Session.AtomicT1 (DynKit HioD)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv appendEnv_get_botVar
  appendEnv_get_wkBotVar botVar dynExtOps dynInTy elimDynComp elimDynExpr elimDynExpr_eval
  instDynComp instDynExpr noLIdsC noLIdsE pureOpLiftSession ren2 wkBotVar)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (adm_dynInTy elimDynInitOnlyRed
  mkInitOnlyDynRed valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessPureOpSz)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (postC_sessTbl_le_one)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK compFitsW_renameM dynX_renameM envHd
  envTl exprFitsW_renameM exprWork_renameM wireEval_renameM)
open Computational.Proofs.WordRAM.Session.FsExtCode (sumInl_extR)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb dropSamplePtC
  dropSamplePtC_cost isSamplePt liftSessBaseRed liftSessCoinBaseRed noSamp
  noSamplePt_sessCoinPt_liftC noSamplePt_sessPt_liftC ptStbl ptStblC reSampEC sessBaseIface
  sessBaseReSampFn sessBaseReSampWireBij sessBaseWireBij sessCoinBaseIface sessCoinBaseReSampFn
  sessCoinBaseReSampWireBij sessCoinBaseWireBij sessCoinPtIface sessPtIface sessTblC withAtomicSmp
  withBaseSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (spqrChainAddEpochDomSer
  spqrChainAddEpochDomSer_bits spqrChainAddEpochDomSer_time_le)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (outerOpHooks
  outerOpHooks_sound sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (compileExpr_sessSpqrExtCode_ok
  pureOkOpB sessOkOpB sessSpqrExtCode sessSpqrExtCode_extOKOn_false)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  sessCallExc sessExc sessExcB sessGateHooks sessGateHooks_sound sessLeaf sessLeafCap
  sessLeafLe_of_sat sessLeaf_io_le)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseAdvSimHoles SessBaseRedParams
  SessCoinBaseRedParams SessCoinBaseSimHoles extractPtPrfBaseWireBij postLe_sessTblC
  ptPrf_primAdd_domain)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  gen_of_exprGen_asmOn nativeRC preReSampAtomicSampCode reSampEC_sessBase_eq
  reSampEC_sessCoinBase_eq sessLiftOpPred sessionRAMTimeMax_fits_headroom)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode_desOK_of_fits
  flatPtCodecCode_serNatOKP nativeWire_decodeOut)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (reSamp_liftSessCoinBaseRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (SpqrStateSplitInline
  reSamp_liftSessBaseRedPt_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (inOK_of_len_le sessClass_allGameQueries
  sessClass_queryBound sessGameCodecCode smRBits smRMaxFlatConst smRSerCode_serNatOKP smR_decR)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_dropSamplePtC_eq
  compNodes_le_size compNodes_liftC_le compQFit_true compReq_reSampC exprNodes_inlOps
  exprNodes_inrOps gsuppFiniteAll_of_layEnc_cap mkCapTagEntry nativeQueryPrimOKNPt_cap
  nativeRC_reSampR_eq sessBasePtPrf_adm sessBasePtPrf_pair_split sessCoinBase_adm
  sessCoinBase_pair_split sessPrimImpl_encode_le_spkOpCap smQDesCode_desOK_sharp spkOpCap
  spkOpCap_le spkSessDelta spkSessDst spkSessFB spkSessHB spkSessRespCap spkSessTD spkSessTS
  spkSessXF spkSessXI spkSessXS)

namespace Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-! ## §1. Tight `1600` SPQR Inline Table, `spkOpCapTight`, `SpkFlatInputTy2048`, & `SimHoles` Reducers -/

section TightSpqrAndCaps

/-- Unconditional `SpqrStateSplitInline` witness from `InlineSpqrStateSplit.atomicSpqrStateSplitTbl`
(`1600 ≤ 16384`, `7 ≤ 32`, `4221 ≤ 32768`, `0 ≤ W`). -/
@[expose] def spqrStateSplitInlineInst (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {w : ℕ}
    (hw64 : 64 ≤ w) : SpqrStateSplitInline ℓ Pt w where
  tbl := atomicSpqrStateSplitTbl ℓ Pt w
  ok := atomicSpqrStateSplitTbl_OK ℓ Pt w 35 hw64
  covers := atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w
  bnd :=
    (atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hw64 (Nat.le_refl w) (compSz ℓ Pt w)
      (fun _ => le_rfl)).mono
      (fun _ _ => Nat.add_le_add
        (Nat.mul_le_mul_right _ (by decide : 1600 ≤ 16384))
        (Nat.mul_le_mul_right _ (by decide : 1600 ≤ 16384)))
      (by decide : 7 ≤ 32)
      (by decide : 4221 ≤ 32768)
      (fun _ => Nat.zero_le _)

private theorem compMFTbl_orElse_spqr1600_bnd {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) :
    TblBnd ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))
      (fun o v => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o v)
      7 4221 w (fun o => 2 ^ 16 + 1024 * (atomicPureOps ℓ Pt).cost o) :=
  TblBnd.orElse
    ((compMFTbl_bnd ℓ Pt w hw64 (N := w) (by omega) (Nat.le_refl w)).mono
      (fun _ _ => Nat.add_le_add
        (Nat.mul_le_mul_right _ (by decide : 1377 ≤ 1600))
        (Nat.mul_le_mul_right _ (by decide : 1377 ≤ 1600)))
      le_rfl le_rfl
      (fun o => by dsimp only [compOpW]; omega))
    ((atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hw64 (Nat.le_refl w) (compSz ℓ Pt w)
      (fun _ => le_rfl)).mono
      (fun _ _ => le_rfl) le_rfl le_rfl (fun _ => Nat.zero_le _))

/-- Tight `(1600, 1600, sessPureOpSz ℓ Pt w)` `OpTableOKSize` for `sessSpqrExtCode` with
`atomicSpqrStateSplitTbl ℓ Pt w` (`64 ≤ w`). -/
theorem sessSpqr1600_opTableOKSize {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) :
    OpTableOKSize
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)).opX
      (sessLiftOpPred (fun o => pureOkOpB o = true)) 1600 1600 (sessPureOpSz ℓ Pt w) := by
  have h0 : OpTableOKSize
      (Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE
        ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))).opX
      (fun o => pureOkOpB o = true) 1600 1600 (compSz ℓ Pt w) := by
    have hcov := withInlineE_opTableOKSize_covers (loopBase (atomicPureOps ℓ Pt))
      ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))
      (compMFTbl_orElse_spqr1600_bnd hw64)
    intro o hp x
    refine hcov o ?_ x
    by_cases hs : o = .spqrStateSplit
    · subst hs
      exact InlineTbl.orElse_covers
        (Or.inr (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w))
    · have hMF : compMFOpB o = true := by
        cases o <;> first | exact absurd rfl hs | exact hp
      exact InlineTbl.orElse_covers (Or.inl (compMFOpB_covers ℓ Pt w hw64 o hMF))
  rintro ((((o₁ | _) | _) | _) | _) ho x
  · exact h0 o₁ ho x
  all_goals exact ho.elim

private theorem loopBase_extR32' (ℓ : ℕ) (Pt : Type) :
    ExtR 32 (loopBase (atomicPureOps ℓ Pt)) where
  findB _ ra rb := by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
  anyB _ ra rb := by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
  mapB _ ra rb := by show max 5 (max ra (rb + 4)) ≤ _; omega
  foldrB _ ra rb rc := by show max 5 (max rb (max (ra + 1) (rc + 4))) ≤ _; omega
  op _ ra := by show ra ≤ _; omega

theorem sessSpqr1600_extR32 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) :
    ExtR 32 (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) :=
  sumInl_extR (sumInl_extR (sumInl_extR (sumInl_extR
    (withInlineE_extR _ _ (loopBase_extR32' ℓ Pt)
      (compMFTbl_orElse_spqr1600_bnd hw64) (by decide : 7 ≤ 32)))))

/-- Tightened per-`SessOp` encoded-answer bit cap:
* `2048` on `.spqr .spqrChainNextKey` (inside `spqrKeyAdvanceComp`'s `25,000`-step loop) and all
  fixed-width `≤ 672`-bit ops;
* `18 * ℓ + 2 ^ 20` on `.sym .aes256CbcEnc`, `.sym .aes256CbcDec`, and `.sym .signalMsgEncode`;
* `2 ^ 20` on `.spqrNegotiateInit`/`.spqrBraidSend`/`.spqrBraidRecv`, `2 ^ 23` on
  `.spqrChainFromVn`/`.spqrChainAddEpoch`, and `2 ^ 17` on `.grp .ptEncBytes` and remaining
  `.spqr` ops (including `.spqrV1InitOp` and ML-KEM-768 ops). -/
@[expose] def spkOpCapTight (ℓ : ℕ) : SessOp → ℕ
  | .sym .aes256CbcEnc => 18 * ℓ + 2 ^ 20
  | .sym .aes256CbcDec => 18 * ℓ + 2 ^ 20
  | .sym .signalMsgEncode => 18 * ℓ + 2 ^ 20
  | .grp .ptEncBytes => 2 ^ 17
  | .spqr .spqrNegotiateInit => 2 ^ 20
  | .spqr .spqrBraidSend => 2 ^ 20
  | .spqr .spqrBraidRecv => 2 ^ 20
  | .spqr .spqrChainFromVn => 2 ^ 23
  | .spqr .spqrChainAddEpoch => 2 ^ 23
  | .spqr .spqrChainNextKey => 2048
  | .spqr _ => 2 ^ 17
  | _ => 2048

theorem spkOpCapTight_le_spkOpCap (ℓ : ℕ) (o : SessOp) :
    spkOpCapTight ℓ o ≤ spkOpCap ℓ o := by
  rcases o with o | o | o | _ | _ | _ | _
  · cases o <;> dsimp only [spkOpCapTight, spkOpCap] <;> omega
  · cases o <;> dsimp only [spkOpCapTight, spkOpCap] <;> omega
  · cases o <;> dsimp only [spkOpCapTight, spkOpCap] <;> omega
  all_goals dsimp only [spkOpCapTight, spkOpCap]; omega

theorem spkOpCapTight_le_outer (ℓ : ℕ) (o : SessOp) :
    spkOpCapTight ℓ o ≤ 18 * ℓ + 2 ^ 23 := by
  rcases o with o | o | o | _ | _ | _ | _
  · cases o <;> dsimp only [spkOpCapTight] <;> omega
  · cases o <;> dsimp only [spkOpCapTight] <;> omega
  · cases o <;> dsimp only [spkOpCapTight] <;> omega
  all_goals dsimp only [spkOpCapTight]; omega

/-- Every honest `sessPrimImpl` output encodes in `≤ spkOpCapTight ℓ q.1` bits. -/
theorem sessPrimImpl_encode_le_spkOpCapTight {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (q : SessPrimQuery ℓ Pt) (a : SessOp.Cod ℓ Pt q.1)
    (ha : a ∈ support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q)) :
    ((instBitCodecSessCod ℓ Pt q.1).encode a).length ≤ spkOpCapTight ℓ q.1 := by
  have hold := sessPrimImpl_encode_le_spkOpCap hPt512 C K Dh encPt encT decT lam q a ha
  have hshort := (shortAnsAt_sessPrimSigma_iff ℓ (sessPrimAnsBudget ℓ) q a).mp
    (sessPrimImpl_shortAnsAt ℓ Pt hPt512 C K Dh encPt encT decT lam q a ha)
  rcases q with ⟨o, x⟩
  rcases o with o | o | o | _ | _ | o | _
  · cases o with
    | aes256CbcEnc =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        obtain ⟨k, iv, pt⟩ := x
        change (BitCodec.encode (SessOp.eval ℓ Pt C K Dh encPt encT decT lam
          (.sym .aes256CbcEnc) (k, iv, pt))).length ≤ 18 * ℓ + 2 ^ 20
        dsimp only [SessOp.eval, SessionPrim.symEval]
        rw [encode_bv8_list_len]
        have htake := List.length_take_le (32 * (ℓ / 32 + 2))
          (CryptoGames.LibsignalSession.aesCbcEncrypt C.E k iv pt.toList)
        have hdiv : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
        omega
    | aes256CbcDec =>
        change (BitCodec.encode a).length ≤ 18 * ℓ + 2 ^ 20
        refine (encode_option_len_le a (8 * ℓ) fun p _ => ?_).trans (by omega)
        rw [encode_plain_len]
    | signalMsgEncode =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        obtain ⟨⟨msgVer, rk, ctr, prevCtr⟩, ct, pqMsg, addr?, idS, idR, macKey⟩ := x
        change (BitCodec.encode (SessOp.eval ℓ Pt C K Dh encPt encT decT lam
          (.sym .signalMsgEncode) ((msgVer, rk, ctr, prevCtr), ct, pqMsg, addr?, idS, idR,
            macKey))).length ≤ 18 * ℓ + 2 ^ 20
        dsimp only [SessOp.eval, SessionPrim.symEval]
        rw [encode_bv8_list_len]
        have htake := List.length_take_le (32 * (2 * (ℓ / 32) + 24))
          (CryptoGames.LibsignalSession.SignalMessage.new C.F
            CryptoVerification.LibsignalProtoCodec.protoSignalCodec msgVer macKey addr? rk ctr
            prevCtr ct idS idR pqMsg).serialized
        have hdiv : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
        omega
    | sessionKeyPairGen | sessionRootCreateChain | chainStep | deriveMsgKeys
    | signalMsgVerifyMac | hmacSha256Op _ | aes256EncBlock | aes256DecBlock => exact hold
  · cases o with
    | ptEncBytes =>
        dsimp only [sessPrimAnsBudget, spkOpCapTight] at hshort ⊢; omega
    | ptBase | ptLam | ptDh | ptIsZero | ptEq | extractPrfTag | rootExpandPrg => exact hold
  · cases o with
    | spqrChainNextKey =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        change (BitCodec.encode (SessionPrim.spqrChainNextKeyEval C.F x.1 x.2)).length ≤ 2048
        dsimp only [SessionPrim.spqrChainNextKeyEval]
        rcases CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.nextKeyInternal
            (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith C.F) x.1 x.2 with
          _ | ⟨next', _, ⟨idx, mkBytes⟩⟩
        · change (BitCodec.encode
            (true, (none : Option (Bytes × BitVec 32 × BitVec 256)))).length ≤ 2048
          rw [encode_prod_len, encode_bool_length, encode_option_none_len]; decide
        · dsimp only
          rw [encode_prod_len, encode_bool_length]
          refine (Nat.add_le_add_left (encode_option_len_le _ 577 fun p hp => ?_) 1).trans
            (by decide)
          injection hp with hp'; subst hp'
          rw [encode_prod_len, encode_prod_len, encode_bv8_list_len, encode_bitVec_length,
            encode_bitVec_length]
          dsimp only
          have ht := List.length_take_le 32 next'
          omega
    | spqrV1InitOp | spqrNegotiateInit | spqrBraidSend | spqrBraidRecv | spqrChainFromVn
    | spqrChainAddEpoch | kem768FromSeed | kem768Encaps1 | kem768Encaps2 | kem768Decaps
    | kem768ValidPk =>
        dsimp only [sessPrimAnsBudget, spkOpCapTight] at hshort ⊢; omega
  · exact hold
  · exact hold
  · exact hold
  · exact hold

/-- Tight per-tag answer cap on `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)`. -/
@[expose] def sessBasePtPrfCapTight (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)).Tag → ℕ
  | .inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
  | .inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ => spkOpCapTight ℓ .ptEnc
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ => spkOpCapTight ℓ (.sym o)
  | .inl ⟨.inl (.inl (.inr o)), _⟩ => spkOpCapTight ℓ (.grp o)
  | .inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ => spkOpCapTight ℓ .ptDec
  | .inl ⟨.inl (.inr (.inr o)), _⟩ => spkOpCapTight ℓ (.curve o)
  | .inl ⟨.inr o, _⟩ => spkOpCapTight ℓ (.spqr o)
  | .inr (.inl _) => 2048
  | .inr (.inr _) => 2 ^ 17

/-- Tight per-tag answer cap on `sessCoinBaseIface`. -/
@[expose] def sessCoinBaseCapTight (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag → ℕ
  | .inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
  | .inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ => spkOpCapTight ℓ .ptEnc
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ => spkOpCapTight ℓ (.sym o)
  | .inl ⟨.inl (.inl (.inr o)), _⟩ => spkOpCapTight ℓ (.grp o)
  | .inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ => spkOpCapTight ℓ .ptDec
  | .inl ⟨.inl (.inr (.inr o)), _⟩ => spkOpCapTight ℓ (.curve o)
  | .inl ⟨.inr o, _⟩ => spkOpCapTight ℓ (.spqr o)
  | .inr (.inl _) => 2048
  | .inr (.inr g₀) => nomatch g₀

theorem sessBasePtPrfCapTight_le_outer (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)).Tag) :
    sessBasePtPrfCapTight ℓ g ≤ 18 * ℓ + 2 ^ 23 := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (_ | _)
  · exact nomatch h
  · exact spkOpCapTight_le_outer ℓ .ptEnc
  · exact spkOpCapTight_le_outer ℓ (.sym o)
  · exact spkOpCapTight_le_outer ℓ (.grp o)
  · exact spkOpCapTight_le_outer ℓ .ptDec
  · exact spkOpCapTight_le_outer ℓ (.curve o)
  · exact spkOpCapTight_le_outer ℓ (.spqr o)
  · dsimp only [sessBasePtPrfCapTight]; omega
  · dsimp only [sessBasePtPrfCapTight]; omega

theorem sessBasePtPrfCapTight_le (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)).Tag) :
    sessBasePtPrfCapTight ℓ g ≤ 64 * ℓ + 2 ^ 26 :=
  (sessBasePtPrfCapTight_le_outer ℓ g).trans (by omega)

theorem sessCoinBaseCapTight_le_outer (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag) :
    sessCoinBaseCapTight ℓ g ≤ 18 * ℓ + 2 ^ 23 := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (_ | g₀)
  · exact nomatch h
  · exact spkOpCapTight_le_outer ℓ .ptEnc
  · exact spkOpCapTight_le_outer ℓ (.sym o)
  · exact spkOpCapTight_le_outer ℓ (.grp o)
  · exact spkOpCapTight_le_outer ℓ .ptDec
  · exact spkOpCapTight_le_outer ℓ (.curve o)
  · exact spkOpCapTight_le_outer ℓ (.spqr o)
  · dsimp only [sessCoinBaseCapTight]; omega
  · exact nomatch g₀

theorem sessCoinBaseCapTight_le (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag) :
    sessCoinBaseCapTight ℓ g ≤ 64 * ℓ + 2 ^ 26 :=
  (sessCoinBaseCapTight_le_outer ℓ g).trans (by omega)

/-- Tight per-tag `AnsPred` on `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)`. -/
@[expose] def sessBasePtPrfAnsPredTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    AnsPred (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) :=
  fun g _ y =>
    (layEnc (aEnc ℓ Pt)
      (sLayPt ℓ Pt _ (adm_noTbl _ (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))) y).length ≤
      sessBasePtPrfCapTight ℓ g

/-- Tight per-tag `AnsPred` on `sessCoinBaseIface`. -/
@[expose] def sessCoinBaseAnsPredTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    AnsPred (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) :=
  fun g _ y =>
    (layEnc (aEnc ℓ Pt)
      (sLayPt ℓ Pt _ (adm_noTbl _ (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g))) y).length ≤
      sessCoinBaseCapTight ℓ g

/-- Tight all-tag `QueryCode` for `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)` using
`sessBasePtPrfCapTight ℓ`. -/
@[expose] def sessBasePtPrfQueryCodeTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryCode (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) :=
  let B := sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)
  let entry : (g : (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)).Tag) →
      _ × ℕ × ℕ × (((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)).dom g).denote → ℕ)
    | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCapTight ℓ .ptEnc)
          (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCapTight ℓ (.sym o))
          (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
          (adm_noTbl _ (symCod_adm o))
    | Sum.inl ⟨.inl (.inl (.inr o)), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCapTight ℓ (.grp o))
          (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
          (adm_noTbl _ (grpCod_adm o))
    | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCapTight ℓ .ptDec)
          (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCapTight ℓ (.curve .decEncCheck))
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck) trivial
    | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCapTight ℓ (.curve .checkRatchetKeyOnCurve))
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve) trivial
    | Sum.inl ⟨.inr o, _⟩ =>
        if ho : spqrOpFlat o = true then
          mkCapTagEntry B w hw0 (spkOpCapTight ℓ (.spqr o))
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
            (adm_noTbl _ (spqrCod_adm o))
        else
          match o, ho with
          | .spqrChainAddEpoch, _ =>
              mkCapTagEntry B w hw0 (spkOpCapTight ℓ (.spqr .spqrChainAddEpoch))
                (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
                (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))
    | Sum.inr (Sum.inl ⟨.base .pt, _⟩) =>
        mkCapTagEntry B w hw0 2048
          (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inr (Sum.inl ⟨.bool, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.index _, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv128, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv256, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv512, h⟩) => nomatch h
    | Sum.inr (Sum.inr ()) =>
        mkCapTagEntry B w hw0 (2 ^ 17)
          (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]) trivial
  { gQ := fun g => (entry g).1
    lQ := fun g => (entry g).2.1
    rQ := fun g => (entry g).2.2.1
    XQ := fun g => (entry g).2.2.2 }

/-- Tight all-tag `QueryCode` for `sessCoinBaseIface` using `sessCoinBaseCapTight ℓ`. -/
@[expose] def sessCoinBaseQueryCodeTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryCode (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) :=
  let B := sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam
  let entry : (g : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag) →
      _ × ℕ × ℕ × (((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).dom g).denote → ℕ)
    | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCapTight ℓ .ptEnc)
          (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []) trivial
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCapTight ℓ (.sym o))
          (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
          (adm_noTbl _ (symCod_adm o))
    | Sum.inl ⟨.inl (.inl (.inr o)), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCapTight ℓ (.grp o))
          (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
          (adm_noTbl _ (grpCod_adm o))
    | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCapTight ℓ .ptDec)
          (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []) trivial
    | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCapTight ℓ (.curve .decEncCheck))
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .decEncCheck) trivial
    | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩ =>
        mkCapTagEntry B w hw0 (spkOpCapTight ℓ (.curve .checkRatchetKeyOnCurve))
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .checkRatchetKeyOnCurve) trivial
    | Sum.inl ⟨.inr o, _⟩ =>
        if ho : spqrOpFlat o = true then
          mkCapTagEntry B w hw0 (spkOpCapTight ℓ (.spqr o))
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho)
            (adm_noTbl _ (spqrCod_adm o))
        else
          match o, ho with
          | .spqrChainAddEpoch, _ =>
              mkCapTagEntry B w hw0 (spkOpCapTight ℓ (.spqr .spqrChainAddEpoch))
                (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
                (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))
    | Sum.inr (Sum.inl ⟨.base .pt, _⟩) =>
        mkCapTagEntry B w hw0 2048
          (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []) trivial
    | Sum.inr (Sum.inl ⟨.bool, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.index _, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv128, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv256, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv512, h⟩) => nomatch h
    | Sum.inr (Sum.inr g₀) => nomatch g₀
  { gQ := fun g => (entry g).1
    lQ := fun g => (entry g).2.1
    rQ := fun g => (entry g).2.2.1
    XQ := fun g => (entry g).2.2.2 }

theorem sessBasePtPrfQueryCodeTight_ok (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f)
      w M (aEnc ℓ Pt) (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam) Bmul
      (fun _ => True)
      (reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) := by
  intro f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  let J_rs := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)) f
  have hdec : ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      BitCodec.decode (α := Σ g' : J_rs.Tag, (J_rs.dom g').denote) (BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)) =
      some (⟨g, x⟩, []) := fun g x => by simpa using lawful_wireBij_domCodec BR (ptPrf_primAdd_domain ℓ Pt hLaw) ⟨g, x⟩ []
  have hsplit := sessBasePtPrf_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0
  have htag : ∀ (g : J_rs.Tag)
      (hno : layNoNatTag (sLayPt ℓ Pt (J_rs.cod g) (adm_noTbl (J_rs.cod g) (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))) = true)
      (S0 : NSerI w (aEnc ℓ Pt) regQ (J_rs.dom g) [])
      (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)), _ := fun g hno S0 hbits =>
    PrimOKC.mono_time (M := M)
      (nativeQueryPrimOKNPt_cap (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
        (M := M) hw0 (sessBasePtPrfCapTight ℓ) g (fits_mono (sessBasePtPrfCapTight_le ℓ g) hcap) hPt
        (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam) hno S0 hbits (hdec g) hsplit)
      (fun _ => Nat.le_add_left _ (Bmul * J_rs.qCost g))
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)) _
  · exact nomatch h
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) rfl (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩) ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl)) (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o) (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
  · exact htag (.inl ⟨.inl (.inl (.inr o)), h⟩) ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl)) (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o) (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
  · exact htag (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) rfl (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
  · exact htag (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) rfl (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck) (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
  · exact htag (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) rfl (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve) (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
  · by_cases ho : spqrOpFlat o = true
    · dsimp only [reSampQC, sessBasePtPrfQueryCodeTight]; simp only [ho, ↓reduceDIte]
      exact htag (.inl ⟨.inr o, h⟩) ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
        (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho) (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      dsimp only [reSampQC, sessBasePtPrfQueryCodeTight]
      simp only [show spqrOpFlat .spqrChainAddEpoch = false from rfl, Bool.false_eq_true, ↓reduceDIte]
      exact htag (.inl ⟨.inr .spqrChainAddEpoch, h⟩) rfl (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
  · rcases s with _ | _ | (_ | _ | _ | _) <;>
      first | exact Bool.noConfusion hs | exact htag (.inr (.inl ⟨.base .pt, hs⟩)) rfl (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ())
  · exact htag (.inr (.inr ())) rfl (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]) (extractPtPrfChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13)

theorem sessCoinBaseQueryCodeTight_ok (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros) :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
      w M (aEnc ℓ Pt) (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam) Bmul
      (fun _ => True)
      (reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) := by
  intro f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  let J_rs := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f
  have hdec : ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      BitCodec.decode (α := Σ g' : J_rs.Tag, (J_rs.dom g').denote) (BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)) =
      some (⟨g, x⟩, []) := fun g x => by
    simpa using lawful_wireBij_domCodec BR (Computational.Proofs.WordRAM.Form1.SessionCodecsLawful.lawful_sessPrimQuery ℓ Pt hLaw) ⟨g, x⟩ []
  have hsplit := sessCoinBase_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0
  have htag : ∀ (g : J_rs.Tag)
      (hno : layNoNatTag (sLayPt ℓ Pt (J_rs.cod g) (adm_noTbl (J_rs.cod g) (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g))) = true)
      (S0 : NSerI w (aEnc ℓ Pt) regQ (J_rs.dom g) [])
      (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)), _ := fun g hno S0 hbits =>
    PrimOKC.mono_time (M := M)
      (nativeQueryPrimOKNPt_cap (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
        (M := M) hw0 (sessCoinBaseCapTight ℓ) g (fits_mono (sessCoinBaseCapTight_le ℓ g) hcap) hPt
        (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam) hno S0 hbits (hdec g) hsplit)
      (fun _ => Nat.le_add_left _ (Bmul * J_rs.qCost g))
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)) _
  · exact nomatch h
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) rfl (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []) (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩) ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl)) (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o) (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
  · exact htag (.inl ⟨.inl (.inl (.inr o)), h⟩) ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl)) (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o) (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
  · exact htag (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) rfl (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []) (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
  · exact htag (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) rfl (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .decEncCheck) (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .decEncCheck)
  · exact htag (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) rfl (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .checkRatchetKeyOnCurve) (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .checkRatchetKeyOnCurve)
  · by_cases ho : spqrOpFlat o = true
    · dsimp only [reSampQC, sessCoinBaseQueryCodeTight]; simp only [ho, ↓reduceDIte]
      exact htag (.inl ⟨.inr o, h⟩) ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
        (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho) (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho)
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      dsimp only [reSampQC, sessCoinBaseQueryCodeTight]
      simp only [show spqrOpFlat .spqrChainAddEpoch = false from rfl, Bool.false_eq_true, ↓reduceDIte]
      exact htag (.inl ⟨.inr .spqrChainAddEpoch, h⟩) rfl (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []) (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
  · rcases s with _ | _ | (_ | _ | _ | _) <;>
      first | exact Bool.noConfusion hs | exact htag (.inr (.inl ⟨.base .pt, hs⟩)) rfl (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []) (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] ())
  · exact nomatch g₀

theorem sessBasePtPrf_gsuppFiniteAll_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt))
        (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w hw0))
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam) :=
  gsuppFiniteAll_of_layEnc_cap
    (I := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
      (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0))
    hLaw (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam) (sessBasePtPrfCapTight ℓ)

theorem sessCoinBase_gsuppFiniteAll_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) :
    GsuppFiniteAll
      (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam) :=
  gsuppFiniteAll_of_layEnc_cap
    (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
      (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))
    hLaw (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam) (sessCoinBaseCapTight ℓ)

private theorem wireBij_support_ansFwd_dec_local {S : Sig} {ιW : Type} {W : OracleSpec ιW}
    {ιM : Type} {M : OracleSpec ιM} (sim : QueryImpl (unifSpec + W) (OracleComp M))
    {J : Iface S (unifSpec + W)} (B : WireBij W J) (g : J.Tag) (x : (J.dom g).denote)
    (u : (unifSpec + W).Range (J.enc g x)) (hu : u ∈ support (sim (J.enc g x))) :
    ∃ (u' : W.Range (B.toQ g x)),
      u' ∈ support (sim (.inr (B.toQ g x))) ∧ B.ansFwd g x (J.dec g x u) = u' := by
  have haux : ∀ {q0 : (unifSpec + W).Domain} (hq : q0 = .inr (B.toQ g x))
      (dec0 : (unifSpec + W).Range q0 → (J.cod g).denote) (hdec : HEq dec0 (B.ansBack g x))
      (u0 : (unifSpec + W).Range q0), u0 ∈ support (sim q0) →
      ∃ u', u' ∈ support (sim (.inr (B.toQ g x))) ∧ B.ansFwd g x (dec0 u0) = u' := by
    intro q0 hq dec0 hdec u0 hu0
    subst hq; cases eq_of_heq hdec
    exact ⟨u0, hu0, B.fwd_back g x u0⟩
  exact haux (B.enc_eq g x) (J.dec g x) (B.dec_heq g x) u hu

private theorem sessBasePtPrf_ans_layEnc' (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (g' : (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)).Tag)
    (x : ((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)).dom g').denote)
    (y : ((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)).cod g').denote)
    (hno : ((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)).cod g').NoTbl) :
    Computational.Proofs.WordRAM.Session.Fig8ExtCode.primAddAnsBits
        ((sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)).toQ g' x)
        ((sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)).ansFwd g' x y) =
      layEnc (aEnc ℓ Pt)
        (Computational.Proofs.WordRAM.Native.SessLay.sLay ℓ Pt
          ((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt)).cod g')
          hno)
        y := by
  rcases g' with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)
  · exact nomatch h
  · exact (sLay_layEnc PK hno y).symm
  · exact (Computational.Proofs.WordRAM.Native.SessAnsBridge.symCod_layEnc o hno y).symm
  · exact (Computational.Proofs.WordRAM.Native.SessAnsBridge.grpCod_layEnc o hno y).symm
  · exact (sLay_layEnc (.opt PtT) hno y).symm
  · exact (sLay_layEnc .bool hno y).symm
  · exact (sLay_layEnc .bool hno y).symm
  · exact (Computational.Proofs.WordRAM.Native.SessAnsBridge.spqrCod_layEnc o hno y).symm
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact (sLay_layEnc PtT hno y).symm
  · exact (sLay_layEnc BV256 hno y).symm

private theorem sessCoinBase_ans_layEnc' (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (g' : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag)
    (x : ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).dom g').denote)
    (y : ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).cod g').denote)
    (hno : ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).cod g').NoTbl) :
    (instBitCodecSessCod ℓ Pt
        ((sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).toQ g' x).1).encode
        ((sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).ansFwd g' x y) =
      layEnc (aEnc ℓ Pt)
        (Computational.Proofs.WordRAM.Native.SessLay.sLay ℓ Pt
          ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).cod g') hno)
        y := by
  rcases g' with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)
  · exact nomatch h
  · exact (sLay_layEnc PK hno y).symm
  · exact (Computational.Proofs.WordRAM.Native.SessAnsBridge.symCod_layEnc o hno y).symm
  · exact (Computational.Proofs.WordRAM.Native.SessAnsBridge.grpCod_layEnc o hno y).symm
  · exact (sLay_layEnc (.opt PtT) hno y).symm
  · exact (sLay_layEnc .bool hno y).symm
  · exact (sLay_layEnc .bool hno y).symm
  · exact (Computational.Proofs.WordRAM.Native.SessAnsBridge.spqrCod_layEnc o hno y).symm
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact (sLay_layEnc PtT hno y).symm
  · exact nomatch g₀

theorem sessBasePtPrf_himpl_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)
    ∀ (g' : J.Tag) (x' : (J.dom g').denote)
      (u : ((unifSpec + (sessPrimSpec ℓ Pt + PtPrfG Pt)).Range (J.enc g' x'))),
      u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv (PtPrfG Pt)
          (J.enc g' x')) →
      sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam g' x' (J.dec g' x' u) := by
  intro J g' x' u hu
  let B := sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)
  obtain ⟨u', hu', hfwd⟩ := wireBij_support_ansFwd_dec_local
    ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv (PtPrfG Pt)) B g' x' u hu
  show (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J.cod g') _) (J.dec g' x' u)).length ≤
    sessBasePtPrfCapTight ℓ g'
  rw [sLayPt_layEnc_eq_sLay,
    ← sessBasePtPrf_ans_layEnc' ℓ Pt C K Dh encPt encT decT lam g' x' (J.dec g' x' u) _, hfwd]
  clear hfwd
  have hcap : (match B.toQ g' x' with
      | .inl q => spkOpCapTight ℓ q.1
      | .inr _ => 256) ≤ sessBasePtPrfCapTight ℓ g' := by
    rcases g' with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)
    · exact nomatch h
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs | exact le_rfl
    · dsimp only [B, sessBaseWireBij, LiftCompileSessPt.sessPtWireBij,
        LiftCompileSessPt.sessPtToQ, WireBij.lift, extractPtPrfBaseWireBij, sessBasePtPrfCapTight]
      decide
  revert u' hu' hcap
  cases B.toQ g' x' with
  | inl q =>
    intro u' hu' hcap
    have hmem : u' ∈ support (liftM (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q) :
        OracleComp (unifSpec + PtPrfG Pt) _) := hu'
    rw [← liftComp_eq_liftM, support_liftComp] at hmem
    exact (sessPrimImpl_encode_le_spkOpCapTight hPt512 C K Dh encPt encT decT lam q u' hmem).trans
      hcap
  | inr _ =>
    intro u' _ hcap
    let u0 : BitVec 256 := u'
    change (BitCodec.encode u0).length ≤ _
    rw [encode_bitVec_length]
    exact hcap

theorem sessCoinBase_himpl_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    ∀ (g' : J.Tag) (x' : (J.dom g').denote)
      (u : ((unifSpec + sessPrimSpec ℓ Pt).Range (J.enc g' x'))),
      u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simCoin (J.enc g' x')) →
      sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam g' x' (J.dec g' x' u) := by
  intro J g' x' u hu
  let B := sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam
  obtain ⟨u', hu', hfwd⟩ := wireBij_support_ansFwd_dec_local
    ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simCoin) B g' x' u hu
  show (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J.cod g') _) (J.dec g' x' u)).length ≤
    sessCoinBaseCapTight ℓ g'
  rw [sLayPt_layEnc_eq_sLay,
    ← sessCoinBase_ans_layEnc' ℓ Pt C K Dh encPt encT decT lam g' x' (J.dec g' x' u) _, hfwd]
  have hcap : spkOpCapTight ℓ (B.toQ g' x').1 ≤ sessCoinBaseCapTight ℓ g' := by
    rcases g' with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)
    · exact nomatch h
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs | exact le_rfl
    · exact nomatch g₀
  exact (sessPrimImpl_encode_le_spkOpCapTight hPt512 C K Dh encPt encT decT lam
    (B.toQ g' x') u' hu').trans hcap

private theorem queriesIn_true_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn (fun _ : I.Tag => True) c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => trivial
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_true_local c, queriesIn_true_local k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_true_local b

private theorem sessSpqr_tight_redGenOK1_core {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) (unifSpec + T)}
    (hSmp : J.smp = atomicBaseSamplers ℓ Pt)
    {f : SampFn J} (hRand : (reSampI J f).smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)))
    [BitCodec (Σ g : (reSampI J f).Tag, ((reSampI J f).dom g).denote)]
    [BitCodec (Σ q' : (Σ g : (reSampI J f).Tag, ((reSampI J f).dom g).denote), (wireSpec (reSampI J f)).Range q')]
    {A : AnsPred (reSampI J f)} {QC : QueryCode J}
    (hQC : QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := reSampI J f)
      w RAMMacros.none (aEnc ℓ Pt) A 35 (fun _ => True) (reSampQC f QC))
    (hECeq : reSampEC f (asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (preReSampAtomicSampCode hSmp w (by omega)) QC concreteCompMapCfmCode) =
      asmExtCodeC (atomicSampCodeR (I := reSampI J f) w (by omega) hRand) (reSampQC f QC) concreteCompMapCfmCode)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R_rs : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (reSampI J f) G Cd rIn aIn aOut out)
    (hOpsRs : RedOps (sessLiftOpPred (fun o => pureOkOpB o = true)) R_rs) :
    RedGenOK1 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := reSampI J f)
      35 w RAMMacros.none (aEnc ℓ Pt) A
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode hSmp w (by omega)) QC concreteCompMapCfmCode))
      R_rs := by
  have hsamp : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCodeOK
      (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := reSampI J f) w RAMMacros.none (aEnc ℓ Pt) A 35
      (atomicSampCodeR (I := reSampI J f) w (by omega) hRand) := by
    rw [← sEnc_eq_aEnc ℓ Pt]; exact atomicSampCodeR_ok35' (I := reSampI J f) A hw64 hRand
  rw [hECeq]
  exact gen_of_exprGen_asmOn
    (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
    (atomicSampCodeR (I := reSampI J f) w (by omega) hRand) (reSampQC f QC) concreteCompMapCfmCode
    (fun _ => True) R_rs (P := sessLiftOpPred (fun o => pureOkOpB o = true))
    (fun e he => compileExpr_sessSpqrExtCode_ok hw64 (by decide) (by omega)
      (atomicSpqrStateSplitTbl ℓ Pt w) (atomicSpqrStateSplitTbl_OK ℓ Pt w 35 hw64)
      (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w) e he)
    hsamp hQC (concreteCompMapCfmCode_ok le_rfl) hOpsRs
    ⟨queriesIn_true_local _, queriesIn_true_local _, queriesIn_true_local _⟩ (by decide)

theorem sessBasePtPrf_tight_redGenOK1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w (64 * ℓ + 2 ^ 26))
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
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode))
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R)) := by
  intro hw0 f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  exact sessSpqr_tight_redGenOK1_core hw64 hw192 rfl rfl
    (sessBasePtPrfQueryCodeTight_ok ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap RAMMacros.none)
    (reSampEC_sessBase_eq w hw0 _) _ (reSamp_liftSessBaseRedPt_redOps_spqrSplit f hOps)

theorem sessCoinBase_tight_redGenOK1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w (64 * ℓ + 2 ^ 26))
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
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode))
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)) := by
  intro hw0 f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  exact sessSpqr_tight_redGenOK1_core hw64 hw192 rfl rfl
    (sessCoinBaseQueryCodeTight_ok ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap RAMMacros.none)
    (reSampEC_sessCoinBase_eq w hw0 _) _ (reSamp_liftSessCoinBaseRed_redOps_spqrSplit f hOps)

@[expose] noncomputable def sessSpqr_tight_dynKit_core {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) (unifSpec + T)}
    (hSmp : J.smp = atomicBaseSamplers ℓ Pt)
    (f : SampFn J) (hRand : (reSampI J f).smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)))
    (A : AnsPred (reSampI J f)) (hFin : GsuppFiniteAll (reSampI J f) A)
    (QC : QueryCode J)
    (hECeq : reSampEC f (asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (preReSampAtomicSampCode hSmp w (by omega)) QC concreteCompMapCfmCode) =
      asmExtCodeC (atomicSampCodeR (I := reSampI J f) w (by omega) hRand) (reSampQC f QC) concreteCompMapCfmCode) :
    DynKit (I := reSampI J f) w RAMMacros.none (aEnc ℓ Pt) A
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode hSmp w (by omega)) QC concreteCompMapCfmCode)) :=
  DynKit.ofSize (I := reSampI J f) (A := A)
    (sessSpqrExtCode_extOKOn_false (atomicSpqrStateSplitTbl ℓ Pt w) (by decide)) hFin
    (sessSpqr1600_opTableOKSize hw64) (fun _ _ => 6) (fun g x => QC.XQ g x + 6)
    (fun e _ => ExprOps (sessLiftOpPred (fun o => pureOkOpB o = true)) e)
    (fun e ρ he => exprCalls_of_exprOps e ρ he)
    (fun s' _ e ρ _ => by
      rw [hECeq]
      change (atomicSampCodeR (I := reSampI J f) w (by omega) hRand).XS s' (e.eval ρ) + 6 ≤ 6
      have h0 : (atomicSampCodeR (I := reSampI J f) w (by omega) hRand).XS s' (e.eval ρ) = 0 :=
        unifSampCodeR_XS (atomicBaseRand ℓ Pt w (by omega)) hRand s' (e.eval ρ)
      omega)
    (fun _ _ _ _ _ => by rw [hECeq]; exact le_rfl)

/-- Tight `(1600, 1600)` run-local `DynKit` for `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)`. -/
@[expose] noncomputable def sessBasePtPrfTightDynKit (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw64 : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    DynKit (I := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f)
      w RAMMacros.none (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam : AnsPred (reSampI _ f))
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode)) :=
  sessSpqr_tight_dynKit_core hw64 rfl
    (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w (by omega)) rfl
    (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
    (sessBasePtPrf_gsuppFiniteAll_tight hLaw w (by omega))
    (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w (by omega))
    (reSampEC_sessBase_eq w (by omega) _)

/-- Tight `(1600, 1600)` run-local `DynKit` for `sessCoinBaseIface`. -/
@[expose] noncomputable def sessCoinBaseTightDynKit (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw64 : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    DynKit (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
      w RAMMacros.none (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam : AnsPred (reSampI _ f))
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode)) :=
  sessSpqr_tight_dynKit_core hw64 rfl
    (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (by omega)) rfl
    (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
    (sessCoinBase_gsuppFiniteAll_tight hLaw w (by omega))
    (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w (by omega))
    (reSampEC_sessCoinBase_eq w (by omega) _)

/-- Concrete `SessBaseRedParams` at `B = 35` using `atomicSpqrStateSplitTbl` and
`sessBasePtPrfQueryCodeTight`. -/
@[expose] def mkSpkSessBaseParamsTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n q : ℕ) {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool) :
    SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) :=
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let EC := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0)
    (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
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

/-- Concrete `SessCoinBaseRedParams` at `B = 35` using `atomicSpqrStateSplitTbl` and
`sessCoinBaseQueryCodeTight`. -/
@[expose] def mkSpkSessCoinParamsTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n q : ℕ) {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) :
    SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let EC := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0)
    (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
    concreteCompMapCfmCode
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  { B := 35
    E := E
    EC := EC
    rc := nativeRC E EC (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
      cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n)
      (spkSessXF ℓ q n) }

/-- Input-type obligations on `rIn` with `≤ 2048`-bit ceiling, covering static and `dynInTy`
inputs simultaneously (`BV256`, `BV256 × BV256`, `BV256 × (BV256 × BV256)`, and `dynInTy` of
each). -/
structure SpkFlatInputTy2048 (ℓ w n : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (rIn : Ty (atomicSig ℓ Pt)) [BitCodec rIn.denote] : Prop where
  hadm : adm ℓ Pt rIn = true
  hno : layNoNatTag (sLayPt ℓ Pt rIn (adm_noTbl rIn hadm)) = true
  hdes_eq : ∀ hw0 o,
    (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).des rIn o =
      (Computational.Proofs.WordRAM.Session.SpkLeakUSim.flatPtCodecCode ℓ Pt w hw0
        (spkSessTD ℓ n) (spkSessTS ℓ)).des rIn o
  hdesLen_eq : ∀ hw0,
    (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn =
      (Computational.Proofs.WordRAM.Session.SpkLeakUSim.flatPtCodecCode ℓ Pt w hw0
        (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn
  henc : ∀ x : rIn.denote,
    BitCodec.encode x = (rIn.bitCodec (adm_noTbl rIn hadm)).encode x ∧
    (BitCodec.encode x).length ≤ 2048 ∧
    4 + ndesTD (sLayPt ℓ Pt rIn (adm_noTbl rIn hadm)) w (BitCodec.encode x).length ≤ spkSessTD ℓ n

private theorem mkSpkFlatInputTy2048 {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (k : ℕ) (hk : k ≤ 2048)
    (hadm : adm ℓ Pt rIn = true) (hno : layNoNatTag (sLayPt ℓ Pt rIn (adm_noTbl rIn hadm)) = true)
    (hdes : ∀ hw0 o, (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).des rIn o =
      (Computational.Proofs.WordRAM.Session.SpkLeakUSim.flatPtCodecCode ℓ Pt w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).des rIn o)
    (hdesLen : ∀ hw0, (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn =
      (Computational.Proofs.WordRAM.Session.SpkLeakUSim.flatPtCodecCode ℓ Pt w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn)
    (heq : ∀ x : rIn.denote, BitCodec.encode x = (rIn.bitCodec (adm_noTbl rIn hadm)).encode x)
    (hlen : ∀ x : rIn.denote, (BitCodec.encode x).length = k)
    (hnd : 4 + ndesTD (sLayPt ℓ Pt rIn (adm_noTbl rIn hadm)) w k ≤ spkSessTD ℓ n) :
    SpkFlatInputTy2048 ℓ w n Pt rIn :=
  ⟨hadm, hno, hdes, hdesLen, fun x => ⟨heq x, by rw [hlen x]; exact hk, by rw [hlen x]; exact hnd⟩⟩

theorem spkFlatInputTy2048_bv256 (ℓ w n : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (hw192 : w ≤ 192) :
    SpkFlatInputTy2048 ℓ w n Pt BV256 :=
  mkSpkFlatInputTy2048 256 (by decide) rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) encode_bitVec_length
    (by dsimp only [ndesTD, layK, sLayPt, aFramePt, Option.getD, Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size, spkSessTD]; omega)

theorem spkFlatInputTy2048_prod_bv256 (ℓ w n : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (hw192 : w ≤ 192) :
    SpkFlatInputTy2048 ℓ w n Pt (.prod BV256 BV256) :=
  mkSpkFlatInputTy2048 512 (by decide) rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => by change (BitCodec.encode x.1 ++ BitCodec.encode x.2).length = 512; rw [List.length_append, encode_bitVec_length, encode_bitVec_length])
    (by dsimp only [ndesTD, layK, sLayPt, aFramePt, Option.getD, Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size, spkSessTD]; omega)

theorem spkFlatInputTy2048_dynInTy_bv256 (ℓ w n : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (hw192 : w ≤ 192) :
    SpkFlatInputTy2048 ℓ w n Pt (dynInTy BV256) :=
  mkSpkFlatInputTy2048 768 (by decide) rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => by change ((BitCodec.encode x.1.1 ++ BitCodec.encode x.1.2) ++ BitCodec.encode x.2).length = 768
                 rw [List.length_append, List.length_append, encode_identityKey_len, encode_identityKey_len, encode_bitVec_length])
    (by dsimp only [dynInTy, IdsT, ndesTD, layK, sLayPt, aFramePt, Option.getD, Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size, spkSessTD]; omega)

theorem spkFlatInputTy2048_dynInTy_prod_bv256 (ℓ w n : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (hw192 : w ≤ 192) :
    SpkFlatInputTy2048 ℓ w n Pt (dynInTy (.prod BV256 BV256)) :=
  mkSpkFlatInputTy2048 1024 (by decide) rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => by change ((BitCodec.encode x.1.1 ++ BitCodec.encode x.1.2) ++ (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2)).length = 1024
                 rw [List.length_append, List.length_append, List.length_append, encode_identityKey_len, encode_identityKey_len, encode_bitVec_length, encode_bitVec_length])
    (by dsimp only [dynInTy, IdsT, ndesTD, layK, sLayPt, aFramePt, Option.getD, Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size, spkSessTD]; omega)

theorem spkFlatInputTy2048_dynInTy_hop2Chall (ℓ w n : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (hw192 : w ≤ 192) :
    SpkFlatInputTy2048 ℓ w n Pt (dynInTy (.prod BV256 (.prod BV256 BV256))) :=
  mkSpkFlatInputTy2048 1280 (by decide) rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => by change ((BitCodec.encode x.1.1 ++ BitCodec.encode x.1.2) ++ (BitCodec.encode x.2.1 ++ (BitCodec.encode x.2.2.1 ++ BitCodec.encode x.2.2.2))).length = 1280
                 rw [List.length_append, List.length_append, List.length_append, List.length_append, encode_identityKey_len, encode_identityKey_len, encode_bitVec_length, encode_bitVec_length, encode_bitVec_length])
    (by dsimp only [dynInTy, IdsT, ndesTD, layK, sLayPt, aFramePt, Option.getD, Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size, spkSessTD]; omega)

private theorem preReSampAtomicSampCode_R32' {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type}
    {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (hJ : J.smp = atomicBaseSamplers ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    SampR 32 (preReSampAtomicSampCode hJ w hw0) := by
  rcases J with ⟨_, _, _, _, _, _, _, _, smp⟩
  dsimp only at hJ; subst hJ
  exact ⟨fun _ => by change 1 + 2 ≤ 32; decide⟩

private theorem sessBasePtPrfQueryCodeTight_R32 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryR 32 (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) where
  req_le g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)
    · exact nomatch h
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · dsimp only [sessBasePtPrfQueryCodeTight]; by_cases ho : spqrOpFlat o = true
      · simp only [ho, ↓reduceDIte]; change 1 + 2 ≤ 32; decide
      · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
        subst ho'; simp only [show spqrOpFlat .spqrChainAddEpoch = false from rfl, Bool.false_eq_true, ↓reduceDIte]
        change 1 + 2 ≤ 32; decide
    · rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs | (change 1 + 2 ≤ 32; decide)
    · change 1 + 2 ≤ 32; decide

private theorem sessCoinBaseQueryCodeTight_R32 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryR 32 (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) where
  req_le g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)
    · exact nomatch h
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · change 1 + 2 ≤ 32; decide
    · dsimp only [sessCoinBaseQueryCodeTight]; by_cases ho : spqrOpFlat o = true
      · simp only [ho, ↓reduceDIte]; change 1 + 2 ≤ 32; decide
      · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
        subst ho'; simp only [show spqrOpFlat .spqrChainAddEpoch = false from rfl, Bool.false_eq_true, ↓reduceDIte]
        change 1 + 2 ≤ 32; decide
    · rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs | (change 1 + 2 ≤ 32; decide)
    · exact nomatch g₀

private theorem opQ_map_inl_nodes_local {S : Sig} {O₁ O₂ : Ops S} {ι' : Type}
    {T' : OracleSpec ι'} {o : O₁.Op} :
    ∀ (opt : Option (Computational.Proofs.ReductionDsl.OpQuery.OpQ O₁ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        Computational.Proofs.ReductionDsl.OpQuery.OpQ.mk (O := O₁.sum O₂) (o := .inl o)
          io.q io.raw io.dec (io.post.inlOps (O₂ := O₂))).isSome = true),
      exprNodes (((opt.map fun io =>
        Computational.Proofs.ReductionDsl.OpQuery.OpQ.mk (O := O₁.sum O₂) (o := .inl o)
          io.q io.raw io.dec (io.post.inlOps (O₂ := O₂))).get hm).post) =
        exprNodes ((opt.get h).post)
  | some _, _, _ => exprNodes_inlOps _

private theorem opQ_map_inr_nodes_local {S : Sig} {O₁ O₂ : Ops S} {ι' : Type}
    {T' : OracleSpec ι'} {o : O₂.Op} :
    ∀ (opt : Option (Computational.Proofs.ReductionDsl.OpQuery.OpQ O₂ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        Computational.Proofs.ReductionDsl.OpQuery.OpQ.mk (O := O₁.sum O₂) (o := .inr o)
          io.q io.raw io.dec (io.post.inrOps (O₁ := O₁))).isSome = true),
      exprNodes (((opt.map fun io =>
        Computational.Proofs.ReductionDsl.OpQuery.OpQ.mk (O := O₁.sum O₂) (o := .inr o)
          io.q io.raw io.dec (io.post.inrOps (O₁ := O₁))).get hm).post) =
        exprNodes ((opt.get h).post)
  | some _, _, _ => exprNodes_inrOps _

private theorem opQTbl_sum_post_exprNodes_local {S : Sig} {O₁ O₂ : Ops S} {ι' : Type}
    {T' : OracleSpec ι'}
    (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T')
    (h₁ : ∀ o (h : (t₁ o).isSome = true), exprNodes (((t₁ o).get h).post) ≤ 4)
    (h₂ : ∀ o (h : (t₂ o).isSome = true), exprNodes (((t₂ o).get h).post) ≤ 4) :
    ∀ (o : (Ops.sum O₁ O₂).Op)
      (h : (Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum t₁ t₂ o).isSome = true),
      exprNodes (((Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum t₁ t₂ o).get h).post) ≤ 4
  | .inl o, h => by
      have ho : (t₁ o).isSome = true := by
        simpa [Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum] using h
      exact (opQ_map_inl_nodes_local (t₁ o) ho h).le.trans (h₁ o ho)
  | .inr o, h => by
      have ho : (t₂ o).isSome = true := by
        simpa [Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum] using h
      exact (opQ_map_inr_nodes_local (t₂ o) ho h).le.trans (h₂ o ho)

private theorem sessTbl_post_exprNodes_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
      (h : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = true),
      exprNodes (((sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).get h).post) ≤ 4 :=
  opQTbl_sum_post_exprNodes_local _ _
    (opQTbl_sum_post_exprNodes_local _ _
      (opQTbl_sum_post_exprNodes_local _ _
        (opQTbl_sum_post_exprNodes_local _ _
          (fun _ h => nomatch h)
          (opQTbl_sum_post_exprNodes_local _ _
            (fun o _ => by
              cases o
              dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl, Option.get,
                exprNodes]; omega)
            (fun _ _ => by
              dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.symTbl, Option.get,
                exprNodes]; omega)))
        (fun _ _ => by
          dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.grpTbl, Option.get, exprNodes]
          omega))
      (opQTbl_sum_post_exprNodes_local _ _
        (fun o _ => by
          cases o
          dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.ptDecTbl, Option.get,
            exprNodes]; omega)
        (fun o _ => by
          cases o <;>
            (dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.curveTbl, Option.get,
              exprNodes]; omega))))
    (fun _ _ => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.spqrTbl, Option.get, exprNodes]
      omega)

private theorem sessTight_compReq_le_core {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι₀ ι' : Type} {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface (atomicSig ℓ Pt) T₀) (Emb : TEmbed T₀ T')
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    (hTbl : ∀ o (h : (tbl o).isSome = true), exprNodes (((tbl o).get h).post) ≤ 4)
    (stbl : SampQTbl (withAtomicSmp I₀) T')
    (QC : QueryCode (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (hQR : QueryR 32 QC)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I₀) Γ t)
    (hno : noSamp isSamplePt (liftC (withAtomicSmp I₀) Emb tbl stbl cm) = true) :
    let hw0 : 0 < w := by omega
    compReq (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (asmExtCodeC (preReSampAtomicSampCode rfl w hw0) QC concreteCompMapCfmCode)
      (dropSamplePtC (liftC (withAtomicSmp I₀) Emb tbl stbl cm) hno) ≤ 1024 * cm.size := by
  intro hw0
  have h1 := compReq_le_nodes
    (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
    (asmExtCodeC (preReSampAtomicSampCode rfl w hw0) QC concreteCompMapCfmCode)
    (by decide : 4 ≤ 32) (sessSpqr1600_extR32 hw64)
    (asmExtRC _ _ concreteCompMapCfmCode (by decide) (preReSampAtomicSampCode_R32' rfl w hw0) hQR (concreteCompMapCfmCode_R (by decide : 7 ≤ 32)))
    (dropSamplePtC (liftC (withAtomicSmp I₀) Emb tbl stbl cm) hno)
  rw [compNodes_dropSamplePtC_eq (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl) _ hno] at h1
  have h2 := compNodes_liftC_le (withAtomicSmp I₀) Emb tbl stbl hTbl cm
  have h3 := compNodes_le_size cm
  exact h1.trans ((Nat.mul_le_mul_left 32 h2).trans (by omega))

theorem sessBasePtPrf_tight_compReq_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ t) :
    let hw0 : 0 < w := by omega
    compReq (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode)
      (dropSamplePtC
        (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
        (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) cm)) ≤ 1024 * cm.size :=
  sessTight_compReq_le_core hw64 (extractPtPrfBaseIface ℓ Pt) _ _
    (sessTbl_post_exprNodes_local _ C K Dh encPt encT decT lam) _ _
    (sessBasePtPrfQueryCodeTight_R32 ℓ Pt C K Dh encPt encT decT lam w (by omega)) cm _

theorem sessCoinBase_tight_compReq_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t) :
    let hw0 : 0 < w := by omega
    compReq (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode)
      (dropSamplePtC
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm)) ≤ 1024 * cm.size :=
  sessTight_compReq_le_core hw64 (coinOnlyIface ℓ Pt) _ _
    (sessTbl_post_exprNodes_local _ C K Dh encPt encT decT lam) _ _
    (sessCoinBaseQueryCodeTight_R32 ℓ Pt C K Dh encPt encT decT lam w (by omega)) cm _

/-- Tight runtime-bound bundle for `SessG ℓ` reductions over `extractPtPrfBaseIface ℓ Pt`
(`atomicSpqrStateSplitTbl` `(1600, 1600)` + `sessBasePtPrfQueryCodeTight`). -/
structure SessBaseTightRuntimeBounds {ℓ w : ℕ} (n q : ℕ) {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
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
    HioD (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1)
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
    ∀ v ∈ gsupp (reSampI _ f)
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      (smRBits t v.1).length ≤ spkSessRespCap ℓ
  fitsInit : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R)).init (.cons x .nil)
  fitsStep : ∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R)).handle
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
  fitsFin : ∀ x k s b, k ≤ q → Reach x k s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R)).finish (.cons s (.cons b .nil))
  reachInit : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let R_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) R)
    ∀ v ∈ gsupp (reSampI _ f)
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval R_rs.init (.cons x .nil)),
      Reach x q v.2
  reachStep : ∀ x k s, k < q → Reach x (k + 1) s →
    ∀ t, (BitCodec.encode t).length ≤ n →
      let hw0 : 0 < w := pos_of_ramWordWindow hWin
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0
      let R_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R)
      ∀ v ∈ gsupp (reSampI _ f)
          (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
          (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        Reach x k v.2

/-- Tight runtime-bound bundle for `SessG ℓ` reductions over `coinOnlyIface ℓ Pt`
(`atomicSpqrStateSplitTbl` `(1600, 1600)` + `sessCoinBaseQueryCodeTight`). -/
structure SessCoinTightRuntimeBounds {ℓ w : ℕ} (n q : ℕ) {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) where
  Reach : rIn.denote → ℕ → R.σ.denote → Prop
  hio : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    HioD (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1)
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))
      (fun t : (SessG ℓ).Domain => (BitCodec.encode t).length ≤ n)
      (Reach x) x q (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
  smR : ∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let R_rs := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    ∀ v ∈ gsupp (reSampI _ f)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      (smRBits t v.1).length ≤ spkSessRespCap ℓ
  fitsInit : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).init (.cons x .nil)
  fitsStep : ∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).handle
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
  fitsFin : ∀ x k s b, k ≤ q → Reach x k s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).finish
      (.cons s (.cons b .nil))
  reachInit : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let R_rs := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    ∀ v ∈ gsupp (reSampI _ f)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval R_rs.init (.cons x .nil)),
      Reach x q v.2
  reachStep : ∀ x k s, k < q → Reach x (k + 1) s →
    ∀ t, (BitCodec.encode t).length ≤ n →
      let hw0 : 0 < w := pos_of_ramWordWindow hWin
      let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
      let R_rs := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
      ∀ v ∈ gsupp (reSampI _ f)
          (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
          (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        Reach x k v.2

theorem spkSess_width_fits {ℓ w n qep q : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (Hmax (spkSessHB n) (spkSessDelta ℓ q n) q + spkSessTS ℓ) := by
  have hHead := sessionRAMTimeMax_fits_headroom hW
  unfold Fits Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap
  set Q := (q + 3) ^ 2
  have hQ9 : 9 ≤ Q := by dsimp only [Q]; rw [Nat.pow_two]; nlinarith
  have hq_lin : q + 2 ≤ Q := by dsimp only [Q]; rw [Nat.pow_two]; nlinarith
  have hq_quad : (q + 2) * (q + 1) ≤ Q := by dsimp only [Q]; rw [Nat.pow_two]; nlinarith
  have h1 : (q + 2) * (1024 * n + 2 ^ 18 * ℓ + 2 ^ 41 * (q + 1)) =
      1024 * (q + 2) * n + (2 ^ 18 * ℓ) * (q + 2) + 2 ^ 41 * ((q + 2) * (q + 1)) := by ring
  have h2 : 1024 * (q + 2) * n + n ≤ 2048 * 1 * (q + 3) * (n + 1) := by nlinarith
  have h3 : 2048 * 1 * (q + 3) * (n + 1) ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
    have : 2048 * 1 ≤ 2048 * (w + 1) := Nat.mul_le_mul_left 2048 (Nat.succ_pos w)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
  have hℓ1 : 2 ^ 18 * ℓ ≤ 2 ^ 38 := by linarith
  have hA : (2 ^ 18 * ℓ) * (q + 2) ≤ 2 ^ 38 * Q := Nat.mul_le_mul hℓ1 hq_lin
  have hB : 2 ^ 41 * ((q + 2) * (q + 1)) ≤ 2 ^ 41 * Q := Nat.mul_le_mul_left _ hq_quad
  clear_value Q; linarith

/-- Shared `NatCodecHolesRB` assembly for all `SpkSessOKLib` and `SpkHop2PtEqKit` tight reductions. -/
theorem mkSpkSessNatCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q')]
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (A : AnsPred I)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I)
    (R_rs : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (ws : TransducerWireSpec (SessG ℓ) (wireSpec I) T rIn.denote Unit Bool Bool)
    (Reach : ℕ → R_rs.σ.denote → Prop) (x : rIn.denote)
    (hwsIn : ws.cIn.encode x = BitCodec.encode x) (hwsG : ws.game = gameOf (SessG ℓ))
    (hwsAIn : ∀ bs, ws.cAIn.decodeOut bs = ()) (hwsAOut : ∀ b, ws.cAOut.encode b = BitCodec.encode b)
    (hwsOut : ∀ b, ws.cOut.decodeOut (BitCodec.encode b) = b)
    (hExtOK : ExtOKOn (fun _ => False) w RAMMacros.none (aEnc ℓ Pt) 35 E)
    (hGen : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A E EC R_rs)
    (hXI : ∃ X, CompXB A E EC R_rs.init X ∧ X (.cons x .nil) ≤ spkSessXI ℓ q n)
    (hXS : ∃ X, CompXB A E EC R_rs.handle X ∧ ∀ k t snap s, k < q → (BitCodec.encode t).length ≤ n →
      InvN w (aEnc ℓ Pt) (spkSessHB n) (spkSessDelta ℓ q n) q R_rs.σ (k + 1) snap s → Reach (k + 1) s →
      X (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ spkSessXS ℓ q n)
    (hXF : ∃ X, CompXB A E EC R_rs.finish X ∧ ∀ k snap s b, k ≤ q →
      InvN w (aEnc ℓ Pt) (spkSessHB n) (spkSessDelta ℓ q n) q R_rs.σ k snap s → Reach k s →
      X (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n)
    (hReqI : compReq E EC R_rs.init ≤ 1024 * 2 ^ 25)
    (hReqS : compReq E EC R_rs.handle ≤ 1024 * 2 ^ 25)
    (hReqF : compReq E EC R_rs.finish ≤ 1024 * 2 ^ 25)
    (hcI : R_rs.init.cost ≤ 60 * (2 ^ 29 * (q + 1)))
    (hcS : R_rs.handle.cost ≤ 60 * (2 ^ 29 * (q + 1)))
    (hcF : R_rs.finish.cost ≤ 60 * (2 ^ 22 * (q + 1)))
    (hSmR : ∀ k t s, k < q → (BitCodec.encode t).length ≤ n → Reach (k + 1) s →
      ∀ v ∈ gsupp I A (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        (smRBits t v.1).length ≤ spkSessRespCap ℓ)
    (hFitsI : compFitsW w (aEnc ℓ Pt) A R_rs.init (.cons x .nil))
    (hFitsS : ∀ k t s, k < q → (BitCodec.encode t).length ≤ n → Reach (k + 1) s →
      compFitsW w (aEnc ℓ Pt) A R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))
    (hFitsF : ∀ k s b, k ≤ q → Reach k s →
      compFitsW w (aEnc ℓ Pt) A R_rs.finish (.cons s (.cons b .nil)))
    (hReachI : ∀ v ∈ gsupp I A (wireEval R_rs.init (.cons x .nil)), Reach q v.2)
    (hReachS : ∀ k s, k < q → Reach (k + 1) s → ∀ t, (BitCodec.encode t).length ≤ n →
      ∀ v ∈ gsupp I A (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))), Reach k v.2) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    NatCodecHolesRB 35 w RAMMacros.none (aEnc ℓ Pt) A (fun t : (SessG ℓ).Domain => (BitCodec.encode t).length ≤ n)
      E EC R_rs (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
      spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
      (spkSessDelta ℓ q n) ws Reach x q := by
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hWidth := spkSess_width_fits hℓ hW
  have hCapFit : Fits w (64 * ℓ + 2 ^ 26) := fits_mono (by unfold Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap; omega) hWidth
  have hFitN : Fits w n := fits_mono (by unfold Hmax spkSessHB spkSessDelta spkSessTS; omega) hWidth
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  exact
    { hw0 := hw0, extOK := hExtOK, gen := fun _ _ => hGen, xInit := hXI, xStep := hXS, xFin := hXF
      layInit := ⟨by unfold spkSessDst; decide, by unfold spkSessHB; linarith, by unfold spkSessFB spkSessDst spkSessHB; linarith⟩
      layStep := ⟨by unfold spkSessDst; decide, by unfold spkSessHB; linarith, by unfold spkSessFB spkSessDst spkSessHB; linarith⟩
      layFin := ⟨by unfold spkSessDst; decide, by unfold spkSessHB; linarith, by unfold spkSessFB spkSessDst spkSessHB; linarith⟩
      width := hWidth
      ΔInit := by dsimp only [cc, sessGameCodecCode]; unfold spkSessTD spkSessXI spkSessDelta; linarith
      ΔStep := by dsimp only [cc, sessGameCodecCode]; unfold spkSessTD spkSessXS spkSessDelta; linarith
      ΔFin := by dsimp only [cc, sessGameCodecCode]; unfold spkSessTD spkSessXF spkSessDelta; linarith
      desInit := by
        refine ⟨fun bs v => bs = BitCodec.encode x ∧ v = x, ?_, ⟨hwsIn, rfl⟩, ?_⟩
        · have hblk := blockAt_initN_des w E EC R_rs cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
          rw [hrIn.hdes_eq hw0 1] at hblk; rw [hrIn.hdesLen_eq hw0]
          exact flatPtCodecCode_desOK_of_fits hw0 hPtEq rIn hrIn.hadm hrIn.hno RAMMacros.none _ 1 (spkSessHB n) _
            (fun bs v ⟨hbs, hv⟩ => by rw [hv]; obtain ⟨he1, he2, he3⟩ := hrIn.henc x; exact ⟨hbs.trans he1, fits_mono (hbs ▸ he2.trans (by linarith : 2048 ≤ 64 * ℓ + 2 ^ 26)) hCapFit, hbs ▸ he3⟩)
            (by unfold spkSessTD; linarith) hblk
        · rw [hwsIn]; exact inOK_of_len_le (n := 2048) hw0 (hrIn.henc x).2.1 (fits_mono (by linarith : 2048 ≤ 64 * ℓ + 2 ^ 26) hCapFit) (by unfold spkSessHB; linarith)
      desStep := by
        refine ⟨fun bs vR => ∃ t : (SessG ℓ).Domain, (BitCodec.encode t).length ≤ n ∧ bs = BitCodec.encode t ∧ vR = (e2eSessionCodec ℓ Pt).qenc t,
          ?_, fun t ht => by rw [hwsG]; exact ⟨⟨t, ht, rfl, rfl⟩, inOK_of_len_le hw0 ht hFitN (by unfold spkSessHB; linarith)⟩⟩
        exact smQDesCode_desOK_sharp hw0 hPtEq RAMMacros.none _ 0 (spkSessHB n) (spkSessTD ℓ n) _
          (fun bs vR ⟨t, ht, hbs, hvR⟩ => ⟨t, hbs, hvR, fits_mono (hbs ▸ ht) hFitN, by rw [hbs]; unfold spkSessTD; linarith⟩)
          (by unfold spkSessTD; linarith)
          (blockAt_stepN_des w E EC R_rs cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n))
      desFin := by
        refine ⟨fun bs b => bs = BitCodec.encode b, ?_, fun b => by rw [hwsAOut]; exact ⟨rfl, inOK_of_len_le (n := 1) hw0 (show (BitCodec.encode b).length ≤ 1 by rw [encode_bool_length])
          (fits_mono (by linarith : 1 ≤ 64 * ℓ + 2 ^ 26) hCapFit) (by unfold spkSessHB; linarith)⟩⟩
        exact flatPtCodecCode_desOK_of_fits (tD := spkSessTD ℓ n) (tS := spkSessTS ℓ) hw0 hPtEq .bool rfl rfl RAMMacros.none _ 0 (spkSessHB n) _
          (fun bs b hbs => by
            have hl : bs.length = 1 := by rw [hbs, encode_bool_length]
            refine ⟨hbs, fits_mono (hl ▸ (by linarith : 1 ≤ 64 * ℓ + 2 ^ 26)) hCapFit, ?_⟩
            rw [hl]; dsimp only [ndesTD, layK, sLayPt, spkSessTD]; linarith)
          (by unfold spkSessTD; linarith)
          (blockAt_finN_des w E EC R_rs cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n))
      serInit := by
        obtain ⟨XI', hXI', _⟩ := hXI
        have hlI := (hGen.init hXI').1 [1] spkSessDst (1 + cc.desLen rIn + 5)
        refine ⟨fun bs u => bs = BitCodec.encode u, ?_, fun bs _ _ => hwsAIn bs⟩
        exact flatPtCodecCode_serNatOKP (tD := spkSessTD ℓ n) (tS := spkSessTS ℓ) hw0 .unit rfl RAMMacros.none _ _ (spkSessHB n)
          (Hmax (spkSessHB n) (spkSessDelta ℓ q n) q) (fun _ => True) (fun _ => True)
          (fun u _ => by
            change 2 * (5 + (48 * (BitCodec.encode u).length + flatTimeConst .unit []) + 5) ≤ spkSessTS ℓ
            rw [encode_unit_length]; have : flatTimeConst (.unit : Ty (atomicSig ℓ Pt)) [] ≤ 20 := by dsimp only [flatTimeConst]; decide
            unfold spkSessTS spkSessRespCap; linarith)
          (blockAt_initN_ser w E EC R_rs cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n) hlI)
      serStep := fun k t s hk ht hR => by
        obtain ⟨XS', hXS', _⟩ := hXS
        have hlS := (hGen.handle hXS').1 [0, 1] spkSessDst (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5)
        refine ⟨fun v => (smRBits t v).length ≤ spkSessRespCap ℓ, fun bs v => bs = smRBits t v, hSmR k t s hk ht hR, ?_, fun bs v _ hbs => by rw [hbs, hwsG]; exact smR_decR t v.1⟩
        have hsmC : smRMaxFlatConst ℓ Pt ≤ 1024 := by dsimp only [smRMaxFlatConst, flatTimeConst]; decide
        exact smRSerCode_serNatOKP hw0 spkSessFB _ (spkSessHB n) (Hmax (spkSessHB n) (spkSessDelta ℓ q n) q) (spkSessTS ℓ) (spkSessRespCap ℓ)
          (by unfold spkSessFB spkSessHB; linarith) t (by unfold spkSessTS spkSessRespCap; linarith)
          (blockAt_stepN_ser w E EC R_rs cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n) hlS)
      serFin := fun k s b hk hR => by
        obtain ⟨XF', hXF', _⟩ := hXF
        have hlF := (hGen.finish hXF').1 [0, 1] spkSessDst (cc.desLen .bool + 5)
        refine ⟨fun _ => True, fun bs v => bs = BitCodec.encode v, fun _ _ => trivial, ?_, fun bs v _ hbs => by rw [hbs]; exact hwsOut v⟩
        exact flatPtCodecCode_serNatOKP (tD := spkSessTD ℓ n) (tS := spkSessTS ℓ) hw0 .bool rfl RAMMacros.none _ _ (spkSessHB n)
          (Hmax (spkSessHB n) (spkSessDelta ℓ q n) q) (fun _ => True) (fun _ => True)
          (fun v _ => by
            change 2 * (5 + (48 * (BitCodec.encode v).length + flatTimeConst .bool []) + 5) ≤ spkSessTS ℓ
            rw [encode_bool_length]; have : flatTimeConst (.bool : Ty (atomicSig ℓ Pt)) [] ≤ 20 := by dsimp only [flatTimeConst]; decide
            unfold spkSessTS spkSessRespCap; linarith)
          (blockAt_finN_ser w E EC R_rs cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n) hlF)
      fitsInit := hFitsI, fitsStep := fun k t _ s hk ht _ hR => hFitsS k t s hk ht hR, fitsFin := fun k _ s b hk _ hR => hFitsF k s b hk hR
      reachInit := hReachI, reachStep := hReachS }

/-- **Unconditional tight reducer for `SessBaseAdvSimHoles`** (zero `SpqrStateSplitInline`
hypothesis; accepts `SpkFlatInputTy2048` for both static and `dynInTy` inputs). -/
theorem sessBaseAdvSimHoles_tight_of_runtime {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (dIn : rIn.denote)
    (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1))
    (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hRun : SessBaseTightRuntimeBounds n q hLaw hWin R) :
    SessBaseAdvSimHoles (extractPtPrfBaseWireBij ℓ Pt) (gameOf (SessG ℓ)) dIn
      (pos_of_ramWordWindow hWin) q ((sessionClassesAbs Pt ℓ w n q).sess)
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q R)
      R := by
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  obtain ⟨hPt512, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hCapFit : Fits w (64 * ℓ + 2 ^ 26) := fits_mono (by unfold Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap; omega) (spkSess_width_fits hℓ hW)
  let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
  let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
  let _ := BR.domCodec; let _ := BR.pairCodec
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let EC := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (preReSampAtomicSampCode rfl w hw0)
    (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode
  let A : AnsPred (reSampI J f) := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
  let R_base := liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R
  let R_rs := reSampR f R_base
  have hPostLe : PostLe (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) := fun o h => by
    have hp : (((sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) o).get h).post.cost ≤ 1 := by rw [← postC_get h]; exact postC_sessTbl_le_one ℓ Pt _ C K Dh encPt encT decT lam o
    have hc := atomicSessionOps_cost_pos (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o; omega
  have hCost : ∀ {Γ' τ'} (c : Comp _ _ Γ' τ'), (reSampC f (dropSamplePtC (liftC _ _ _ _ c) (noSamplePt_sessPt_liftC _ _ _ _ _ _ _ _ _ c))).cost ≤ 20 * c.cost := fun c => by
    rw [cost_reSampC]; exact (dropSamplePtC_cost _ _).le.trans (liftC_cost_le atomicSessionOps_cost_pos hPostLe c)
  have hReq : ∀ {Γ' τ'} (c : Comp _ _ Γ' τ'), c.size ≤ 2 ^ 25 →
      compReq E (reSampEC f EC) (reSampC f (dropSamplePtC (liftC _ _ _ _ c) (noSamplePt_sessPt_liftC _ _ _ _ _ _ _ _ _ c))) ≤ 1024 * 2 ^ 25 := fun c hsz => by
    rw [compReq_reSampC]; exact (sessBasePtPrf_tight_compReq_le hw64 c).trans (Nat.mul_le_mul_left 1024 hsz)
  have hw128 : 23 * w + 30 ≤ 128 * 35 := by linarith
  refine ⟨by dsimp only [mkSpkSessBaseParamsTight]; decide, by dsimp only [mkSpkSessBaseParamsTight]; exact hw128,
    aEnc ℓ Pt, A, (fun t => (BitCodec.encode t).length ≤ n), (fun _ _ => True), ?_, sessClass_queryBound, sessClass_allGameQueries,
    fun g' x' _ u hu => sessBasePtPrf_himpl_tight (fun p => (hPtEq p).trans_le hPt512) C K Dh encPt encT decT lam g' x' u hu⟩
  intro x
  obtain ⟨hXI, hXS, hXF⟩ := (hRun.hio x).holesX (spkSessHB n) (spkSessDelta ℓ q n)
  have hrc_eq : (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R).rc =
      nativeRC E (reSampEC f EC) R_rs (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
        spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n) :=
    (nativeRC_reSampR_eq f E EC R_base _ spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)).symm
  have hNat := mkSpkSessNatCodecHolesRB hPtFixed hWin hW hℓ hrIn A E (reSampEC f EC) R_rs
    ((advWire ℓ Pt (PtPrfG Pt) (gameOf (SessG ℓ)) dIn ()).withBridge (wireBridgeT (reSampI J f)))
    (hRun.Reach x) x rfl rfl (fun _ => rfl) (fun _ => rfl) (nativeWire_decodeOut lawfulBitCodec_bool false)
    (sessSpqrExtCode_extOKOn_false (atomicSpqrStateSplitTbl ℓ Pt w) (by decide))
    (sessBasePtPrf_tight_redGenOK1 hLaw hPtEq hw64 hw192 hCapFit R hOps) hXI hXS hXF
    (hReq R.init (by dsimp only [CostedReduction.size] at hSize; omega))
    (hReq R.handle (by dsimp only [CostedReduction.size] at hSize; omega))
    (hReq R.finish (by dsimp only [CostedReduction.size] at hSize; omega))
    ((hCost R.init).trans (by omega)) ((hCost R.handle).trans (by omega)) ((hCost R.finish).trans (by omega))
    (hRun.smR x) (hRun.fitsInit x) (hRun.fitsStep x) (hRun.fitsFin x) (hRun.reachInit x) (hRun.reachStep x)
  exact ⟨fun k snap s => InvN w (aEnc ℓ Pt) (spkSessHB n) (spkSessDelta ℓ q n) q R_rs.σ k snap s,
    hRun.Reach x, hrc_eq ▸ hNat.toRB (by decide) hw128, compQFit_true A _ _, fun _ _ _ _ _ _ => compQFit_true A _ _,
    fun _ _ _ _ _ => compQFit_true A _ _⟩

/-- **Unconditional tight reducer for `SessCoinBaseSimHoles`** (zero `SpqrStateSplitInline`
hypothesis; accepts `SpkFlatInputTy2048` for both static and `dynInTy` inputs). -/
theorem sessCoinBaseSimHoles_tight_of_runtime {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (dInOf : rIn.denote → rIn.denote)
    (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1))
    (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hRun : SessCoinTightRuntimeBounds n q hLaw hWin R) :
    SessCoinBaseSimHoles (gameOf (SessG ℓ)) dInOf (pos_of_ramWordWindow hWin) q
      ((sessionClassesAbs Pt ℓ w n q).sess)
      (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q R)
      R := by
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  obtain ⟨hPt512, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hCapFit : Fits w (64 * ℓ + 2 ^ 26) := fits_mono (by unfold Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap; omega) (spkSess_width_fits hℓ hW)
  let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
  let _ := BR.domCodec; let _ := BR.pairCodec
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let EC := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (preReSampAtomicSampCode rfl w hw0)
    (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode
  let A : AnsPred (reSampI J f) := sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam
  let R_base := liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R
  let R_rs := reSampR f R_base
  have hCost : ∀ {Γ' τ'} (c : Comp _ _ Γ' τ'), (reSampC f (dropSamplePtC (liftC _ _ _ _ c) (noSamplePt_sessCoinPt_liftC _ _ _ _ _ _ _ c))).cost ≤ 20 * c.cost := fun c => by
    rw [cost_reSampC]; exact (dropSamplePtC_cost _ _).le.trans (liftC_cost_le atomicSessionOps_cost_pos (postLe_sessTblC ℓ Pt C K Dh encPt encT decT lam) c)
  have hReq : ∀ {Γ' τ'} (c : Comp _ _ Γ' τ'), c.size ≤ 2 ^ 25 →
      compReq E (reSampEC f EC) (reSampC f (dropSamplePtC (liftC _ _ _ _ c) (noSamplePt_sessCoinPt_liftC _ _ _ _ _ _ _ c))) ≤ 1024 * 2 ^ 25 := fun c hsz => by
    rw [compReq_reSampC]; exact (sessCoinBase_tight_compReq_le hw64 c).trans (Nat.mul_le_mul_left 1024 hsz)
  have hw128 : 23 * w + 30 ≤ 128 * 35 := by linarith
  refine ⟨by dsimp only [mkSpkSessCoinParamsTight]; decide, by dsimp only [mkSpkSessCoinParamsTight]; exact hw128,
    aEnc ℓ Pt, A, (fun t => (BitCodec.encode t).length ≤ n), (fun _ _ => True), ?_, sessClass_queryBound, sessClass_allGameQueries,
    fun g' x' _ u hu => sessCoinBase_himpl_tight (fun p => (hPtEq p).trans_le hPt512) C K Dh encPt encT decT lam g' x' u hu⟩
  intro x
  obtain ⟨hXI, hXS, hXF⟩ := (hRun.hio x).holesX (spkSessHB n) (spkSessDelta ℓ q n)
  have hrc_eq : (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R).rc =
      nativeRC E (reSampEC f EC) R_rs (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
        spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n) :=
    (nativeRC_reSampR_eq f E EC R_base _ spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)).symm
  have hNat := mkSpkSessNatCodecHolesRB hPtFixed hWin hW hℓ hrIn A E (reSampEC f EC) R_rs
    ((coinWire ℓ Pt (gameOf (SessG ℓ)) (dInOf x) ()).withBridge (wireBridgeT (reSampI J f)))
    (hRun.Reach x) x rfl rfl (fun _ => rfl) (fun _ => rfl) (nativeWire_decodeOut lawfulBitCodec_bool false)
    (sessSpqrExtCode_extOKOn_false (atomicSpqrStateSplitTbl ℓ Pt w) (by decide))
    (sessCoinBase_tight_redGenOK1 hLaw hPtEq hw64 hw192 hCapFit R hOps) hXI hXS hXF
    (hReq R.init (by dsimp only [CostedReduction.size] at hSize; omega))
    (hReq R.handle (by dsimp only [CostedReduction.size] at hSize; omega))
    (hReq R.finish (by dsimp only [CostedReduction.size] at hSize; omega))
    ((hCost R.init).trans (by omega)) ((hCost R.handle).trans (by omega)) ((hCost R.finish).trans (by omega))
    (hRun.smR x) (hRun.fitsInit x) (hRun.fitsStep x) (hRun.fitsFin x) (hRun.reachInit x) (hRun.reachStep x)
  exact ⟨fun k snap s => InvN w (aEnc ℓ Pt) (spkSessHB n) (spkSessDelta ℓ q n) q R_rs.σ k snap s,
    hRun.Reach x, hrc_eq ▸ hNat.toRB (by decide) hw128, compQFit_true A _ _, fun _ _ _ _ _ _ => compQFit_true A _ _,
    fun _ _ _ _ _ => compQFit_true A _ _⟩

end TightSpqrAndCaps

/-! ## §2. `SitesOK` from Static `CompOps`, `1600`-Slope `sessGateHooks`, & `w ∈ [64, 192]` `GhostSnapWFW` -/

section GateAndGhostSnapWFW

/-- Assemble `SessBaseTightRuntimeBounds` directly from `SessOK` on `init`, `handle`, and `finish`
plus `RedOps sessOkOpB R`. -/
def sessBaseTightRuntimeBounds_of_sessOK {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hWin : RAMWordWindow w) {rIn : Ty (atomicSig ℓ Pt)}
    (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (hQFit : ∀ t : (SessG ℓ).Domain, (BitCodec.encode t).length ≤ n →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (Reach : rIn.denote → ℕ → R.σ.denote → Prop)
    (hReachFit : ∀ x k s, k ≤ q → Reach x k s → ValFitsW w (aEnc ℓ Pt) R.σ s)
    (hInit : ∀ x : rIn.denote,
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => ρ.get .zero = x)
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R)).init
        (fun _ v => Reach x q v.2)
        (spkSessXI ℓ q n))
    (hStep : ∀ x k t, k < q → (BitCodec.encode t).length ≤ n →
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => Reach x (k + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R)).handle
        (fun _ v => (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach x k v.2)
        (spkSessXS ℓ q n))
    (hFin : ∀ x k b, k ≤ q →
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => Reach x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R)).finish
        (fun _ _ => True)
        (spkSessXF ℓ q n)) :
    SessBaseTightRuntimeBounds n q hLaw hWin R := by
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0
  have hOpsRs := reSamp_liftSessBaseRedPt_redOps_spqrSplit f hOps
  have hBoolFit : ∀ b : Bool, ValFitsW w (aEnc ℓ Pt) .bool b := fun _ => trivial
  exact
    { Reach := Reach
      hio := fun x =>
        { sitesInit := sitesOK_of_compOps _ _ _ hOpsRs.1
          dynInit := (hInit x).dyn (.cons x .nil) rfl ⟨hInFit x, trivial⟩
          sitesStep := fun _ _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsRs.2.1
          dynStep := fun k t s hk ht hR =>
            (hStep x k t hk ht).dyn (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
              ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩
          sitesFin := fun _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsRs.2.2
          dynFin := fun k s b hk hR =>
            (hFin x k b hk).dyn (.cons s (.cons b .nil)) ⟨hR, rfl⟩
              ⟨hReachFit x k s hk hR, hBoolFit b, trivial⟩ }
      smR := fun x k t s hk ht hR v hv =>
        ((hStep x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
          ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩ v hv).1
      fitsInit := fun x => (hInit x).fits (.cons x .nil) rfl ⟨hInFit x, trivial⟩
      fitsStep := fun x k t s hk ht hR =>
        (hStep x k t hk ht).fits (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
          ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩
      fitsFin := fun x k s b hk hR =>
        (hFin x k b hk).fits (.cons s (.cons b .nil)) ⟨hR, rfl⟩
          ⟨hReachFit x k s hk hR, hBoolFit b, trivial⟩
      reachInit := fun x v hv => (hInit x).post (.cons x .nil) rfl ⟨hInFit x, trivial⟩ v hv
      reachStep := fun x k s hk hR t ht v hv =>
        ((hStep x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
          ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩ v hv).2 }

/-- Assemble `SessCoinTightRuntimeBounds` directly from `SessOK` on `init`, `handle`, and `finish`
plus `RedOps sessOkOpB R`. -/
def sessCoinTightRuntimeBounds_of_sessOK {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hWin : RAMWordWindow w) {rIn : Ty (atomicSig ℓ Pt)}
    (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (hQFit : ∀ t : (SessG ℓ).Domain, (BitCodec.encode t).length ≤ n →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (Reach : rIn.denote → ℕ → R.σ.denote → Prop)
    (hReachFit : ∀ x k s, k ≤ q → Reach x k s → ValFitsW w (aEnc ℓ Pt) R.σ s)
    (hInit : ∀ x : rIn.denote,
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
      let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => ρ.get .zero = x)
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).init
        (fun _ v => Reach x q v.2)
        (spkSessXI ℓ q n))
    (hStep : ∀ x k t, k < q → (BitCodec.encode t).length ≤ n →
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
      let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => Reach x (k + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).handle
        (fun _ v => (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach x k v.2)
        (spkSessXS ℓ q n))
    (hFin : ∀ x k b, k ≤ q →
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
      let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => Reach x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).finish
        (fun _ _ => True)
        (spkSessXF ℓ q n)) :
    SessCoinTightRuntimeBounds n q hLaw hWin R := by
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  have hOpsRs := reSamp_liftSessCoinBaseRed_redOps_spqrSplit f hOps
  have hBoolFit : ∀ b : Bool, ValFitsW w (aEnc ℓ Pt) .bool b := fun _ => trivial
  exact
    { Reach := Reach
      hio := fun x =>
        { sitesInit := sitesOK_of_compOps _ _ _ hOpsRs.1
          dynInit := (hInit x).dyn (.cons x .nil) rfl ⟨hInFit x, trivial⟩
          sitesStep := fun _ _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsRs.2.1
          dynStep := fun k t s hk ht hR =>
            (hStep x k t hk ht).dyn (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
              ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩
          sitesFin := fun _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsRs.2.2
          dynFin := fun k s b hk hR =>
            (hFin x k b hk).dyn (.cons s (.cons b .nil)) ⟨hR, rfl⟩
              ⟨hReachFit x k s hk hR, hBoolFit b, trivial⟩ }
      smR := fun x k t s hk ht hR v hv =>
        ((hStep x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
          ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩ v hv).1
      fitsInit := fun x => (hInit x).fits (.cons x .nil) rfl ⟨hInFit x, trivial⟩
      fitsStep := fun x k t s hk ht hR =>
        (hStep x k t hk ht).fits (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
          ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩
      fitsFin := fun x k s b hk hR =>
        (hFin x k b hk).fits (.cons s (.cons b .nil)) ⟨hR, rfl⟩
          ⟨hReachFit x k s hk hR, hBoolFit b, trivial⟩
      reachInit := fun x v hv => (hInit x).post (.cons x .nil) rfl ⟨hInFit x, trivial⟩ v hv
      reachStep := fun x k s hk hR t ht v hv =>
        ((hStep x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
          ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩ v hv).2 }

/-- Static `(1600, 1600)` per-operator fuel charge `1600 * (cost o + opCapL o)` on
`atomicSessionOps` (covering both `compMFTbl` and `atomicSpqrStateSplitTbl`). -/
@[expose] def sessCw1600 (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K_ml : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (L G Nb K : ℕ)
    (o : (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).Op) : ℕ :=
  let O := atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam
  1600 * (O.cost o + opCapL O (sessLeafCap ℓ L G) Nb K o)

private theorem blob_le_of_exc_zero' (L n w s1 s2 : ℕ) (hw : 0 < w)
    (hb : (n + w - 1) / w ≤ s1) (he : 9 * n + 1 ≤ s2)
    (hx : min (w * s1 - L) (s2 - (9 * L + 1)) = 0) : n ≤ L := by
  have h1 : n ≤ w * ((n + w - 1) / w) := by
    have hdiv := Nat.div_add_mod (n + w - 1) w
    have hmod := Nat.mod_lt (n + w - 1) hw
    omega
  have h2 := Nat.mul_le_mul_left w hb
  rcases Nat.min_eq_zero_iff.mp hx with h | h <;> omega

/-- **`w ∈ [64, 192]`-safe `GhostState` invariant** parameterized by epoch ceiling `epMax`:
replaces `OuterDFSimHooks.GhostSnapWF`'s hardcoded `2 ^ 61` ceiling with `epMax` (instantiated at
`q + 16`, where `RAMWidthOK` gives `q + 16 < 2 ^ w` and `q + 16 < 2 ^ 144` across all
`64 ≤ w ≤ 192`). -/
@[expose] def GhostSnapWFW (epMax : ℕ) (g : GhostState Bytes) : Prop :=
  SnapWFProd g ∧
    g.epoch ≤ epMax ∧
    (∀ ep ∈ g.chainEpochs, ep ≤ epMax) ∧
    g.chainEpochs.length ≤ 5 ∧
    (BitCodec.encode g).length ≤ 2 ^ 25

/-- Concrete `ghostPartsT` shape produced by `ghostSplitEval` on any `GhostSnapWFW epMax`
snapshot. -/
@[expose] def ghostSnapPartsShpW {ℓ : ℕ} {Pt : Type} (epMax : ℕ) :
    Shp (ghostPartsT (ℓ := ℓ) (Pt := Pt)) :=
  let scShp : Shp (drSenderChainT (ℓ := ℓ) (Pt := Pt)) :=
    (((2, 256), (1, 256)), ((1, 256), (1, 32)))
  let rcShp : Shp (drRecvChainT (ℓ := ℓ) (Pt := Pt)) :=
    ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))
  ((), ((1, 32), ((2, 256), ((2, 256), ((1, 256), ((1, 32),
    ((), (epMax, ((5, epMax), (scShp, ((5, rcShp), (2 ^ 21, 2 ^ 25))))))))))))

theorem caps_ghostSnapPartsShpW {ℓ w epMax : ℕ} {Pt : Type} (hw64 : 64 ≤ w)
    (hepFit : Fits w epMax) :
    Caps w (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSnapPartsShpW epMax) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun k hk => lt_of_lt_of_le hk h2pow
  dsimp only [ghostPartsT, drSenderChainT, drRecvChainT, PK, IdKey, BV256, U32, B,
    ghostSnapPartsShpW, Caps]
  refine ⟨trivial, ⟨hf _ (by omega), ⟨hf _ (by omega), ⟨hf _ (by omega),
    ⟨hf _ (by omega), ⟨hf _ (by omega), ⟨trivial, ⟨hepFit,
      ⟨⟨hf _ (by omega), hepFit⟩,
       ⟨⟨⟨hf _ (by omega), hf _ (by omega)⟩, ⟨hf _ (by omega), hf _ (by omega)⟩⟩,
        ⟨⟨hf _ (by omega), ⟨hf _ (by omega), ⟨⟨hf _ (by omega), hf _ (by omega)⟩,
          ⟨hf _ (by omega), ⟨hf _ (by omega), hf _ (by omega)⟩⟩⟩⟩⟩,
         hf _ (by omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem ghostSnapWFW_pq_enc_len_le {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt]
    {g : GhostState Bytes} (hg : GhostSnapWFW epMax g) :
    (aEnc ℓ Pt (.bytes 32) g.session.pqRatchetState).length ≤ 2 ^ 25 ∧
      g.session.pqRatchetState.length ≤ 2 ^ 22 := by
  have heq := congrArg List.length (encode_ghostState_eq g)
  have htot := hg.2.2.2.2
  simp only [List.length_append, List.length_cons, List.length_nil] at heq
  have hpq : (BitCodec.encode g.session.pqRatchetState).length ≤ 2 ^ 25 := by omega
  have ha : aEnc ℓ Pt (.bytes 32) g.session.pqRatchetState =
      BitCodec.encode g.session.pqRatchetState := rfl
  have h9 := aEnc_bytes_length ℓ Pt 32 g.session.pqRatchetState
  rw [ha] at h9
  exact ⟨by rw [ha]; exact hpq, by omega⟩

theorem ghostSnapWFW_sat_parts {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt]
    {g : GhostState Bytes} (hg : GhostSnapWFW epMax g) :
    Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSnapPartsShpW epMax)
      (ghostSplitEval g) := by
  obtain ⟨hpqEnc, hpqBytes⟩ := ghostSnapWFW_pq_enc_len_le (ℓ := ℓ) (Pt := Pt) hg
  obtain ⟨⟨_, hrcEl⟩, hep, hcEps, hcEpsLen, _⟩ := hg
  dsimp only [ghostPartsT, drSenderChainT, drRecvChainT, Ty.opt, Ty.prod, Ty.list,
    PK, IdKey, BV256, U32, B, ghostSnapPartsShpW, ghostSplitEval, Sat, atomicSig,
    AtomicSort.blocks]
  refine ⟨trivial, ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 32; rw [encode_bv_length]⟩,
    ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_identityKey_len]⟩,
     ⟨?_, ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩,
      ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 32; rw [encode_bv_length]⟩,
       ⟨trivial, ⟨hep, ⟨⟨hcEpsLen, hcEps⟩,
        ⟨?_, ⟨⟨?_, ?_⟩,
         ⟨by show (g.session.pqRatchetState.length + 32 - 1) / 32 ≤ 2 ^ 21; omega,
          hpqEnc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · cases g.session.remoteIdentity with
    | none => exact trivial
    | some ik =>
        exact ⟨le_rfl, by change (BitCodec.encode ik).length ≤ 256; rw [encode_identityKey_len]⟩
  · cases g.session.senderChain with
    | none => exact trivial
    | some sc =>
        dsimp only [Option.map, Sat, atomicSig, AtomicSort.blocks]
        exact ⟨⟨⟨le_rfl,
            by change (BitCodec.encode sc.ratchetKey.publicKey).length ≤ 256; rw [pk_len]⟩,
          ⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩⟩,
          ⟨⟨le_rfl, by change (BitCodec.encode sc.chainKey.key).length ≤ 256; rw [encode_bv_length]⟩,
           ⟨le_rfl, by change (BitCodec.encode sc.chainKey.index).length ≤ 32; rw [encode_bv_length]⟩⟩⟩
  · rw [List.length_map]; exact List.length_take_le 5 _
  · intro rc' hmem
    rw [List.mem_map] at hmem
    obtain ⟨rc, hrcTake, rfl⟩ := hmem
    obtain ⟨hmkLen, _⟩ := hrcEl rc (List.mem_of_mem_take hrcTake)
    dsimp only [Sat, atomicSig, AtomicSort.blocks]
    refine ⟨⟨le_rfl, by change (BitCodec.encode rc.senderRatchetKey).length ≤ 256; rw [pk_len]⟩,
      ⟨?_, ⟨by rw [List.length_map]; exact hmkLen, ?_⟩⟩⟩
    · cases rc.chainKey with
      | none => exact trivial
      | some ck =>
          dsimp only [Option.map, Sat, atomicSig, AtomicSort.blocks]
          exact ⟨⟨le_rfl, by change (BitCodec.encode ck.key).length ≤ 256; rw [encode_bv_length]⟩,
            ⟨le_rfl, by change (BitCodec.encode ck.index).length ≤ 32; rw [encode_bv_length]⟩⟩
    · intro mk' hmk
      rw [List.mem_map] at hmk
      obtain ⟨_, _, rfl⟩ := hmk
      dsimp only [Sat, atomicSig, AtomicSort.blocks]
      exact ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩,
        ⟨le_rfl, by change (BitCodec.encode _).length ≤ 32; rw [encode_bv_length]⟩⟩

theorem ghostSnapWFW_valFitsW_parts {ℓ w epMax : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hepFit : Fits w epMax) {g : GhostState Bytes} (hg : GhostSnapWFW epMax g) :
    ValFitsW w (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSplitEval g) :=
  valFitsW_of_sat (enc := aEnc ℓ Pt) w _ (ghostSnapPartsShpW epMax) _
    (caps_ghostSnapPartsShpW hw64 hepFit) (ghostSnapWFW_sat_parts hg)

private theorem sum_map_le_mul_local {α : Type} (c : ℕ) (f : α → ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ c) → (xs.map f).sum ≤ c * xs.length
  | [], _ => by simp
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := sum_map_le_mul_local c f l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

private theorem length_flatMap_le_mul_local {α β : Type} (c : ℕ) (f : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).length ≤ c) → (xs.flatMap f).length ≤ c * xs.length
  | [], _ => by simp
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := length_flatMap_le_mul_local c f l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

private theorem opt_io_le_local {S : Sig} {t : Ty S} {c : ℕ} (o : Option t.denote)
    (h : ∀ a, o = some a → t.io a ≤ c) : (Ty.opt t).io o ≤ 1 + c := by
  cases o with
  | none => exact Nat.le_add_right 1 c
  | some a => exact Nat.add_le_add_left (h a rfl) 1

private theorem prod_io_le_local {S : Sig} {a b : Ty S} {x : (a.prod b).denote} {ca cb : ℕ}
    (ha : a.io x.1 ≤ ca) (hb : b.io x.2 ≤ cb) : (a.prod b).io x ≤ 1 + ca + cb :=
  Nat.add_le_add (Nat.add_le_add_left ha 1) hb

private theorem list_io_le_local {S : Sig} {a : Ty S} (c m : ℕ) (xs : List a.denote)
    (hm : xs.length ≤ m) (h : ∀ x ∈ xs, a.io x ≤ c) : a.list.io xs ≤ 1 + c * m :=
  Nat.add_le_add_left ((sum_map_le_mul_local c a.io xs h).trans (Nat.mul_le_mul_left c hm)) 1

theorem ghostSnapWFW_ioW_split {ℓ w epMax : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hep144 : epMax ≤ 2 ^ 144)
    {g : GhostState Bytes} (hg : GhostSnapWFW epMax g) :
    (atomicPureOps ℓ Pt).ioW .ghostStateSplit g ≤ 2 ^ 22 ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .ghostStateSplit g + 1)) := by
  obtain ⟨_, hpqBytes⟩ := ghostSnapWFW_pq_enc_len_le (ℓ := ℓ) (Pt := Pt) hg
  obtain ⟨⟨hrcLen, hrcEl⟩, hep, hcEps, hcEpsLen, _⟩ := hg
  have hbits144 : bits (2 ^ 144) ≤ 146 := by decide
  have hepIo : bits g.epoch / 256 + 1 ≤ 2 := by
    have := bits_mono (hep.trans hep144); omega
  have hcEpsSum : ((g.chainEpochs : List ℕ).map fun e => bits e / 256 + 1).sum ≤
      2 * g.chainEpochs.length :=
    sum_map_le_mul_local 2 (fun e => bits e / 256 + 1) g.chainEpochs
      (fun e he => by have := bits_mono ((hcEps e he).trans hep144); omega)
  have hrcSum : (g.session.receiverChains.map fun rc =>
      8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum ≤
      5 * (8 + 2000 * 3) := by
    have hm := sum_map_le_mul_local 6008
      (fun rc : CryptoGames.LibsignalSession.ReceiverChain =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum)
      g.session.receiverChains (fun rc hrc => by
        obtain ⟨hmkL, hmkS⟩ := hrcEl rc hrc
        have hmkSum := sum_map_le_mul_local 3
          (fun mk : CryptoGames.LibsignalSession.MessageKeyGenerator =>
            (mk.seed.length + 31) / 32 + 2)
          rc.messageKeys (fun mk hmk => by rw [hmkS mk hmk])
        omega)
    omega
  have hgio : ghostStIo g ≤ 2 ^ 18 := by unfold ghostStIo; omega
  have hpio : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io (ghostSplitEval g) ≤ 2 ^ 18 := by
    have hrem := opt_io_le_local (t := IdKey (ℓ := ℓ) (Pt := Pt)) (c := 2) g.session.remoteIdentity
      fun _ _ => le_rfl
    have hsc := opt_io_le_local (t := drSenderChainT (ℓ := ℓ) (Pt := Pt)) (c := 8)
      (Option.map
        (fun sc : CryptoGames.LibsignalSession.SenderChain =>
          ((sc.ratchetKey.publicKey,
            CryptoGames.HKDF.bytesToKey32 sc.ratchetKey.privateKey.bytes.toList),
           (sc.chainKey.key, sc.chainKey.index)))
        g.session.senderChain) fun _ _ => le_rfl
    have hcEpsIo : ((Ty.nat (S := atomicSig ℓ Pt)).list).io g.chainEpochs ≤ 1 + 2 * 5 :=
      list_io_le_local (a := Ty.nat (S := atomicSig ℓ Pt)) 2 5 g.chainEpochs hcEpsLen fun e he => by
        show bits e / 256 + 1 ≤ 2; have := bits_mono ((hcEps e he).trans hep144); omega
    have hrcs : ((drRecvChainT (ℓ := ℓ) (Pt := Pt)).list).io
        ((g.session.receiverChains.take 5).map fun rc =>
          (rc.senderRatchetKey,
           (rc.chainKey.map (fun ck => (ck.key, ck.index)),
            rc.messageKeys.map (fun mk => (CryptoGames.HKDF.bytesToKey32 mk.seed, mk.counter))))) ≤
        1 + 6010 * 5 :=
      list_io_le_local 6010 5 _ (by rw [List.length_map]; exact List.length_take_le 5 _) fun x hx => by
        rw [List.mem_map] at hx
        obtain ⟨rc, hrc, rfl⟩ := hx
        have hmkL := (hrcEl rc (List.mem_of_mem_take hrc)).1
        exact (prod_io_le_local (ca := 2) le_rfl
          (prod_io_le_local (opt_io_le_local (c := 3) _ fun _ _ => le_rfl)
            (list_io_le_local 3 2000 _ (by rw [List.length_map]; exact hmkL)
              fun _ _ => le_rfl))).trans (by decide)
    have hpqIo : (B (ℓ := ℓ) (Pt := Pt) 32).io g.session.pqRatchetState ≤ 2 ^ 17 + 1 := by
      show (g.session.pqRatchetState.length + 31) / 32 + 1 ≤ 2 ^ 17 + 1; omega
    exact (prod_io_le_local (ca := 1) le_rfl (prod_io_le_local (ca := 1) le_rfl
      (prod_io_le_local (ca := 2) le_rfl (prod_io_le_local hrem
        (prod_io_le_local (ca := 1) le_rfl (prod_io_le_local (ca := 1) le_rfl
          (prod_io_le_local (ca := 1) le_rfl (prod_io_le_local hepIo (prod_io_le_local hcEpsIo
            (prod_io_le_local hsc (prod_io_le_local hrcs hpqIo))))))))))).trans (by decide)
  have hioW : (atomicPureOps ℓ Pt).ioW .ghostStateSplit g ≤ 2 ^ 22 := by
    change ghostStIo g + (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io (ghostSplitEval g) ≤ 2 ^ 22; omega
  refine ⟨hioW, ?_⟩
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hlt64 : opFitsK * w * ((atomicPureOps ℓ Pt).ioW .ghostStateSplit g + 1) < 2 ^ 64 := by
    dsimp only [opFitsK]
    have hm2 : (atomicPureOps ℓ Pt).ioW .ghostStateSplit g + 1 ≤ 2 ^ 22 + 1 := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) hm2
    omega
  exact lt_of_lt_of_le hlt64 h2pow

/-- Shape of `ghostPartsT` fed into `.ghostStateJoin` (`pqRatchetState` up to `352,000` bytes or
`2 ^ 17` bits from `.spqrV1InitOp`). -/
@[expose] def ghostJoinPartsShpW {ℓ : ℕ} {Pt : Type} (epMax : ℕ) :
    Shp (ghostPartsT (ℓ := ℓ) (Pt := Pt)) :=
  let scShp : Shp (drSenderChainT (ℓ := ℓ) (Pt := Pt)) :=
    (((2, 256), (1, 256)), ((1, 256), (1, 32)))
  let rcShp : Shp (drRecvChainT (ℓ := ℓ) (Pt := Pt)) :=
    ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))
  ((), ((1, 32), ((2, 256), ((2, 256), ((1, 256), ((1, 32),
    ((), (epMax, ((5, epMax), (scShp, ((5, rcShp), (11000, 9 * 352000 + 1))))))))))))

theorem ghostJoinEval_wfW_and_fits {ℓ w epMax : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hep144 : epMax ≤ 2 ^ 144)
    {p : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote}
    (hp : Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostJoinPartsShpW epMax) p) :
    GhostSnapWFW epMax (ghostJoinEval p) ∧
      ValFitsW w (aEnc ℓ Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)) (ghostJoinEval p) ∧
      (atomicPureOps ℓ Pt).ioW .ghostStateJoin p ≤ 2 ^ 20 ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .ghostStateJoin p + 1)) := by
  rcases p with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  dsimp only [ghostPartsT, drSenderChainT, drRecvChainT, PK, IdKey, BV256, U32, B,
    ghostJoinPartsShpW, Sat, atomicSig] at hp
  obtain ⟨-, -, -, -, -, -, -, hep, ⟨hcEpsLen, hcEps⟩, -, ⟨hrcsLen, hrcsEl⟩, _, hpqEnc⟩ := hp
  have hSnap : SnapWFProd (ghostJoinEval
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))) := by
    refine ⟨by dsimp only [ghostJoinEval]; rw [List.length_map]; exact List.length_take_le 5 rcs, ?_⟩
    intro rc hrc
    dsimp only [ghostJoinEval] at hrc
    rw [List.mem_map] at hrc
    obtain ⟨⟨srk, ck?, mks⟩, htake, rfl⟩ := hrc
    have hmem : (srk, (ck?, mks)) ∈ rcs := List.mem_of_mem_take htake
    have hmkLen := (hrcsEl _ hmem).2.2.1
    refine ⟨by rw [List.length_map]; exact hmkLen, ?_⟩
    intro mk hmk
    rw [List.mem_map] at hmk
    obtain ⟨⟨sd, ctr⟩, _, rfl⟩ := hmk
    simp [CryptoGames.HMAC.keyToBytes32]
  set g := ghostJoinEval (ℓ := ℓ) (Pt := Pt)
    (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))
  have hbits144 : bits (2 ^ 144) ≤ 146 := by decide
  have hencLen : (BitCodec.encode g).length ≤ 2 ^ 25 := by
    have heq := congrArg List.length (encode_ghostState_eq g)
    have hver : (BitCodec.encode g.session.sessionVersion).length = 32 := encode_bv_length _
    have hloc : (BitCodec.encode g.session.localIdentity).length = 256 := encode_identityKey_len _
    have hrem : (BitCodec.encode g.session.remoteIdentity).length ≤ 257 := by
      cases g.session.remoteIdentity with
      | none => decide
      | some ik => change (true :: BitCodec.encode ik).length ≤ 257; simp [encode_identityKey_len]
    have hrk : (BitCodec.encode g.session.rootKey).length = 256 := encode_bv_length _
    have hpc : (BitCodec.encode g.session.previousCounter).length = 32 := encode_bv_length _
    have hsc : (BitCodec.encode g.session.senderChain).length ≤ 801 := by
      cases g.session.senderChain with
      | none => decide
      | some sc =>
          rcases sc with ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
          change (true :: ((BitCodec.encode pub ++ BitCodec.encode priv) ++
            (BitCodec.encode ck ++ BitCodec.encode idx))).length ≤ 801
          have hpriv : (BitCodec.encode priv).length = 256 := by
            rw [← encode_privateKey_eq_bytesToKey32, encode_bv_length]
          simp only [List.length_cons, List.length_append, pk_len, hpriv, encode_bv_length]
          omega
    have hdrop : ((g.session.receiverChains.drop 5).flatMap fun rc =>
        true :: BitCodec.encode rc).length = 0 := by
      have h5 : g.session.receiverChains.length ≤ 5 := hSnap.1
      rw [List.drop_eq_nil_of_le h5]; rfl
    have hrcsFlat : (((g.session.receiverChains.take 5).flatMap fun rc =>
        true :: BitCodec.encode rc)).length ≤ 5 * (1 + 256 + 290 + (2000 * 322 + 1)) := by
      have ht5 : (g.session.receiverChains.take 5).length ≤ 5 := List.length_take_le 5 _
      have hfl := length_flatMap_le_mul_local 644548 (fun rc => true :: BitCodec.encode rc)
        (g.session.receiverChains.take 5) (fun rc hrc => by
          obtain ⟨hmkL, hmkS⟩ := hSnap.2 rc (List.mem_of_mem_take hrc)
          rcases rc with ⟨srk, ck?, mks⟩
          dsimp only at hmkL hmkS
          have hck : (BitCodec.encode ck?).length ≤ 290 := by
            cases ck? with
            | none => decide
            | some ck =>
                rcases ck with ⟨k, i⟩
                change (true :: (BitCodec.encode k ++ BitCodec.encode i)).length ≤ 290
                simp only [List.length_cons, List.length_append, encode_bv_length]; omega
          have hmks : (BitCodec.encode mks).length ≤ 2000 * 322 + 1 := by
            rw [encodeList_eq_flatMap]
            simp only [List.length_append, List.length_singleton]
            have hfl2 := length_flatMap_le_mul_local 322 (fun mk => true :: BitCodec.encode mk) mks
              (fun mk hmk => by
                have hs := hmkS mk hmk
                rcases mk with ⟨sd, ctr⟩
                dsimp only at hs
                change (true :: (BitCodec.encode sd ++ BitCodec.encode ctr)).length ≤ 322
                have hsd : (BitCodec.encode sd).length = 9 * sd.length + 1 :=
                  aEnc_bytes_length ℓ Pt 32 sd
                simp only [List.length_cons, List.length_append, hsd, hs, encode_bv_length]; omega)
            omega
          change (true :: (BitCodec.encode srk ++ (BitCodec.encode ck? ++ BitCodec.encode mks))).length ≤ 644548
          simp only [List.length_cons, List.length_append, pk_len]; omega)
      omega
    have hpqB : (BitCodec.encode g.session.pqRatchetState).length ≤ 9 * 352000 + 1 := hpqEnc
    have hepB : (BitCodec.encode g.epoch).length ≤ 2 * 146 + 2 := by
      have hgep : g.epoch = ep := rfl
      rw [hgep]
      have h1 := encode_nat_length_le ep
      have h2 := bits_mono (hep.trans hep144)
      omega
    have hcEpsB : ((g.chainEpochs.flatMap fun e => true :: BitCodec.encode e)).length ≤
        5 * 295 := by
      have hfl := length_flatMap_le_mul_local 295 (fun e : ℕ => true :: BitCodec.encode e)
        g.chainEpochs (fun e he => by
          have h1 := encode_nat_length_le e
          have h2 := bits_mono ((hcEps e he).trans hep144)
          simp only [List.length_cons]; omega)
      have hceL : g.chainEpochs.length = cEps.length := rfl
      omega
    simp only [List.length_append, List.length_cons, List.length_nil] at heq
    omega
  have hgWF : GhostSnapWFW epMax g := ⟨hSnap, hep, hcEps, hcEpsLen, hencLen⟩
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hvFit : ValFitsW w (aEnc ℓ Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)) g := by
    change Fits w (BitCodec.encode g).length
    exact lt_of_le_of_lt hencLen (lt_of_lt_of_le (by decide : 2 ^ 25 < 2 ^ 64) h2pow)
  have hpqLen : pqSt.length ≤ 352000 := by
    have h9 := aEnc_bytes_length ℓ Pt 32 pqSt; omega
  have hepIo : bits ep / 256 + 1 ≤ 2 := by have := bits_mono (hep.trans hep144); omega
  have hcEpsSum : ((cEps : List ℕ).map fun e => bits e / 256 + 1).sum ≤ 10 := by
    have hm := sum_map_le_mul_local 2 (fun e : ℕ => bits e / 256 + 1) cEps
      (fun e he => by have := bits_mono ((hcEps e he).trans hep144); omega)
    have hceL : (cEps : List ℕ).length ≤ 5 := hcEpsLen
    omega
  have hgio : ghostStIo g ≤ 2 ^ 18 := by
    have hrcSum : (g.session.receiverChains.map fun rc =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum ≤ 30040 := by
      obtain ⟨hrcLen, hrcEl⟩ := hSnap
      have hm := sum_map_le_mul_local 6008
        (fun rc : CryptoGames.LibsignalSession.ReceiverChain =>
          8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum)
        g.session.receiverChains (fun rc hrc => by
          obtain ⟨hmkL, hmkS⟩ := hrcEl rc hrc
          have hmkSum := sum_map_le_mul_local 3
            (fun mk : CryptoGames.LibsignalSession.MessageKeyGenerator =>
              (mk.seed.length + 31) / 32 + 2)
            rc.messageKeys (fun mk hmk => by rw [hmkS mk hmk])
          omega)
      omega
    change 16 + ((pqSt.length + 31) / 32 + 1) +
      (g.session.receiverChains.map fun rc =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum +
      ((cEps : List ℕ).map fun e => bits e / 256 + 1).sum + (bits ep / 256 + 1) ≤ 2 ^ 18
    omega
  have hpio : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) ≤
      2 ^ 18 := by
    have hrem := opt_io_le_local (t := IdKey (ℓ := ℓ) (Pt := Pt)) (c := 2) remId? fun _ _ => le_rfl
    have hsc := opt_io_le_local (t := drSenderChainT (ℓ := ℓ) (Pt := Pt)) (c := 8) sc? fun _ _ => le_rfl
    have hcEpsIo : ((Ty.nat (S := atomicSig ℓ Pt)).list).io cEps ≤ 1 + 2 * 5 :=
      list_io_le_local 2 5 cEps hcEpsLen fun e he => by
        show bits e / 256 + 1 ≤ 2; have := bits_mono ((hcEps e he).trans hep144); omega
    have hrcsIo : ((drRecvChainT (ℓ := ℓ) (Pt := Pt)).list).io rcs ≤ 1 + 6010 * 5 :=
      list_io_le_local 6010 5 rcs hrcsLen fun x hx =>
        (prod_io_le_local (ca := 2) le_rfl
          (prod_io_le_local (opt_io_le_local (c := 3) x.2.1 fun _ _ => le_rfl)
            (list_io_le_local 3 2000 x.2.2 (hrcsEl x hx).2.2.1 fun _ _ => le_rfl))).trans
          (by decide)
    have hpqIo : (B (ℓ := ℓ) (Pt := Pt) 32).io pqSt ≤ 11001 := by
      show (pqSt.length + 31) / 32 + 1 ≤ 11001; omega
    exact (prod_io_le_local (ca := 1) le_rfl (prod_io_le_local (ca := 1) le_rfl
      (prod_io_le_local (ca := 2) le_rfl (prod_io_le_local hrem
        (prod_io_le_local (ca := 1) le_rfl (prod_io_le_local (ca := 1) le_rfl
          (prod_io_le_local (ca := 1) le_rfl (prod_io_le_local hepIo (prod_io_le_local hcEpsIo
            (prod_io_le_local hsc (prod_io_le_local hrcsIo hpqIo))))))))))).trans (by decide)
  have hioW : (atomicPureOps ℓ Pt).ioW .ghostStateJoin
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) ≤
      2 ^ 20 := by
    change (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io _ + ghostStIo g ≤ 2 ^ 20; omega
  have hlt64 : opFitsK * w * ((atomicPureOps ℓ Pt).ioW .ghostStateJoin
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) +
      1) < 2 ^ 64 := by
    dsimp only [opFitsK]
    have hm2 : (atomicPureOps ℓ Pt).ioW .ghostStateJoin
        (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) +
        1 ≤ 2 ^ 20 + 1 := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) hm2
    omega
  exact ⟨hgWF, hvFit, hioW, lt_of_lt_of_le hlt64 h2pow⟩

end GateAndGhostSnapWFW

/-! ## §3. Generic `elimDynInitOnlyRed` Runtime-Bounds Transfer (`C9` Alignment) -/

section ElimDynTransfer

private theorem qFree_elimDynExpr_eq_instDynExpr {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι' : Type} {T' : OracleSpec ι'}
    (L : PureOpLift ℓ Pt O) (tbl : OpQTbl O T')
    (hPure : ∀ p : AtomicPureOp, qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      noLIdsE e = true →
      qFree tbl (elimDynExpr L e) = qFree tbl (instDynExpr L idA idB e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _
  | _, _, .nil, _ => rfl
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h =>
      qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [elimDynExpr, instDynExpr, qFree,
        qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB a h.1,
        qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB b h.2]
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [elimDynExpr, instDynExpr, qFree,
        qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB a h.1.1,
        qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB b h.1.2,
        qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB c h.2]
  | _, _, .op (Sum.inl o) a, h => by
      simp only [elimDynExpr, instDynExpr, qFree,
        qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB a h]
  | _, _, .op (Sum.inr (.idKey isB)) a, h => by
      have ih := qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB a h
      dsimp only [elimDynExpr, instDynExpr]
      rw [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure, ← ih]
      cases isB <;> simp [qFree]
  | _, _, .op (Sum.inr (.lIds66 _)) _, h => nomatch h

private theorem exprFitsW_elimDynExpr_of_inst {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) :
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t)
      (ρ : Env Γ),
      noLIdsE e = true →
      exprFitsW w (aEnc ℓ Pt) (instDynExpr L idA idB e) ρ →
      exprFitsW w (aEnc ℓ Pt) (elimDynExpr L e) (appendEnv ρ (.cons (idA, idB) .nil)) := by
  intro L
  have hev : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t) (ρ : Env Γ),
      (elimDynExpr L e).eval (appendEnv ρ (.cons (idA, idB) .nil)) = (instDynExpr L idA idB e).eval ρ :=
    fun e ρ => elimDynExpr_eval L idA idB e ρ
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | none | nil => intros; trivial
  | nat _ => intro _ _ hf; exact hf
  | mulK _ a ih => intro ρ h hf; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢; exact ⟨hf.1, ih ρ h hf.2.1, by rw [hev]; exact hf.2.2⟩
  | divK _ a ih | modK _ a ih => intro ρ h hf; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢; exact ⟨hf.1, ih ρ h hf.2⟩
  | not a ih | fst a ih | snd a ih | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      intro ρ h hf; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢; exact ih ρ h hf
  | add a b iha ihb =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      exact ⟨iha ρ h.1 hf.1, ihb ρ h.2 hf.2.1, by rw [hev, hev]; exact hf.2.2⟩
  | cons a b iha ihb =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      exact ⟨iha ρ h.1 hf.1, ihb ρ h.2 hf.2.1, by rw [hev]; exact hf.2.2⟩
  | appendL _ a b iha ihb =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      exact ⟨hf.1, iha ρ h.1 hf.2.1, ihb ρ h.2 hf.2.2⟩
  | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb | pair a b iha ihb | take a b iha ihb | tget a b iha ihb =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      exact ⟨iha ρ h.1 hf.1, ihb ρ h.2 hf.2⟩
  | letE a b iha ihb =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      exact ⟨iha ρ h.1 hf.1, by rw [hev]; exact ihb (.cons ((instDynExpr L idA idB a).eval ρ) ρ) h.2 hf.2⟩
  | ite c a b ihc iha ihb =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      refine ⟨ihc ρ h.1.1 hf.1, ?_⟩; rw [hev c ρ]; cases hc : (instDynExpr L idA idB c).eval ρ <;> rw [hc] at hf
      · exact ihb ρ h.2 hf.2
      · exact iha ρ h.1.2 hf.2
  | tset c a b ihc iha ihb =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      exact ⟨ihc ρ h.1.1 hf.1, iha ρ h.1.2 hf.2.1, ihb ρ h.2 hf.2.2⟩
  | caseOpt e n s ihe ihn ihs =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      refine ⟨ihe ρ h.1.1 hf.1, ?_⟩; rw [hev e ρ]; rcases he : (instDynExpr L idA idB e).eval ρ with _ | x <;> rw [he] at hf
      · exact ihn ρ h.1.2 hf.2
      · exact ihs (.cons x ρ) h.2 hf.2
  | caseSum e l r ihe ihl ihr =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      refine ⟨ihe ρ h.1.1 hf.1, ?_⟩; rw [hev e ρ]; rcases he : (instDynExpr L idA idB e).eval ρ with x | y <;> rw [he] at hf
      · exact ihl (.cons x ρ) h.1.2 hf.2
      · exact ihr (.cons y ρ) h.2 hf.2
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      exact ⟨hf.1, ihl ρ h.1 hf.2.1, fun x hx => by rw [hev] at hx; exact ihp (.cons x ρ) h.2 (hf.2.2 x hx)⟩
  | foldrB K l z fn ihl ihz ihf =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      have hfev : (fun y acc => (elimDynExpr L fn).eval (.cons y (.cons acc (appendEnv ρ (.cons (idA, idB) .nil))))) =
          (fun y acc => (instDynExpr L idA idB fn).eval (.cons y (.cons acc ρ))) :=
        funext fun y => funext fun acc => hev fn (.cons y (.cons acc ρ))
      refine ⟨hf.1, ihl ρ h.1.1 hf.2.1, ihz ρ h.1.2 hf.2.2.1, fun j x hget => ?_⟩
      rw [hev l ρ] at hget; rw [hev l ρ, hev z ρ, hfev]; exact ihf (.cons x (.cons _ ρ)) h.2 (hf.2.2.2 j x hget)
  | op o a iha =>
      rcases o with o | (isB | odd)
      · intro ρ h hf; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢; exact ⟨iha ρ h hf.1, by rw [hev]; exact hf.2⟩
      · intro ρ h hf
        have ha' : exprFitsW w (aEnc ℓ Pt) (instDynExpr L idA idB a) ρ := hf.1.1
        let ρIds : Env [IdsT ℓ Pt] := .cons (t := IdsT ℓ Pt) (idA, idB) .nil
        change exprFitsW w (aEnc ℓ Pt) (elimDynExpr L a) (appendEnv ρ ρIds) ∧
          exprFitsW w (aEnc ℓ Pt) (if isB then .snd (.var (.succ (botVar (u := IdsT ℓ Pt) _))) else .fst (.var (.succ (botVar (u := IdsT ℓ Pt) _))))
            (.cons ((elimDynExpr L a).eval (appendEnv ρ ρIds)) (appendEnv ρ ρIds))
        exact ⟨iha ρ h ha', by cases isB <;> trivial⟩
      · intro _ h; exact nomatch h

private theorem exprWork_elimDynExpr_le_inst {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (wf : (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) →
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).denote → ℕ)
    (idA idB : IdentityKey) :
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t) (ρ : Env Γ),
      noLIdsE e = true →
      exprWork wf (elimDynExpr L e) (appendEnv ρ (.cons (idA, idB) .nil)) ≤ exprWork wf (instDynExpr L idA idB e) ρ := by
  intro L
  have hev : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t) (ρ : Env Γ),
      (elimDynExpr L e).eval (appendEnv ρ (.cons (idA, idB) .nil)) = (instDynExpr L idA idB e).eval ρ :=
    fun e ρ => elimDynExpr_eval L idA idB e ρ
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intros; exact le_rfl
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      intro ρ h; exact ih ρ h
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb | tget a b iha ihb =>
      intro ρ h; simp only [noLIdsE, Bool.and_eq_true] at h; exact Nat.add_le_add (iha ρ h.1) (ihb ρ h.2)
  | ite c a b ihc iha ihb =>
      intro ρ h; simp only [noLIdsE, Bool.and_eq_true] at h
      exact Nat.add_le_add (ihc ρ h.1.1) (max_le ((iha ρ h.1.2).trans (le_max_left _ _)) ((ihb ρ h.2).trans (le_max_right _ _)))
  | tset c a b ihc iha ihb =>
      intro ρ h; simp only [noLIdsE, Bool.and_eq_true] at h
      exact Nat.add_le_add (Nat.add_le_add (ihc ρ h.1.1) (iha ρ h.1.2)) (ihb ρ h.2)
  | letE a b iha ihb =>
      intro ρ h; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprWork]; rw [hev]
      exact Nat.add_le_add (iha ρ h.1) (ihb (.cons ((instDynExpr L idA idB a).eval ρ) ρ) h.2)
  | caseOpt e n s ihe ihn ihs =>
      intro ρ h; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprWork]; rw [hev]
      refine Nat.add_le_add (ihe ρ h.1.1) ?_; cases (instDynExpr L idA idB e).eval ρ with | none => exact ihn ρ h.1.2 | some x => exact ihs (.cons x ρ) h.2
  | caseSum e l r ihe ihl ihr =>
      intro ρ h; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprWork]; rw [hev]
      refine Nat.add_le_add (ihe ρ h.1.1) ?_; cases (instDynExpr L idA idB e).eval ρ with | inl x => exact ihl (.cons x ρ) h.1.2 | inr y => exact ihr (.cons y ρ) h.2
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      intro ρ h; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprWork]; rw [hev]
      refine Nat.add_le_add (ihl ρ h.1) ?_; unfold Computational.Proofs.ReductionDsl.CostAlg.Work.loopX
      have hsum : ∀ (ys : List _), (ys.map fun x => exprWork wf (elimDynExpr L p) (.cons x (appendEnv ρ (.cons (idA, idB) .nil)))).sum ≤
          (ys.map fun x => exprWork wf (instDynExpr L idA idB p) (.cons x ρ)).sum := by
        intro ys; induction ys with | nil => exact le_rfl | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (ihp (.cons y ρ) h.2) ihy
      exact hsum _
  | foldrB K l z fn ihl ihz ihf =>
      intro ρ h; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprWork]; rw [hev l ρ, hev z ρ]
      have hfev : (fun y acc => (elimDynExpr L fn).eval (.cons y (.cons acc (appendEnv ρ (.cons (idA, idB) .nil))))) =
          (fun y acc => (instDynExpr L idA idB fn).eval (.cons y (.cons acc ρ))) :=
        funext fun y => funext fun acc => hev fn (.cons y (.cons acc ρ))
      rw [hfev]; refine Nat.add_le_add (Nat.add_le_add (ihl ρ h.1.1) (ihz ρ h.1.2)) ?_
      have hfl : ∀ (ys : List _) z0, Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX
          (fun y acc => (instDynExpr L idA idB fn).eval (.cons y (.cons acc ρ)))
          (fun y acc => exprWork wf (elimDynExpr L fn) (.cons y (.cons acc (appendEnv ρ (.cons (idA, idB) .nil))))) ys z0 ≤
          Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX
          (fun y acc => (instDynExpr L idA idB fn).eval (.cons y (.cons acc ρ)))
          (fun y acc => exprWork wf (instDynExpr L idA idB fn) (.cons y (.cons acc ρ))) ys z0 := by
        intro ys z0; induction ys with
        | nil => exact le_rfl
        | cons y ys ihy =>
            unfold Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX
            exact Nat.add_le_add (ihf (.cons y (.cons (ys.foldr (fun y acc => (instDynExpr L idA idB fn).eval (.cons y (.cons acc ρ))) z0) ρ)) h.2) ihy
      exact hfl _ _
  | op o a iha =>
      rcases o with o | (isB | odd)
      · intro ρ h; dsimp only [elimDynExpr, instDynExpr, exprWork]; rw [hev]; exact Nat.add_le_add (iha ρ h) le_rfl
      · intro ρ h
        let ρIds : Env [IdsT ℓ Pt] := .cons (t := IdsT ℓ Pt) (idA, idB) .nil
        have hbody : exprWork wf (if isB then Expr.snd (.var (.succ (botVar (u := IdsT ℓ Pt) _))) else Expr.fst (.var (.succ (botVar (u := IdsT ℓ Pt) _))))
            (.cons ((elimDynExpr L a).eval (appendEnv ρ ρIds)) (appendEnv ρ ρIds)) = 0 := by cases isB <;> rfl
        change exprWork wf (elimDynExpr L a) (appendEnv ρ ρIds) + _ ≤ (exprWork wf (instDynExpr L idA idB a) ρ + _) + _
        rw [hbody, Nat.add_zero]; exact (iha ρ h).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      · intro _ h; exact nomatch h

theorem liftRen_comp {S : Sig} {Γ Δ Θ : List (Ty S)} {a : Ty S}
    {ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Θ u}
    {ξ₃ : ∀ ⦃u⦄, Var Γ u → Var Θ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), ξ₂ (ξ₁ v) = ξ₃ v) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), liftRen ξ₂ (liftRen ξ₁ v) = liftRen ξ₃ v
  | _, .zero => rfl
  | _, .succ v => congrArg Var.succ (h v)

theorem expr_renameM_comp {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {Δ Θ : List (Ty S)}
      {ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Θ u}
      {ξ₃ : ∀ ⦃u⦄, Var Γ u → Var Θ u},
      (∀ ⦃u⦄ (v : Var Γ u), ξ₂ (ξ₁ v) = ξ₃ v) →
      (e.renameM ξ₁).renameM ξ₂ = e.renameM ξ₃
  | _, _, .var v, _, _, _, _, _, h => congrArg Expr.var (h v)
  | _, _, .unit, _, _, _, _, _, _ | _, _, .bool _, _, _, _, _, _, _ | _, _, .nat _, _, _, _, _, _, _
  | _, _, .none, _, _, _, _, _, _ | _, _, .nil, _, _, _, _, _, _ => rfl
  | _, _, .mulK k e, _, _, _, _, _, h => congrArg (Expr.mulK k) (expr_renameM_comp e h)
  | _, _, .divK k e, _, _, _, _, _, h => congrArg (Expr.divK k) (expr_renameM_comp e h)
  | _, _, .modK k e, _, _, _, _, _, h => congrArg (Expr.modK k) (expr_renameM_comp e h)
  | _, _, .not e, _, _, _, _, _, h => congrArg Expr.not (expr_renameM_comp e h)
  | _, _, .fst e, _, _, _, _, _, h => congrArg Expr.fst (expr_renameM_comp e h)
  | _, _, .snd e, _, _, _, _, _, h => congrArg Expr.snd (expr_renameM_comp e h)
  | _, _, .inl e, _, _, _, _, _, h => congrArg Expr.inl (expr_renameM_comp e h)
  | _, _, .inr e, _, _, _, _, _, h => congrArg Expr.inr (expr_renameM_comp e h)
  | _, _, .some e, _, _, _, _, _, h => congrArg Expr.some (expr_renameM_comp e h)
  | _, _, .len e, _, _, _, _, _, h => congrArg Expr.len (expr_renameM_comp e h)
  | _, _, .tconst e, _, _, _, _, _, h => congrArg Expr.tconst (expr_renameM_comp e h)
  | _, _, .op o e, _, _, _, _, _, h => congrArg (Expr.op o) (expr_renameM_comp e h)
  | _, _, .add a b, _, _, _, _, _, h => congrArg₂ Expr.add (expr_renameM_comp a h) (expr_renameM_comp b h)
  | _, _, .sub a b, _, _, _, _, _, h => congrArg₂ Expr.sub (expr_renameM_comp a h) (expr_renameM_comp b h)
  | _, _, .lt a b, _, _, _, _, _, h => congrArg₂ Expr.lt (expr_renameM_comp a h) (expr_renameM_comp b h)
  | _, _, .eqN a b, _, _, _, _, _, h => congrArg₂ Expr.eqN (expr_renameM_comp a h) (expr_renameM_comp b h)
  | _, _, .and a b, _, _, _, _, _, h => congrArg₂ Expr.and (expr_renameM_comp a h) (expr_renameM_comp b h)
  | _, _, .pair a b, _, _, _, _, _, h => congrArg₂ Expr.pair (expr_renameM_comp a h) (expr_renameM_comp b h)
  | _, _, .cons a b, _, _, _, _, _, h => congrArg₂ Expr.cons (expr_renameM_comp a h) (expr_renameM_comp b h)
  | _, _, .take a b, _, _, _, _, _, h => congrArg₂ Expr.take (expr_renameM_comp a h) (expr_renameM_comp b h)
  | _, _, .appendL K a b, _, _, _, _, _, h => congrArg₂ (Expr.appendL K) (expr_renameM_comp a h) (expr_renameM_comp b h)
  | _, _, .tget a b, _, _, _, _, _, h => congrArg₂ Expr.tget (expr_renameM_comp a h) (expr_renameM_comp b h)
  | _, _, .letE a b, _, _, _, _, _, h => congrArg₂ Expr.letE (expr_renameM_comp a h) (expr_renameM_comp b (liftRen_comp h))
  | _, _, .findB K a b, _, _, _, _, _, h => congrArg₂ (Expr.findB K) (expr_renameM_comp a h) (expr_renameM_comp b (liftRen_comp h))
  | _, _, .anyB K a b, _, _, _, _, _, h => congrArg₂ (Expr.anyB K) (expr_renameM_comp a h) (expr_renameM_comp b (liftRen_comp h))
  | _, _, .mapB K a b, _, _, _, _, _, h => congrArg₂ (Expr.mapB K) (expr_renameM_comp a h) (expr_renameM_comp b (liftRen_comp h))
  | _, _, .ite c a b, _, _, _, _, _, h => by simp only [Expr.renameM, expr_renameM_comp c h, expr_renameM_comp a h, expr_renameM_comp b h]
  | _, _, .caseOpt a b c, _, _, _, _, _, h => by simp only [Expr.renameM, expr_renameM_comp a h, expr_renameM_comp b h, expr_renameM_comp c (liftRen_comp h)]
  | _, _, .caseSum a b c, _, _, _, _, _, h => by simp only [Expr.renameM, expr_renameM_comp a h, expr_renameM_comp b (liftRen_comp h), expr_renameM_comp c (liftRen_comp h)]
  | _, _, .foldrB K l z fn, _, _, _, _, _, h => by simp only [Expr.renameM, expr_renameM_comp l h, expr_renameM_comp z h, expr_renameM_comp fn (liftRen_comp (liftRen_comp h))]
  | _, _, .tset a b c, _, _, _, _, _, h => by simp only [Expr.renameM, expr_renameM_comp a h, expr_renameM_comp b h, expr_renameM_comp c h]

theorem comp_renameM_comp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ Θ : List (Ty S)}
      {ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Θ u}
      {ξ₃ : ∀ ⦃u⦄, Var Γ u → Var Θ u},
      (∀ ⦃u⦄ (v : Var Γ u), ξ₂ (ξ₁ v) = ξ₃ v) →
      (c.renameM ξ₁).renameM ξ₂ = c.renameM ξ₃
  | _, _, .ret e, _, _, _, _, _, h => congrArg Comp.ret (expr_renameM_comp e h)
  | _, _, .sample s e, _, _, _, _, _, h => congrArg (Comp.sample s) (expr_renameM_comp e h)
  | _, _, .query g e, _, _, _, _, _, h => congrArg (Comp.query g) (expr_renameM_comp e h)
  | _, _, .bind c k, _, _, _, _, _, h => congrArg₂ Comp.bind (comp_renameM_comp c h) (comp_renameM_comp k (liftRen_comp h))
  | _, _, .ite e c k, _, _, _, _, _, h => by simp only [Comp.renameM, expr_renameM_comp e h, comp_renameM_comp c h, comp_renameM_comp k h]
  | _, _, .caseOpt e c k, _, _, _, _, _, h => by simp only [Comp.renameM, expr_renameM_comp e h, comp_renameM_comp c h, comp_renameM_comp k (liftRen_comp h)]
  | _, _, .caseSum e c k, _, _, _, _, _, h => by simp only [Comp.renameM, expr_renameM_comp e h, comp_renameM_comp c (liftRen_comp h), comp_renameM_comp k (liftRen_comp h)]
  | _, _, .iter K e b, _, _, _, _, _, h => congrArg₂ (Comp.iter K) (expr_renameM_comp e h) (comp_renameM_comp b (liftRen_comp h))
  | _, _, .findM K e b, _, _, _, _, _, h => congrArg₂ (Comp.findM K) (expr_renameM_comp e h) (comp_renameM_comp b (liftRen_comp h))
  | _, _, .anyM K e b, _, _, _, _, _, h => congrArg₂ (Comp.anyM K) (expr_renameM_comp e h) (comp_renameM_comp b (liftRen_comp h))
  | _, _, .mapM K e b, _, _, _, _, _, h => congrArg₂ (Comp.mapM K) (expr_renameM_comp e h) (comp_renameM_comp b (liftRen_comp h))
  | _, _, .consumeFirstM K e b r, _, _, _, _, _, h => by simp only [Comp.renameM, expr_renameM_comp e h, comp_renameM_comp b (liftRen_comp h), expr_renameM_comp r (liftRen_comp h)]
  | _, _, .foldM K l z b, _, _, _, _, _, h => by simp only [Comp.renameM, expr_renameM_comp l h, expr_renameM_comp z h, comp_renameM_comp b (liftRen_comp (liftRen_comp h))]

private theorem bridge_liftRen_eq {S : Sig} {Γ Δ : List (Ty S)} {x : Ty S}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) :
    (fun ⦃u⦄ (v : Var (x :: Γ) u) =>
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen ξ v) =
    liftRen (fun ⦃_⦄ v => ξ v) := by
  funext u v; cases v <;> rfl

private theorem bridge_liftRen2_eq {S : Sig} {Γ Δ : List (Ty S)} {x y : Ty S}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) :
    (fun ⦃u⦄ (v : Var (x :: y :: Γ) u) =>
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen
        (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen ξ) v) =
    liftRen (liftRen (fun ⦃_⦄ v => ξ v)) := by
  funext u v; rcases v with _ | ⟨_ | _⟩ <;> rfl

theorem renExpr_eq_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O Γ t),
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr ξ e =
        e.renameM (fun ⦃_⦄ v => ξ v)
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ξ, .mulK k e => congrArg (Expr.mulK k) (renExpr_eq_renameM ξ e)
  | _, _, _, ξ, .divK k e => congrArg (Expr.divK k) (renExpr_eq_renameM ξ e)
  | _, _, _, ξ, .modK k e => congrArg (Expr.modK k) (renExpr_eq_renameM ξ e)
  | _, _, _, ξ, .not e => congrArg Expr.not (renExpr_eq_renameM ξ e)
  | _, _, _, ξ, .fst e => congrArg Expr.fst (renExpr_eq_renameM ξ e)
  | _, _, _, ξ, .snd e => congrArg Expr.snd (renExpr_eq_renameM ξ e)
  | _, _, _, ξ, .inl e => congrArg Expr.inl (renExpr_eq_renameM ξ e)
  | _, _, _, ξ, .inr e => congrArg Expr.inr (renExpr_eq_renameM ξ e)
  | _, _, _, ξ, .some e => congrArg Expr.some (renExpr_eq_renameM ξ e)
  | _, _, _, ξ, .len e => congrArg Expr.len (renExpr_eq_renameM ξ e)
  | _, _, _, ξ, .tconst e => congrArg Expr.tconst (renExpr_eq_renameM ξ e)
  | _, _, _, ξ, .op o e => congrArg (Expr.op o) (renExpr_eq_renameM ξ e)
  | _, _, _, ξ, .add a b => congrArg₂ Expr.add (renExpr_eq_renameM ξ a) (renExpr_eq_renameM ξ b)
  | _, _, _, ξ, .sub a b => congrArg₂ Expr.sub (renExpr_eq_renameM ξ a) (renExpr_eq_renameM ξ b)
  | _, _, _, ξ, .lt a b => congrArg₂ Expr.lt (renExpr_eq_renameM ξ a) (renExpr_eq_renameM ξ b)
  | _, _, _, ξ, .eqN a b => congrArg₂ Expr.eqN (renExpr_eq_renameM ξ a) (renExpr_eq_renameM ξ b)
  | _, _, _, ξ, .and a b => congrArg₂ Expr.and (renExpr_eq_renameM ξ a) (renExpr_eq_renameM ξ b)
  | _, _, _, ξ, .pair a b => congrArg₂ Expr.pair (renExpr_eq_renameM ξ a) (renExpr_eq_renameM ξ b)
  | _, _, _, ξ, .cons a b => congrArg₂ Expr.cons (renExpr_eq_renameM ξ a) (renExpr_eq_renameM ξ b)
  | _, _, _, ξ, .take a b => congrArg₂ Expr.take (renExpr_eq_renameM ξ a) (renExpr_eq_renameM ξ b)
  | _, _, _, ξ, .appendL K a b => congrArg₂ (Expr.appendL K) (renExpr_eq_renameM ξ a) (renExpr_eq_renameM ξ b)
  | _, _, _, ξ, .tget a b => congrArg₂ Expr.tget (renExpr_eq_renameM ξ a) (renExpr_eq_renameM ξ b)
  | _, _, _, ξ, .letE a b => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.renameM]; rw [renExpr_eq_renameM ξ a, renExpr_eq_renameM _ b, bridge_liftRen_eq]
  | _, _, _, ξ, .findB K a b => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.renameM]; rw [renExpr_eq_renameM ξ a, renExpr_eq_renameM _ b, bridge_liftRen_eq]
  | _, _, _, ξ, .anyB K a b => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.renameM]; rw [renExpr_eq_renameM ξ a, renExpr_eq_renameM _ b, bridge_liftRen_eq]
  | _, _, _, ξ, .mapB K a b => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.renameM]; rw [renExpr_eq_renameM ξ a, renExpr_eq_renameM _ b, bridge_liftRen_eq]
  | _, _, _, ξ, .ite c a b => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.renameM]; rw [renExpr_eq_renameM ξ c, renExpr_eq_renameM ξ a, renExpr_eq_renameM ξ b]
  | _, _, _, ξ, .caseOpt a b c => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.renameM]; rw [renExpr_eq_renameM ξ a, renExpr_eq_renameM ξ b, renExpr_eq_renameM _ c, bridge_liftRen_eq]
  | _, _, _, ξ, .caseSum a b c => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.renameM]; rw [renExpr_eq_renameM ξ a, renExpr_eq_renameM _ b, renExpr_eq_renameM _ c, bridge_liftRen_eq, bridge_liftRen_eq]
  | _, _, _, ξ, .foldrB K l z fn => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.renameM]; rw [renExpr_eq_renameM ξ l, renExpr_eq_renameM ξ z, renExpr_eq_renameM _ fn, bridge_liftRen2_eq]
  | _, _, _, ξ, .tset a b c => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr, Expr.renameM]; rw [renExpr_eq_renameM ξ a, renExpr_eq_renameM ξ b, renExpr_eq_renameM ξ c]

theorem renComp_eq_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp ξ c =
        c.renameM (fun ⦃_⦄ v => ξ v)
  | _, _, _, ξ, .ret e => congrArg Comp.ret (renExpr_eq_renameM ξ e)
  | _, _, _, ξ, .sample s e => congrArg (Comp.sample s) (renExpr_eq_renameM ξ e)
  | _, _, _, ξ, .query g e => congrArg (Comp.query g) (renExpr_eq_renameM ξ e)
  | _, _, _, ξ, .bind c k => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, Comp.renameM]; rw [renComp_eq_renameM ξ c, renComp_eq_renameM _ k, bridge_liftRen_eq]
  | _, _, _, ξ, .ite e c k => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, Comp.renameM]; rw [renExpr_eq_renameM ξ e, renComp_eq_renameM ξ c, renComp_eq_renameM ξ k]
  | _, _, _, ξ, .caseOpt e c k => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, Comp.renameM]; rw [renExpr_eq_renameM ξ e, renComp_eq_renameM ξ c, renComp_eq_renameM _ k, bridge_liftRen_eq]
  | _, _, _, ξ, .caseSum e c k => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, Comp.renameM]; rw [renExpr_eq_renameM ξ e, renComp_eq_renameM _ c, renComp_eq_renameM _ k, bridge_liftRen_eq, bridge_liftRen_eq]
  | _, _, _, ξ, .iter K e b => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, Comp.renameM]; rw [renExpr_eq_renameM ξ e, renComp_eq_renameM _ b, bridge_liftRen_eq]
  | _, _, _, ξ, .findM K e b => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, Comp.renameM]; rw [renExpr_eq_renameM ξ e, renComp_eq_renameM _ b, bridge_liftRen_eq]
  | _, _, _, ξ, .anyM K e b => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, Comp.renameM]; rw [renExpr_eq_renameM ξ e, renComp_eq_renameM _ b, bridge_liftRen_eq]
  | _, _, _, ξ, .mapM K e b => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, Comp.renameM]; rw [renExpr_eq_renameM ξ e, renComp_eq_renameM _ b, bridge_liftRen_eq]
  | _, _, _, ξ, .consumeFirstM K e b r => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, Comp.renameM]; rw [renExpr_eq_renameM ξ e, renComp_eq_renameM _ b, renExpr_eq_renameM _ r, bridge_liftRen_eq]
  | _, _, _, ξ, .foldM K l z b => by dsimp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp, Comp.renameM]; rw [renExpr_eq_renameM ξ l, renExpr_eq_renameM ξ z, renComp_eq_renameM _ b, bridge_liftRen2_eq]

private theorem comp_wk1_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (x : Ty S) {t : Ty S}
    (c : Comp O I Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ((c.wk1 : Comp O I (x :: Γ) t).renameM (liftRen ξ)) = (c.renameM ξ).wk1 := by
  dsimp only [Comp.wk1]
  exact (comp_renameM_comp c (ξ₁ := fun ⦃_⦄ (v : Var Γ _) => (.succ v : Var (x :: Γ) _)) (ξ₂ := liftRen ξ)
    (ξ₃ := fun ⦃_⦄ v => (.succ (ξ v) : Var (x :: Δ) _)) (fun _ _ => rfl)).trans
    (comp_renameM_comp c (ξ₁ := ξ) (ξ₂ := fun ⦃_⦄ (v : Var Δ _) => (.succ v : Var (x :: Δ) _))
      (ξ₃ := fun ⦃_⦄ v => (.succ (ξ v) : Var (x :: Δ) _)) (fun _ _ => rfl)).symm

private theorem comp_wk2_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (x y : Ty S) {t : Ty S}
    (c : Comp O I Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ((c.wk2 : Comp O I (x :: y :: Γ) t).renameM (liftRen (liftRen ξ))) = (c.renameM ξ).wk2 := by
  dsimp only [Comp.wk2]
  exact (comp_renameM_comp c (ξ₁ := fun ⦃_⦄ v => (.succ (.succ v) : Var (x :: y :: Γ) _)) (ξ₂ := liftRen (liftRen ξ)) (ξ₃ := fun ⦃_⦄ v => (.succ (.succ (ξ v)) : Var (x :: y :: Δ) _)) (fun _ _ => rfl)).trans
    (comp_renameM_comp c (ξ₁ := ξ) (ξ₂ := fun ⦃_⦄ v => (.succ (.succ v) : Var (x :: y :: Δ) _)) (ξ₃ := fun ⦃_⦄ v => (.succ (.succ (ξ v)) : Var (x :: y :: Δ) _)) (fun _ _ => rfl)).symm

private theorem comp_liftRen_succ_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {a t : Ty S} (x : Ty S)
    (c : Comp O I (a :: Γ) t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ((c.renameM (liftRen (fun ⦃_⦄ (v : Var Γ _) => (.succ v : Var (x :: Γ) _)))).renameM
      (liftRen (liftRen ξ))) =
    ((c.renameM (liftRen ξ)).renameM
      (liftRen (fun ⦃_⦄ (v : Var Δ _) => (.succ v : Var (x :: Δ) _)))) :=
  (comp_renameM_comp c (ξ₃ := fun ⦃_⦄ v => match v with | .zero => .zero | .succ w => (.succ (.succ (ξ w)) : Var (a :: x :: Δ) _))
    (fun _ v => by cases v <;> rfl)).trans
  (comp_renameM_comp c (ξ₃ := fun ⦃_⦄ v => match v with | .zero => .zero | .succ w => (.succ (.succ (ξ w)) : Var (a :: x :: Δ) _))
    (fun _ v => by cases v <;> rfl)).symm

theorem noSamp_renameM_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} (bad : J.smp.Samp → Bool) {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O J Γ t) :
    noSamp bad (c.renameM ξ) = noSamp bad c := by
  induction c generalizing Δ <;> simp only [Comp.renameM, noSamp, *]

theorem noSamp_guardQ_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {ι' : Type} {T' : OracleSpec ι'} (bad : J.smp.Samp → Bool)
    (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O J Γ t)
    (hc : noSamp bad c = true) :
    noSamp bad (guardQ tbl e c) = true := by
  unfold guardQ; split_ifs <;> simp [noSamp, hc]

theorem noSamp_liftE_local {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (bad : (withOpQ I Emb tbl stbl).smp.Samp → Bool)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    noSamp (J := withOpQ I Emb tbl stbl) bad (liftE I Emb tbl stbl e) = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
      simp only [liftE]; split_ifs
      · simp only [noSamp, ih, Bool.and_self]
      · exact noSamp_guardQ_local bad tbl _ _ (by simp only [noSamp, ih, Bool.and_self])
  | _ =>
      exact noSamp_guardQ_local bad tbl _ _ (by simp_all [noSamp, Comp.wk1, Comp.wk2, noSamp_renameM_local])

theorem noSamp_liftC_local {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (bad : (withOpQ I Emb tbl stbl).smp.Samp → Bool)
    (hbad : ∀ s : I.smp.Samp, bad s = true → (stbl s).isSome = true)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    noSamp (J := withOpQ I Emb tbl stbl) bad (liftC I Emb tbl stbl c) = true := by
  induction c with
  | ret e => exact noSamp_liftE_local I Emb tbl stbl bad e
  | sample s e =>
      dsimp only [liftC]
      by_cases hs : (stbl s).isSome = true
      · by_cases hq : qFree tbl e = true
        · simp only [hs, hq, ↓reduceDIte, ↓reduceIte, noSamp]
        · have hq' : qFree tbl e = false := Bool.eq_false_iff.mpr hq
          simp only [hs, hq', Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, noSamp, noSamp_liftE_local, Bool.and_self]
      · have hs' : (stbl s).isSome = false := Bool.eq_false_iff.mpr hs
        have hb : bad s = false := Bool.eq_false_iff.mpr fun h => hs (hbad s h)
        by_cases hq : qFree tbl e = true
        · simp only [hs', hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, noSamp, hb, Bool.not_false]
        · have hq' : qFree tbl e = false := Bool.eq_false_iff.mpr hq
          simp only [hs', hq', Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, noSamp, noSamp_liftE_local, hb, Bool.not_false, Bool.and_self]
  | _ =>
      dsimp only [liftC]; try split_ifs
      all_goals simp_all [noSamp, Comp.wk1, noSamp_renameM_local, noSamp_liftE_local]

theorem wk1Comp_eq_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {a b : Ty S} {Γ : List (Ty S)} (c : Comp O I [a] b) :
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp (Γ := Γ) c =
      c.renameM (fun ⦃_⦄ v =>
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Ren v) :=
  renComp_eq_renameM _ c

theorem qFree_renameM_eq' {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (e : Expr O Γ t) :
    qFree tbl (e.renameM ξ) = qFree tbl e := by
  induction e generalizing Δ <;> simp only [Expr.renameM, qFree, *]

private theorem ite_true_eq {α : Sort _} {b : Bool} (hb : b = true) (x y : α) :
    (if b = true then x else y) = x := by
  subst hb; rfl

private theorem ite_false_eq {α : Sort _} {b : Bool} (hb : b = false) (x y : α) :
    (if b = true then x else y) = y := by
  subst hb; rfl

private theorem substComp_var_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      AutoSessRestRouter.substComp (fun ⦃_⦄ v => .var (ξ v)) c = c.renameM ξ := by
  intro Γ Δ t ξ c
  have hl1 : ∀ {Γ' Δ' : List (Ty S)} {a : Ty S} (ξ' : ∀ ⦃u⦄, Var Γ' u → Var Δ' u),
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftEnv1 (O := O) (a := a)
        (fun ⦃_⦄ v => Expr.var (O := O) (ξ' v))) = fun ⦃_⦄ v => Expr.var (O := O) (liftRen ξ' v) := by
    intro _ _ _ _; funext _ v; cases v <;> rfl
  have hl2 : ∀ {Γ' Δ' : List (Ty S)} {a b : Ty S} (ξ' : ∀ ⦃u⦄, Var Γ' u → Var Δ' u),
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftEnv2 (O := O) (a := a) (b := b)
        (fun ⦃_⦄ v => Expr.var (O := O) (ξ' v))) = fun ⦃_⦄ v => Expr.var (O := O) (liftRen (liftRen ξ') v) := by
    intro _ _ _ _ _; funext _ v; rcases v with _ | ⟨_ | v⟩ <;> rfl
  induction c generalizing Δ <;> (
    dsimp only [AutoSessRestRouter.substComp, Comp.renameM]
    repeat rw [hl1]
    repeat rw [hl2]
    repeat rw [AutoSessRestRouter.substExpr_var_renameM]
    try simp_all only)

theorem liftE_renameM_eq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      liftE I Emb tbl stbl (e.renameM ξ) = (liftE I Emb tbl stbl e).renameM ξ
  | _, _, e, _, ξ => by
    rw [← AutoSessRestRouter.substExpr_var_renameM ξ e,
      AutoSessRestRouter.liftE_substExpr_of_wire I Emb tbl stbl (fun ⦃_⦄ v => .var (ξ v)) e (fun _ _ => rfl),
      substComp_var_renameM ξ]

theorem liftC_renameM_eq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      liftC I Emb tbl stbl (c.renameM ξ) = (liftC I Emb tbl stbl c).renameM ξ
  | _, _, c, _, ξ => by
    rw [← substComp_var_renameM ξ c,
      AutoSessRestRouter.liftC_substComp_of_wire I Emb tbl stbl (fun ⦃_⦄ v => .var (ξ v)) c (fun _ _ => rfl),
      substComp_var_renameM ξ]

theorem noSamp_renameM_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} (bad : J.smp.Samp → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O J Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      noSamp bad (c.renameM ξ) = noSamp bad c := fun c _ ξ => noSamp_renameM_local bad ξ c

theorem dropSamplePtC_renameM_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true)
      {Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ := by
  intro Γ t c; induction c with
  | ret _ | query _ _ => intros; rfl
  | sample s _ => intro h Δ ξ h'; rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion h | rfl
  | bind c k ihc ihk | ite _ c k ihc ihk | caseOpt _ c k ihc ihk | caseSum _ c k ihc ihk =>
      intro h Δ ξ h'; dsimp only [Comp.renameM, dropSamplePtC]; congr 1
      · exact ihc _ _ _
      · exact ihk _ _ _
  | iter _ _ b ih | findM _ _ b ih | anyM _ _ b ih | mapM _ _ b ih | consumeFirstM _ _ b _ ih | foldM _ _ _ b ih =>
      intro h Δ ξ h'; dsimp only [Comp.renameM, dropSamplePtC]; congr 1; exact ih _ _ _

theorem reSampC_renameM_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ | _, _, .query _ _, _, _ => rfl
  | _, _, .bind c k, _, ξ | _, _, .ite _ c k, _, ξ | _, _, .caseOpt _ c k, _, ξ | _, _, .caseSum _ c k, _, ξ => by
      dsimp only [Comp.renameM, reSampC]; rw [reSampC_renameM_eq f c, reSampC_renameM_eq f k]
  | _, _, .iter _ _ b, _, ξ | _, _, .findM _ _ b, _, ξ | _, _, .anyM _ _ b, _, ξ
  | _, _, .mapM _ _ b, _, ξ | _, _, .consumeFirstM _ _ b _, _, ξ | _, _, .foldM _ _ _ b, _, ξ => by
      dsimp only [Comp.renameM, reSampC]; rw [reSampC_renameM_eq f b]

private theorem wkBotVar_cons_eq {S : Sig} {u a : Ty S} (Γ : List (Ty S)) :
    (wkBotVar (u := u) (a :: Γ) : ∀ ⦃t⦄, Var (a :: Γ) t → Var ((a :: Γ) ++ [u]) t) =
      liftRen (wkBotVar (u := u) Γ) := by
  funext t v; cases v <;> rfl

theorem elimDynExpr_liftStaticE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      elimDynExpr L (DynIdBase.liftStaticE e) = e.renameM (wkBotVar Γ) := by
  intro Γ t e; induction e <;> simp_all [DynIdBase.liftStaticE, elimDynExpr, Expr.renameM, wkBotVar_cons_eq]

theorem elimDynComp_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (L : PureOpLift ℓ Pt O) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      elimDynComp L (DynIdBase.liftStaticC c) = c.renameM (wkBotVar Γ) := by
  intro Γ t c; induction c <;> simp_all [DynIdBase.liftStaticC, elimDynComp, Comp.renameM, elimDynExpr_liftStaticE, wkBotVar_cons_eq]

theorem liftE_of_qFree_local {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (hq : qFree tbl e = true) :
    liftE I Emb tbl stbl e = .ret e := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a =>
      have ho : (tbl o).isSome = false := by simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1
      dsimp only [liftE, guardQ]; simp only [ho, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
  | _ => dsimp only [liftE, guardQ]; simp only [hq, ↓reduceIte]

private theorem noLIdsE_liftStaticE_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      noLIdsE (DynIdBase.liftStaticE e) = true := by
  intro Γ t e; induction e <;> simp_all [DynIdBase.liftStaticE, noLIdsE]

private theorem patchIdsInExpr_ind {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (PE : ∀ {Γ t}, Expr (dynExtOps O) Γ t → Prop)
    (hStaticE : ∀ {Γ t} (e : Expr O Γ t), PE (DynIdBase.liftStaticE e))
    (hPair : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ a) (eb : Expr (dynExtOps O) Γ b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.pair ea eb))
    (hFst : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ (.prod a b)),
      noLIdsE ea = true → PE ea → PE (.fst ea))
    (hLet : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ a) (eb : Expr (dynExtOps O) (a :: Γ) b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.letE ea eb))
    (hIds : ∀ {Γ}, PE (Γ := Γ) (.pair (DynIdBase.dynIdKeyE false) (DynIdBase.dynIdKeyE true))) :
    ∀ {Γ t} (e₀ : Expr O Γ t), PE (DynIdsCompile.patchIdsInExpr e₀)
  | _, _, .pair a b =>
      hPair _ _ (DynIdsCompile.noLIdsE_patchIdsInExpr a) (DynIdsCompile.noLIdsE_patchIdsInExpr b)
        (patchIdsInExpr_ind PE hStaticE hPair hFst hLet hIds a)
        (patchIdsInExpr_ind PE hStaticE hPair hFst hLet hIds b)
  | _, _, .fst a =>
      hFst _ (DynIdsCompile.noLIdsE_patchIdsInExpr a)
        (patchIdsInExpr_ind PE hStaticE hPair hFst hLet hIds a)
  | _, _, .letE a b => by
      dsimp only [DynIdsCompile.patchIdsInExpr]
      cases hp : DynIdsCompile.patchIdPairExpr a with
      | none =>
          exact hLet _ _ (DynIdsCompile.noLIdsE_patchIdsInExpr a)
            (DynIdsCompile.noLIdsE_patchIdsInExpr b)
            (patchIdsInExpr_ind PE hStaticE hPair hFst hLet hIds a)
            (patchIdsInExpr_ind PE hStaticE hPair hFst hLet hIds b)
      | some a' =>
          cases a with
          | pair p restE =>
              cases p with
              | pair k₁ k₂ =>
                  dsimp only [DynIdsCompile.patchIdPairExpr, DynIdsCompile.patchIdPairFst] at hp
                  unfold DynIdsCompile.patchIdPairBound at hp
                  split at hp
                  · cases hp
                    exact hLet _ _
                      (Bool.and_eq_true_iff.mpr ⟨rfl, noLIdsE_liftStaticE_local restE⟩)
                      (noLIdsE_liftStaticE_local b)
                      (hPair _ _ rfl (noLIdsE_liftStaticE_local restE) hIds (hStaticE restE))
                      (hStaticE b)
                  · cases hp
              | _ => cases hp
          | _ => cases hp
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil
  | _, _, .mulK _ _ | _, _, .divK _ _ | _, _, .modK _ _ | _, _, .not _ | _, _, .snd _
  | _, _, .inl _ | _, _, .inr _ | _, _, .some _ | _, _, .len _ | _, _, .tconst _ | _, _, .op _ _
  | _, _, .add _ _ | _, _, .sub _ _ | _, _, .lt _ _ | _, _, .eqN _ _ | _, _, .and _ _
  | _, _, .cons _ _ | _, _, .take _ _ | _, _, .appendL _ _ _ | _, _, .findB _ _ _
  | _, _, .anyB _ _ _ | _, _, .mapB _ _ _ | _, _, .tget _ _ | _, _, .ite _ _ _
  | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _ | _, _, .foldrB _ _ _ _ | _, _, .tset _ _ _ =>
      hStaticE _

private theorem patchIdsInComp_ind {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (PE : ∀ {Γ t}, Expr (dynExtOps O) Γ t → Prop)
    (PC : ∀ {Γ t}, Comp (dynExtOps O) I Γ t → Prop)
    (hStaticE : ∀ {Γ t} (e : Expr O Γ t), PE (DynIdBase.liftStaticE e))
    (hPair : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ a) (eb : Expr (dynExtOps O) Γ b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.pair ea eb))
    (hFst : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ (.prod a b)),
      noLIdsE ea = true → PE ea → PE (.fst ea))
    (hLet : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ a) (eb : Expr (dynExtOps O) (a :: Γ) b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.letE ea eb))
    (hIds : ∀ {Γ}, PE (Γ := Γ) (.pair (DynIdBase.dynIdKeyE false) (DynIdBase.dynIdKeyE true)))
    (hStaticC : ∀ {Γ t} (c : Comp O I Γ t), PC (DynIdBase.liftStaticC c))
    (hRet : ∀ {Γ t} (e : Expr (dynExtOps O) Γ t), PE e → PC (.ret e))
    (hBind : ∀ {Γ a b} (c : Comp (dynExtOps O) I Γ a) (k : Comp (dynExtOps O) I (a :: Γ) b),
      PC c → PC k → PC (.bind c k)) :
    ∀ {Γ t} (c₀ : Comp O I Γ t), PC (DynIdsCompile.patchIdsInComp c₀)
  | _, _, .ret e₀ => hRet _ (patchIdsInExpr_ind PE hStaticE hPair hFst hLet hIds e₀)
  | _, _, .bind c₁ c₂ =>
      hBind _ _
        (patchIdsInComp_ind PE PC hStaticE hPair hFst hLet hIds hStaticC hRet hBind c₁)
        (patchIdsInComp_ind PE PC hStaticE hPair hFst hLet hIds hStaticC hRet hBind c₂)
  | _, _, .ite _ _ _ | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _ | _, _, .sample _ _
  | _, _, .query _ _ | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ =>
      hStaticC _

theorem elimDyn_liftC_patchIdsInComp_transfer {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ι₀ ι₁ : Type}
    {T₀ : OracleSpec ι₀} {T₁ : OracleSpec ι₁}
    (I₀ : Iface (atomicSig ℓ Pt) T₀)
    (Emb : TEmbed T₀ T₁)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T₁)
    (hPure : ∀ p : AtomicPureOp,
      qFree tbl ((pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam).mkPure
        (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (stbl : SampQTbl (withAtomicSmp I₀) T₁)
    (hbad : ∀ s : (withAtomicSmp I₀).smp.Samp, isSamplePt s = true → (stbl s).isSome = true)
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (A : AnsPred (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f))
    (hFinAll : GsuppFiniteAll
      (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f) A)
    (W : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f))
    (idA idB : IdentityKey) :
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let hnoC : ∀ {Δ u} (x : Comp _ (withAtomicSmp I₀) Δ u),
        noSamp isSamplePt (liftC (withAtomicSmp I₀) Emb tbl stbl x) = true :=
      fun x => noSamp_liftC_local _ Emb tbl stbl isSamplePt hbad x
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I₀) Γ t)
      (ρ : Env Γ),
      let ce := reSampC f (dropSamplePtC
        (liftC (withAtomicSmp I₀) Emb tbl stbl (elimDynComp L (DynIdsCompile.patchIdsInComp c₀)))
        (hnoC _))
      let ci := reSampC f (dropSamplePtC
        (liftC (withAtomicSmp I₀) Emb tbl stbl
          (instDynComp L idA idB (DynIdsCompile.patchIdsInComp c₀)))
        (hnoC _))
      let ρ' := appendEnv ρ (.cons (idA, idB) .nil)
      wireEval ce ρ' = wireEval ci ρ ∧
        (compFitsW w (aEnc ℓ Pt) A ci ρ → compFitsW w (aEnc ℓ Pt) A ce ρ') ∧
        dynX A W ce ρ' ≤ dynX A W ci ρ := by
  intro L hnoC
  let J_pt := withOpQ (withAtomicSmp I₀) Emb tbl stbl
  let J_rs := reSampI (withBaseSmp J_pt) f
  let lReC : ∀ {Δ u}, Comp _ (withAtomicSmp I₀) Δ u → Comp _ J_rs Δ u :=
    fun c => reSampC f (dropSamplePtC (J := J_pt)
      (liftC (withAtomicSmp I₀) Emb tbl stbl c) (hnoC c))
  have hlReC_ren : ∀ {Δ Θ u} (c : Comp _ (withAtomicSmp I₀) Δ u) (ξ : ∀ ⦃r⦄, Var Δ r → Var Θ r),
      lReC (c.renameM ξ) = (lReC c).renameM ξ := fun c ξ => by
    dsimp only [lReC]
    have h1 := liftC_renameM_eq (withAtomicSmp I₀) Emb tbl stbl c ξ
    generalize hnoC (c.renameM ξ) = p
    revert p; rw [h1]; intro p
    exact (congrArg (reSampC f) (dropSamplePtC_renameM_eq (J := J_pt) _ (hnoC c) ξ p)).trans
      (reSampC_renameM_eq f _ ξ)
  have hStaticC : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp _ (withAtomicSmp I₀) Γ t) (ρ : Env Γ),
      let ce := lReC (elimDynComp L (DynIdBase.liftStaticC c))
      let ci := lReC (instDynComp L idA idB (DynIdBase.liftStaticC c))
      let ρ' := appendEnv ρ (.cons (idA, idB) .nil)
      wireEval ce ρ' = wireEval ci ρ ∧
        (compFitsW w (aEnc ℓ Pt) A ci ρ → compFitsW w (aEnc ℓ Pt) A ce ρ') ∧
        dynX A W ce ρ' ≤ dynX A W ci ρ := by
    intro Γ t c ρ
    dsimp only
    rw [elimDynComp_liftStaticC, DynIdBase.instDynComp_liftStaticC, hlReC_ren]
    have hξ : ∀ ⦃r⦄ (v : Var Γ r),
        (appendEnv ρ (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get (wkBotVar Γ v) = ρ.get v :=
      fun _ v => appendEnv_get_wkBotVar (u := IdsT ℓ Pt) ρ (idA, idB) v
    exact ⟨wireEval_renameM _ _ _ _ hξ,
      (compFitsW_renameM w (aEnc ℓ Pt) A _ _ _ _ hξ).mpr,
      (dynX_renameM A W _ _ _ _ hξ).le⟩
  have hQFreeBase : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t) (ρ : Env Γ),
      noLIdsE e = true → qFree tbl (instDynExpr L idA idB e) = true →
      let ce := lReC (.ret (elimDynExpr L e))
      let ci := lReC (.ret (instDynExpr L idA idB e))
      let ρ' := appendEnv ρ (.cons (idA, idB) .nil)
      wireEval ce ρ' = wireEval ci ρ ∧
        (compFitsW w (aEnc ℓ Pt) A ci ρ → compFitsW w (aEnc ℓ Pt) A ce ρ') ∧
        dynX A W ce ρ' ≤ dynX A W ci ρ := by
    intro Γ t e ρ hNL hqf
    have hqfe : qFree tbl (elimDynExpr L e) = true := by
      rw [qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB e hNL]; exact hqf
    have hli : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (instDynExpr L idA idB e)) =
        .ret (instDynExpr L idA idB e) :=
      liftE_of_qFree_local (withAtomicSmp I₀) Emb tbl stbl _ hqf
    have hle : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (elimDynExpr L e)) =
        .ret (elimDynExpr L e) :=
      liftE_of_qFree_local (withAtomicSmp I₀) Emb tbl stbl _ hqfe
    have hce : lReC (.ret (elimDynExpr L e)) = .ret (elimDynExpr L e) := by
      dsimp only [lReC]
      generalize hnoC (.ret (elimDynExpr L e)) = p; revert p; rw [hle]; intro; rfl
    have hci : lReC (.ret (instDynExpr L idA idB e)) = .ret (instDynExpr L idA idB e) := by
      dsimp only [lReC]
      generalize hnoC (.ret (instDynExpr L idA idB e)) = p; revert p; rw [hli]; intro; rfl
    dsimp only
    rw [hce, hci]
    exact ⟨congrArg pure (elimDynExpr_eval L idA idB e ρ),
      fun hf => exprFitsW_elimDynExpr_of_inst idA idB e ρ hNL hf,
      exprWork_elimDynExpr_le_inst W.f idA idB e ρ hNL⟩
  have hBind : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
      (ce₁ : Comp _ J_rs (Γ ++ [IdsT ℓ Pt]) a) (ci₁ : Comp _ J_rs Γ a)
      (ce₂ : Comp _ J_rs (a :: (Γ ++ [IdsT ℓ Pt])) b) (ci₂ : Comp _ J_rs (a :: Γ) b)
      (ρ : Env Γ),
      (wireEval ce₁ (appendEnv ρ (.cons (idA, idB) .nil)) = wireEval ci₁ ρ ∧
        (compFitsW w (aEnc ℓ Pt) A ci₁ ρ →
          compFitsW w (aEnc ℓ Pt) A ce₁ (appendEnv ρ (.cons (idA, idB) .nil))) ∧
        dynX A W ce₁ (appendEnv ρ (.cons (idA, idB) .nil)) ≤ dynX A W ci₁ ρ) →
      (∀ x,
        wireEval ce₂ (.cons x (appendEnv ρ (.cons (idA, idB) .nil))) = wireEval ci₂ (.cons x ρ) ∧
          (compFitsW w (aEnc ℓ Pt) A ci₂ (.cons x ρ) →
            compFitsW w (aEnc ℓ Pt) A ce₂ (.cons x (appendEnv ρ (.cons (idA, idB) .nil)))) ∧
          dynX A W ce₂ (.cons x (appendEnv ρ (.cons (idA, idB) .nil))) ≤
            dynX A W ci₂ (.cons x ρ)) →
      wireEval (.bind ce₁ ce₂) (appendEnv ρ (.cons (idA, idB) .nil)) =
          wireEval (.bind ci₁ ci₂) ρ ∧
        (compFitsW w (aEnc ℓ Pt) A (.bind ci₁ ci₂) ρ →
          compFitsW w (aEnc ℓ Pt) A (.bind ce₁ ce₂) (appendEnv ρ (.cons (idA, idB) .nil))) ∧
        dynX A W (.bind ce₁ ce₂) (appendEnv ρ (.cons (idA, idB) .nil)) ≤
          dynX A W (.bind ci₁ ci₂) ρ := by
    intro Γ a b ce₁ ci₁ ce₂ ci₂ ρ ⟨hw₁, hf₁, hd₁⟩ hk
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [wireEval]; rw [hw₁]; exact bind_congr fun x => (hk x).1
    · intro hfi
      refine ⟨hf₁ hfi.1, fun x hx => ?_⟩
      rw [hw₁] at hx
      exact ⟨(hfi.2 x hx).1, (hk x).2.1 (hfi.2 x hx).2⟩
    · have hb := hFinAll (wireEval ci₁ ρ)
      let S₂ := (fun x => dynX A W ci₂ (.cons x ρ)) '' gsupp J_rs A (wireEval ci₁ ρ)
      have hbdd : BddAbove S₂ := (hb.image _).bddAbove
      exact SessLiftSOK.dynX_bind_le A W ce₁ ce₂ _ hd₁ fun x hx => by
        rw [hw₁] at hx
        exact ((hk x).2.2).trans (le_csSup hbdd ⟨x, hx, rfl⟩)
  let PE : ∀ {Γ t},
      Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t → Prop :=
    fun e => ∀ ρ,
      wireEval (lReC (.ret (elimDynExpr L e))) (appendEnv ρ (.cons (idA, idB) .nil)) =
          wireEval (lReC (.ret (instDynExpr L idA idB e))) ρ ∧
        (compFitsW w (aEnc ℓ Pt) A (lReC (.ret (instDynExpr L idA idB e))) ρ →
          compFitsW w (aEnc ℓ Pt) A (lReC (.ret (elimDynExpr L e)))
            (appendEnv ρ (.cons (idA, idB) .nil))) ∧
        dynX A W (lReC (.ret (elimDynExpr L e))) (appendEnv ρ (.cons (idA, idB) .nil)) ≤
          dynX A W (lReC (.ret (instDynExpr L idA idB e))) ρ
  let PC : ∀ {Γ t},
      Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
        (withAtomicSmp I₀) Γ t → Prop :=
    fun c => ∀ ρ,
      wireEval (lReC (elimDynComp L c)) (appendEnv ρ (.cons (idA, idB) .nil)) =
          wireEval (lReC (instDynComp L idA idB c)) ρ ∧
        (compFitsW w (aEnc ℓ Pt) A (lReC (instDynComp L idA idB c)) ρ →
          compFitsW w (aEnc ℓ Pt) A (lReC (elimDynComp L c))
            (appendEnv ρ (.cons (idA, idB) .nil))) ∧
        dynX A W (lReC (elimDynComp L c)) (appendEnv ρ (.cons (idA, idB) .nil)) ≤
          dynX A W (lReC (instDynComp L idA idB c)) ρ
  have hlReC_congr : ∀ {Δ u} {c : Comp _ (withAtomicSmp I₀) Δ u} {c' : Comp _ J_pt Δ u}
      (h : liftC (withAtomicSmp I₀) Emb tbl stbl c = c'),
      lReC c = reSampC f (dropSamplePtC c' (h ▸ hnoC c)) := fun {Δ u c c'} h => by
    cases h; rfl
  intro Γ t c₀
  exact patchIdsInComp_ind PE PC
    (fun e ρ => hStaticC (.ret e) ρ)
    (fun ae be hNLa hNLb iha ihb ρ => by
      by_cases hqf : qFree tbl (instDynExpr L idA idB (.pair ae be)) = true
      · exact hQFreeBase (.pair ae be) ρ (Bool.and_eq_true_iff.mpr ⟨hNLa, hNLb⟩) hqf
      · simp only [Bool.not_eq_true] at hqf
        have hqfe : qFree tbl (elimDynExpr L (.pair ae be)) = false := by
          rw [qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB (.pair ae be) (Bool.and_eq_true_iff.mpr ⟨hNLa, hNLb⟩)]; exact hqf
        have hpair : ∀ {Δ a b} (x : Expr _ Δ a) (y : Expr _ Δ b), qFree tbl (.pair x y) = false →
            lReC (.ret (.pair x y)) = .bind (lReC (.ret x)) (.bind (lReC (.ret y)).wk1 (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
          intro Δ a b x y hq
          refine (hlReC_congr (c' := .bind (liftE _ _ _ _ x) (.bind (liftE _ _ _ _ y).wk1 (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
            (by dsimp only [liftC, liftE, guardQ]; exact ite_false_eq hq _ _)).trans ?_
          dsimp only [lReC, dropSamplePtC, reSampC, Comp.wk1]; congr 1; congr 1
          exact (congrArg (reSampC f) (dropSamplePtC_renameM_eq (J := J_pt) _ _ _ _)).trans (reSampC_renameM_eq f _ _)
        rw [show elimDynExpr L (.pair ae be) = .pair (elimDynExpr L ae) (elimDynExpr L be) from rfl,
          show instDynExpr L idA idB (.pair ae be) = .pair (instDynExpr L idA idB ae) (instDynExpr L idA idB be) from rfl,
          hpair _ _ hqfe, hpair _ _ hqf]
        refine hBind _ _ _ _ ρ (iha ρ) fun va => hBind _ _ _ _ (.cons va ρ) ?_ fun _ => ⟨rfl, fun _ => ⟨trivial, trivial⟩, le_rfl⟩
        have hξe : ∀ ⦃r⦄ (vr : Var (_ ++ [IdsT ℓ Pt]) r), (Env.cons va (appendEnv ρ (.cons (idA, idB) .nil))).get (.succ vr) = (appendEnv ρ (.cons (idA, idB) .nil)).get vr := fun _ _ => rfl
        have hξi : ∀ ⦃r⦄ (vr : Var _ r), (Env.cons va ρ).get (.succ vr) = ρ.get vr := fun _ _ => rfl
        exact ⟨(wireEval_renameM _ _ _ _ hξe).trans ((ihb ρ).1.trans (wireEval_renameM _ _ _ _ hξi).symm),
          fun hf => (compFitsW_renameM w (aEnc ℓ Pt) A _ _ _ _ hξe).mpr ((ihb ρ).2.1 ((compFitsW_renameM w (aEnc ℓ Pt) A _ _ _ _ hξi).mp hf)),
          (dynX_renameM A W _ _ _ _ hξe).le.trans ((ihb ρ).2.2.trans (dynX_renameM A W _ _ _ _ hξi).symm.le)⟩)
    (fun ea hNLa iha ρ => by
      by_cases hqf : qFree tbl (instDynExpr L idA idB (.fst ea)) = true
      · exact hQFreeBase (.fst ea) ρ hNLa hqf
      · simp only [Bool.not_eq_true] at hqf
        have hqfe : qFree tbl (elimDynExpr L (.fst ea)) = false := by
          rw [qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB (.fst ea) hNLa]; exact hqf
        have hfst : ∀ {Δ a b} (x : Expr _ Δ (.prod a b)), qFree tbl (.fst x) = false →
            lReC (.ret (.fst x)) = .bind (lReC (.ret x)) (.ret (.fst (.var .zero))) := fun x hq =>
          (hlReC_congr (c := .ret (.fst x)) (c' := .bind (liftE _ _ _ _ x) (.ret (.fst (.var .zero))))
            (by dsimp only [liftC, liftE, guardQ]; exact ite_false_eq hq _ _)).trans
            (by dsimp only [lReC, dropSamplePtC, reSampC]; rfl)
        rw [show elimDynExpr L (.fst ea) = .fst (elimDynExpr L ea) from rfl,
          show instDynExpr L idA idB (.fst ea) = .fst (instDynExpr L idA idB ea) from rfl, hfst _ hqfe, hfst _ hqf]
        exact hBind _ _ _ _ ρ (iha ρ) fun _ => ⟨rfl, fun _ => trivial, le_rfl⟩)
    (fun ea eb hNLa hNLb iha ihb ρ => by
      by_cases hqf : qFree tbl (instDynExpr L idA idB (.letE ea eb)) = true
      · exact hQFreeBase (.letE ea eb) ρ (Bool.and_eq_true_iff.mpr ⟨hNLa, hNLb⟩) hqf
      · simp only [Bool.not_eq_true] at hqf
        have hqfe : qFree tbl (elimDynExpr L (.letE ea eb)) = false := by
          rw [qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB (.letE ea eb) (Bool.and_eq_true_iff.mpr ⟨hNLa, hNLb⟩)]; exact hqf
        have hlet : ∀ {Δ a b} (x : Expr _ Δ a) (y : Expr _ (a :: Δ) b), qFree tbl (.letE x y) = false →
            lReC (.ret (.letE x y)) = .bind (lReC (.ret x)) (lReC (.ret y)) := fun x y hq =>
          (hlReC_congr (c := .ret (.letE x y)) (c' := .bind (liftE _ _ _ _ x) (liftE _ _ _ _ y))
            (by dsimp only [liftC, liftE, guardQ]; exact ite_false_eq hq _ _)).trans
            (by dsimp only [lReC, dropSamplePtC, reSampC]; rfl)
        rw [show elimDynExpr L (.letE ea eb) = .letE (elimDynExpr L ea) (elimDynExpr L eb) from rfl,
          show instDynExpr L idA idB (.letE ea eb) = .letE (instDynExpr L idA idB ea) (instDynExpr L idA idB eb) from rfl, hlet _ _ hqfe, hlet _ _ hqf]
        exact hBind _ _ _ _ ρ (iha ρ) fun x => ihb (.cons x ρ))
    (fun {Γ₀} ρ => by
      have hIdsQ : qFree tbl (instDynExpr (Γ := Γ₀) L idA idB (.pair (DynIdBase.dynIdKeyE false) (DynIdBase.dynIdKeyE true))) = true := by
        dsimp only [instDynExpr, DynIdBase.dynIdKeyE, qFree]
        rw [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure]; rfl
      exact hQFreeBase _ ρ rfl hIdsQ)
    (fun c ρ => hStaticC c ρ) (fun _ h => h) (fun _ _ ihc ihk ρ => hBind _ _ _ _ ρ (ihc ρ) fun x => ihk (.cons x ρ)) c₀

theorem spkTight_transfer_init {ℓ w : ℕ} (n q : ℕ) {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    (I : Iface (atomicSig ℓ Pt) T₁)
    (Emb : TEmbed T₁ T₂)
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T₂)
    (stbl : SampQTbl (withAtomicSmp I) T₂)
    (hPure : ∀ p : AtomicPureOp,
      qFree tbl ((pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (hbad : ∀ s, isSamplePt s = true → (stbl s).isSome = true)
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I) Emb tbl stbl)))
    (A : AnsPred (reSampI (withBaseSmp (withOpQ (withAtomicSmp I) Emb tbl stbl)) f))
    (hFinAll : GsuppFiniteAll (reSampI (withBaseSmp (withOpQ (withAtomicSmp I) Emb tbl stbl)) f) A)
    (W : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (withBaseSmp (withOpQ (withAtomicSmp I) Emb tbl stbl)) f))
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (init₁ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) [rIn] (.prod .unit R₀.σ))
    (idA idB : IdentityKey) (x : rIn.denote)
    (hInit₁ : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (DynIdsCompile.patchIdsInComp R₀.init) = init₁)
    (hno1 : noSamp isSamplePt (liftC (withAtomicSmp I) Emb tbl stbl init₁) = true)
    (hnoDyn : noSamp isSamplePt (liftC (withAtomicSmp I) Emb tbl stbl
      (DynIdsCompile.dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀).init) = true)
    (Reach₁ : ℕ → R₀.σ.denote → Prop)
    (hFit1 : compFitsW w (aEnc ℓ Pt) A (reSampC f (dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl init₁) hno1)) (.cons x .nil))
    (hDyn1 : dynX A W (reSampC f (dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl init₁) hno1)) (.cons x .nil) ≤ spkSessXI ℓ q n)
    (hRch1 : ∀ v ∈ gsupp _ A (wireEval (reSampC f (dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl init₁) hno1)) (.cons x .nil)), Reach₁ q v.2) :
    let cDyn := reSampC f (dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl
      (DynIdsCompile.dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀).init) hnoDyn)
    compFitsW w (aEnc ℓ Pt) A cDyn (.cons ((idA, idB), x) .nil) ∧
      dynX A W cDyn (.cons ((idA, idB), x) .nil) ≤ spkSessXI ℓ q n ∧
      (∀ v ∈ gsupp _ A (wireEval cDyn (.cons ((idA, idB), x) .nil)), Reach₁ q v.2) := by
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  have hw9 : 9 ≤ w := le_trans (by decide : 9 ≤ 64) hWin.1
  have htr := elimDyn_liftC_patchIdsInComp_transfer (w := w) I Emb tbl hPure stbl hbad f A hFinAll W idA idB R₀.init (.cons x .nil)
  rw [hInit₁] at htr
  let hno0 := noSamp_liftC_local (withAtomicSmp I) Emb tbl stbl isSamplePt hbad (elimDynComp L (DynIdsCompile.patchIdsInComp R₀.init))
  let ce := reSampC f (dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl (elimDynComp L (DynIdsCompile.patchIdsInComp R₀.init))) hno0)
  let ci := reSampC f (dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl init₁) hno1)
  let ren2₀ : ∀ ⦃u⦄, Var [rIn, IdsT ℓ Pt] u → Var [rIn, IdsT ℓ Pt, .prod (IdsT ℓ Pt) rIn] u := ren2 (Γ := [.prod (IdsT ℓ Pt) rIn])
  have hren2 : ∀ {p}, reSampC f (dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl ((elimDynComp L (DynIdsCompile.patchIdsInComp R₀.init)).renameM ren2₀)) p) = ce.renameM ren2₀ := by
    intro p
    have h1 := liftC_renameM_eq (withAtomicSmp I) Emb tbl stbl (elimDynComp L (DynIdsCompile.patchIdsInComp R₀.init)) ren2₀
    revert p; rw [h1]; intro p
    exact (congrArg (reSampC f) (dropSamplePtC_renameM_eq (J := withOpQ (withAtomicSmp I) Emb tbl stbl) _ hno0 ren2₀ p)).trans (reSampC_renameM_eq f _ ren2₀)
  have hDynInitEq : reSampC f (dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl
      (DynIdsCompile.dynPatchInitOnlyRed L R₀).init) hnoDyn) =
      .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1)) (ce.renameM ren2₀)) := by
    dsimp only [DynIdsCompile.dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, liftC]
    have hf0 : ∀ {p}, reSampC f (dropSamplePtC (liftE (withAtomicSmp I) Emb tbl stbl (Γ := [dynInTy rIn]) (.fst .v0)) p) = .ret (.fst .v0) := fun {_} => rfl
    have hs1 : ∀ {p}, reSampC f (dropSamplePtC (liftE (withAtomicSmp I) Emb tbl stbl (Γ := [IdsT ℓ Pt, dynInTy rIn]) (.snd .v1)) p) = .ret (.snd .v1) := fun {_} => rfl
    dsimp only [dropSamplePtC, reSampC]; rw [hf0, hs1, hren2]
  have hξ2 : ∀ ⦃u⦄ (v : Var [rIn, IdsT ℓ Pt] u),
      (Env.cons x (Env.cons (t := IdsT ℓ Pt) (idA, idB) (Env.cons (t := .prod (IdsT ℓ Pt) rIn) ((idA, idB), x) .nil))).get (ren2₀ v) =
        (appendEnv (.cons x .nil) (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get v := by
    intro u v; rcases v with _ | ⟨_ | w⟩ <;> first | rfl | exact nomatch w
  have hceFit := (compFitsW_renameM w (aEnc ℓ Pt) A ce ren2₀ _ _ hξ2).mpr (htr.2.1 hFit1)
  have hceWire := (wireEval_renameM ce ren2₀ _ _ hξ2).trans htr.1
  have hceDyn := (dynX_renameM A W ce ren2₀ _ _ hξ2).le.trans (htr.2.2.trans hDyn1)
  dsimp only; rw [hDynInitEq]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨trivial, fun ids hids => ?_⟩
    cases mem_gsupp_pure hids
    refine ⟨valFitsW_idsT hw9 idA idB, trivial, fun x' hx' => ?_⟩
    cases mem_gsupp_pure hx'; exact ⟨hInFit x, hceFit⟩
  · refine (SessLiftSOK.dynX_bind_le A W _ _ _ (Bc := 0) (Bk := spkSessXI ℓ q n) le_rfl fun ids hids => ?_).trans (by omega)
    cases mem_gsupp_pure hids
    refine (SessLiftSOK.dynX_bind_le A W _ _ _ (Bc := 0) (Bk := spkSessXI ℓ q n) le_rfl fun x' hx' => ?_).trans (by omega)
    cases mem_gsupp_pure hx'; exact hceDyn
  · intro v hv
    obtain ⟨ids, hids, hv1⟩ := mem_gsupp_bind hv
    cases mem_gsupp_pure hids
    obtain ⟨x', hx', hv2⟩ := mem_gsupp_bind hv1
    cases mem_gsupp_pure hx'
    exact hRch1 v (hceWire ▸ hv2)

/-- **Generic `C9` dynamic-ID runtime-bounds transfer for `SessBaseTightRuntimeBounds`**:
transfers `SessBaseTightRuntimeBounds` from any static `(idA, idB)` reduction family `R_id`
directly to `DynIdsCompile.dynPatchInitOnlyRed L R₀` (`0` extra `dynX`). -/
noncomputable def sessBaseTightRuntimeBounds_dynPatchInitOnlyRed {ℓ w : ℕ} (n q : ℕ) {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps₀ : RedOps (fun o => sessOkOpB o = true) R₀)
    (R_id : IdentityKey → IdentityKey →
      CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
        rIn .unit .bool .bool)
    (hσ : ∀ idA idB, (R_id idA idB).σ = R₀.σ)
    (hInit : ∀ idA idB,
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
        (DynIdsCompile.patchIdsInComp R₀.init) = hσ idA idB ▸ (R_id idA idB).init)
    (hHdl : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).handle = R₀.handle)
    (hFin : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).finish = R₀.finish)
    (hRun : ∀ idA idB, SessBaseTightRuntimeBounds n q hLaw hWin (R_id idA idB)) :
    SessBaseTightRuntimeBounds n q hLaw hWin
      (DynIdsCompile.dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀) := by
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
  have hOpsDynRs := reSamp_liftSessBaseRedPt_redOps_spqrSplit f
    (DynIdsCompile.redOps_dynPatchInitOnlyRed L (fun p hp => by rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩) hOps₀)
  have hAll : ∀ (idA idB : IdentityKey) (x : rIn.denote) (R₁ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
      (hσ₁ : R₁.σ = R₀.σ)
      (hI₁ : instDynComp L idA idB (DynIdsCompile.patchIdsInComp R₀.init) = hσ₁ ▸ R₁.init)
      (hH₁ : hσ₁ ▸ R₁.handle = R₀.handle) (hF₁ : hσ₁ ▸ R₁.finish = R₀.finish)
      (hR₁ : SessBaseTightRuntimeBounds n q hLaw hWin R₁),
      let J_rs := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)) f
      let R_dyn := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) (DynIdsCompile.dynPatchInitOnlyRed L R₀))
      let A : AnsPred J_rs := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
      let W := (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
      let Reach₁ : ℕ → R₀.σ.denote → Prop := fun k s => hR₁.Reach x k (hσ₁.symm ▸ s)
      compFitsW w (aEnc ℓ Pt) A R_dyn.init (.cons ((idA, idB), x) .nil) ∧
      dynX A W R_dyn.init (.cons ((idA, idB), x) .nil) ≤ spkSessXI ℓ q n ∧
      (∀ v ∈ gsupp J_rs A (wireEval R_dyn.init (.cons ((idA, idB), x) .nil)), Reach₁ q v.2) ∧
      (∀ k t s, k < q → (BitCodec.encode t).length ≤ n → Reach₁ (k + 1) s →
        dynX A W R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ spkSessXS ℓ q n ∧
        compFitsW w (aEnc ℓ Pt) A R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ∧
        ∀ v ∈ gsupp J_rs A (wireEval R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
          (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach₁ k v.2) ∧
      (∀ k s b, k ≤ q → Reach₁ k s →
        dynX A W R_dyn.finish (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n ∧
        compFitsW w (aEnc ℓ Pt) A R_dyn.finish (.cons s (.cons b .nil))) := by
    intro idA idB x R₁ hσ₁ hI₁ hH₁ hF₁ hR₁
    rcases R₀ with ⟨σ₀, init₀, hdl₀, fin₀⟩; rcases R₁ with ⟨σ₁, init₁, hdl₁, fin₁⟩
    dsimp only at hσ₁; subst hσ₁; dsimp only at hI₁ hH₁ hF₁; subst hH₁; subst hF₁
    obtain ⟨hF, hD, hR⟩ := spkTight_transfer_init n q hWin (extractPtPrfBaseIface ℓ Pt)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) (fun _ => rfl)
      (by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl)
      f (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam) (sessBasePtPrf_gsuppFiniteAll_tight hLaw w hw0)
      (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W hInFit
      ⟨σ₁, init₀, hdl₁, fin₁⟩ init₁ idA idB x hI₁
      (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) init₁)
      (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) _)
      (fun k s => hR₁.Reach x k s) (hR₁.fitsInit x) (hR₁.hio x).dynInit (hR₁.reachInit x)
    exact ⟨hF, hD, hR,
      fun k t s hk ht hR => ⟨(hR₁.hio x).dynStep k t s hk ht hR, hR₁.fitsStep x k t s hk ht hR,
        fun v hv => ⟨hR₁.smR x k t s hk ht hR v hv, hR₁.reachStep x k s hk hR t ht v hv⟩⟩,
      fun k s b hk hR => ⟨(hR₁.hio x).dynFin k s b hk hR, hR₁.fitsFin x k s b hk hR⟩⟩
  let hA := fun idA idB x => hAll idA idB x (R_id idA idB) (hσ idA idB) (hInit idA idB) (hHdl idA idB) (hFin idA idB) (hRun idA idB)
  exact
    { Reach := fun ⟨⟨idA, idB⟩, x⟩ k s => (hRun idA idB).Reach x k ((hσ idA idB).symm ▸ s)
      hio := fun ⟨⟨idA, idB⟩, x⟩ =>
        { sitesInit := sitesOK_of_compOps _ _ _ hOpsDynRs.1, dynInit := (hA idA idB x).2.1
          sitesStep := fun _ _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsDynRs.2.1
          dynStep := fun k t s hk ht hR => ((hA idA idB x).2.2.2.1 k t s hk ht hR).1
          sitesFin := fun _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsDynRs.2.2
          dynFin := fun k s b hk hR => ((hA idA idB x).2.2.2.2 k s b hk hR).1 }
      smR := fun ⟨⟨idA, idB⟩, x⟩ k t s hk ht hR v hv => (((hA idA idB x).2.2.2.1 k t s hk ht hR).2.2 v hv).1
      fitsInit := fun ⟨⟨idA, idB⟩, x⟩ => (hA idA idB x).1
      fitsStep := fun ⟨⟨idA, idB⟩, x⟩ k t s hk ht hR => ((hA idA idB x).2.2.2.1 k t s hk ht hR).2.1
      fitsFin := fun ⟨⟨idA, idB⟩, x⟩ k s b hk hR => ((hA idA idB x).2.2.2.2 k s b hk hR).2
      reachInit := fun ⟨⟨idA, idB⟩, x⟩ => (hA idA idB x).2.2.1
      reachStep := fun ⟨⟨idA, idB⟩, x⟩ k s hk hR t ht v hv => (((hA idA idB x).2.2.2.1 k t s hk ht hR).2.2 v hv).2 }

/-- **Generic `C9` dynamic-ID runtime-bounds transfer for `SessCoinTightRuntimeBounds`**:
transfers `SessCoinTightRuntimeBounds` from any static `(idA, idB)` reduction family `R_id`
directly to `DynIdsCompile.dynPatchInitOnlyRed L R₀` (`0` extra `dynX`). -/
noncomputable def sessCoinTightRuntimeBounds_dynPatchInitOnlyRed {ℓ w : ℕ} (n q : ℕ) {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps₀ : RedOps (fun o => sessOkOpB o = true) R₀)
    (R_id : IdentityKey → IdentityKey →
      CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
        rIn .unit .bool .bool)
    (hσ : ∀ idA idB, (R_id idA idB).σ = R₀.σ)
    (hInit : ∀ idA idB,
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
        (DynIdsCompile.patchIdsInComp R₀.init) = hσ idA idB ▸ (R_id idA idB).init)
    (hHdl : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).handle = R₀.handle)
    (hFin : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).finish = R₀.finish)
    (hRun : ∀ idA idB, SessCoinTightRuntimeBounds n q hLaw hWin (R_id idA idB)) :
    SessCoinTightRuntimeBounds n q hLaw hWin
      (DynIdsCompile.dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀) := by
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  have hOpsDynRs := reSamp_liftSessCoinBaseRed_redOps_spqrSplit f
    (DynIdsCompile.redOps_dynPatchInitOnlyRed L (fun p hp => by rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩) hOps₀)
  have hAll : ∀ (idA idB : IdentityKey) (x : rIn.denote) (R₁ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
      (hσ₁ : R₁.σ = R₀.σ)
      (hI₁ : instDynComp L idA idB (DynIdsCompile.patchIdsInComp R₀.init) = hσ₁ ▸ R₁.init)
      (hH₁ : hσ₁ ▸ R₁.handle = R₀.handle) (hF₁ : hσ₁ ▸ R₁.finish = R₀.finish)
      (hR₁ : SessCoinTightRuntimeBounds n q hLaw hWin R₁),
      let J_rs := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f
      let R_dyn := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam (DynIdsCompile.dynPatchInitOnlyRed L R₀))
      let A : AnsPred J_rs := sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam
      let W := (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
      let Reach₁ : ℕ → R₀.σ.denote → Prop := fun k s => hR₁.Reach x k (hσ₁.symm ▸ s)
      compFitsW w (aEnc ℓ Pt) A R_dyn.init (.cons ((idA, idB), x) .nil) ∧
      dynX A W R_dyn.init (.cons ((idA, idB), x) .nil) ≤ spkSessXI ℓ q n ∧
      (∀ v ∈ gsupp J_rs A (wireEval R_dyn.init (.cons ((idA, idB), x) .nil)), Reach₁ q v.2) ∧
      (∀ k t s, k < q → (BitCodec.encode t).length ≤ n → Reach₁ (k + 1) s →
        dynX A W R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ spkSessXS ℓ q n ∧
        compFitsW w (aEnc ℓ Pt) A R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ∧
        ∀ v ∈ gsupp J_rs A (wireEval R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
          (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach₁ k v.2) ∧
      (∀ k s b, k ≤ q → Reach₁ k s →
        dynX A W R_dyn.finish (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n ∧
        compFitsW w (aEnc ℓ Pt) A R_dyn.finish (.cons s (.cons b .nil))) := by
    intro idA idB x R₁ hσ₁ hI₁ hH₁ hF₁ hR₁
    rcases R₀ with ⟨σ₀, init₀, hdl₀, fin₀⟩; rcases R₁ with ⟨σ₁, init₁, hdl₁, fin₁⟩
    dsimp only at hσ₁; subst hσ₁; dsimp only at hI₁ hH₁ hF₁; subst hH₁; subst hF₁
    obtain ⟨hF, hD, hR⟩ := spkTight_transfer_init n q hWin (coinOnlyIface ℓ Pt)
      (coinEmb (sessPrimSpec ℓ Pt)) (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) (fun _ => rfl)
      (by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl)
      f (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam) (sessCoinBase_gsuppFiniteAll_tight hLaw w hw0)
      (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W hInFit
      ⟨σ₁, init₀, hdl₁, fin₁⟩ init₁ idA idB x hI₁
      (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam init₁)
      (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam _)
      (fun k s => hR₁.Reach x k s) (hR₁.fitsInit x) (hR₁.hio x).dynInit (hR₁.reachInit x)
    exact ⟨hF, hD, hR,
      fun k t s hk ht hR => ⟨(hR₁.hio x).dynStep k t s hk ht hR, hR₁.fitsStep x k t s hk ht hR,
        fun v hv => ⟨hR₁.smR x k t s hk ht hR v hv, hR₁.reachStep x k s hk hR t ht v hv⟩⟩,
      fun k s b hk hR => ⟨(hR₁.hio x).dynFin k s b hk hR, hR₁.fitsFin x k s b hk hR⟩⟩
  let hA := fun idA idB x => hAll idA idB x (R_id idA idB) (hσ idA idB) (hInit idA idB) (hHdl idA idB) (hFin idA idB) (hRun idA idB)
  exact
    { Reach := fun ⟨⟨idA, idB⟩, x⟩ k s => (hRun idA idB).Reach x k ((hσ idA idB).symm ▸ s)
      hio := fun ⟨⟨idA, idB⟩, x⟩ =>
        { sitesInit := sitesOK_of_compOps _ _ _ hOpsDynRs.1, dynInit := (hA idA idB x).2.1
          sitesStep := fun _ _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsDynRs.2.1
          dynStep := fun k t s hk ht hR => ((hA idA idB x).2.2.2.1 k t s hk ht hR).1
          sitesFin := fun _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsDynRs.2.2
          dynFin := fun k s b hk hR => ((hA idA idB x).2.2.2.2 k s b hk hR).1 }
      smR := fun ⟨⟨idA, idB⟩, x⟩ k t s hk ht hR v hv => (((hA idA idB x).2.2.2.1 k t s hk ht hR).2.2 v hv).1
      fitsInit := fun ⟨⟨idA, idB⟩, x⟩ => (hA idA idB x).1
      fitsStep := fun ⟨⟨idA, idB⟩, x⟩ k t s hk ht hR => ((hA idA idB x).2.2.2.1 k t s hk ht hR).2.1
      fitsFin := fun ⟨⟨idA, idB⟩, x⟩ k s b hk hR => ((hA idA idB x).2.2.2.2 k s b hk hR).2
      reachInit := fun ⟨⟨idA, idB⟩, x⟩ => (hA idA idB x).2.2.1
      reachStep := fun ⟨⟨idA, idB⟩, x⟩ k s hk hR t ht v hv => (((hA idA idB x).2.2.2.1 k t s hk ht hR).2.2 v hv).2 }

end ElimDynTransfer

/-! ## §4. Unified `SpkLiftCtx` Combinators & Concrete Coin / `PtPrf` Instantiations -/

section SpkLiftCtxSection

/-- Map any non-pure `atomicSessionOps` operator to its underlying `SessOp` (`none` on
`atomicPureOps`). -/
@[expose] def spkSessOpOf {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Option SessOp
  | .inl (.inl (.inl (.inl _))) => none
  | .inl (.inl (.inl (.inr (.inl .ptEncPk)))) => some .ptEnc
  | .inl (.inl (.inl (.inr (.inr o)))) => some (.sym o)
  | .inl (.inl (.inr o)) => some (.grp o)
  | .inl (.inr (.inl .ptDecPk)) => some .ptDec
  | .inl (.inr (.inr o)) => some (.curve o)
  | .inr o => some (.spqr o)

/-- `true` iff `o` is `.grp .ptEq`. -/
@[expose] def isPtEqOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Bool
  | .inl (.inl (.inr .ptEq)) => true
  | _ => false

/-- `true` iff `e` contains no `.grp .ptEq` operator node. -/
@[expose] def noPtEqE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => !isPtEqOp o && noPtEqE a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noPtEqE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => noPtEqE a && noPtEqE b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => noPtEqE a && noPtEqE b && noPtEqE c

/-- Target-independent tabled-op freedom check (`true` iff every op node in `e` is in
`atomicPureOps`). -/
@[expose] def spkPureOnlyE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => !(spkSessOpOf o).isSome && spkPureOnlyE a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => spkPureOnlyE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => spkPureOnlyE a && spkPureOnlyE b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => spkPureOnlyE a && spkPureOnlyE b && spkPureOnlyE c

theorem spkCod_adm {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) (so : SessOp)
    (hso : spkSessOpOf o = some so) :
    adm ℓ Pt ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o) = true := by
  rcases o with (((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
  · exact nomatch hso
  · rfl
  · exact symCod_adm o
  · exact grpCod_adm o
  · rfl
  · rfl
  · rfl
  · exact spqrCod_adm o

/-- Per-`SessOp` serializer slope (`97` on the 31 flat `SessOp`s, `4100` on `.spqrChainAddEpoch`). -/
@[expose] def spkOpDomSlope : SessOp → ℕ
  | .spqr .spqrChainAddEpoch => 4100
  | _ => 97

/-- Per-`SessOp` query-site constant fuel ceiling (deserialization + fixed serializer overhead). -/
@[expose] def spkOpQConst (ℓ : ℕ) : SessOp → ℕ
  | .sym .aes256CbcEnc => 4096 * ℓ + 2 ^ 28
  | .sym .aes256CbcDec => 4096 * ℓ + 2 ^ 28
  | .sym .signalMsgEncode => 4096 * ℓ + 2 ^ 28
  | .grp .ptEncBytes => 2 ^ 26
  | .spqr .spqrNegotiateInit => 2 ^ 33
  | .spqr .spqrBraidSend => 2 ^ 33
  | .spqr .spqrBraidRecv => 2 ^ 33
  | .spqr .spqrChainFromVn => 2 ^ 36
  | .spqr .spqrChainAddEpoch => 2 ^ 36
  | .spqr .spqrChainNextKey => 1350000
  | .spqr _ => 2 ^ 30
  | _ => 1350000

/-- Bound `(smRBits t v).length ≤ spkSessRespCap ℓ` across all 5 `SessG ℓ` arms from
`ValFitsW w` (`w ≤ 192`), send/inject wire length `≤ 3 * ℓ + 2 ^ 18` bytes, and corrupt
`GhostState` bit-length `≤ 2 ^ 25`. -/
theorem smRBits_length_le_spkSessRespCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192)
    (t : (SessG ℓ).Domain)
    (v : (ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote)
    (hFit : ValFitsW w (aEnc ℓ Pt) (ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) GhostStT) v)
    (hSend : ∀ wire, v.1 = some wire → wire.length ≤ 3 * ℓ + 2 ^ 18)
    (hCorr : ∀ g, v.2.2 = some g → (BitCodec.encode g).length ≤ 2 ^ 25) :
    (smRBits t v).length ≤ spkSessRespCap ℓ := by
  have h2pow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hNatLen : ∀ k : ℕ, Fits w k → (BitCodec.encode k).length ≤ 388 := fun k hk => by
    have hk192 : k < 2 ^ 192 := lt_of_lt_of_le hk h2pow
    have hb : bits k ≤ 192 := by
      unfold bits
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · decide
      · have hlog : Nat.log 2 k < 192 := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hk192
        omega
    have he := encode_nat_length_le k
    omega
  have hSendArm : (BitCodec.encode v.1).length ≤ spkSessRespCap ℓ := by
    dsimp only [spkSessRespCap]
    rcases hv1 : v.1 with _ | wire
    · change 1 ≤ 128 * ℓ + 2 ^ 27; omega
    · change (true :: BitCodec.encode wire).length ≤ 128 * ℓ + 2 ^ 27
      rw [List.length_cons, encode_bv8_list_len wire]; have hw := hSend wire hv1; omega
  have hRecvArm : (BitCodec.encode v.2.1).length ≤ spkSessRespCap ℓ := by
    dsimp only [spkSessRespCap]; have hFit2 := hFit.2.1
    rcases hv2 : v.2.1 with _ | (⟨⟩ | ⟨ep, idx, m?⟩)
    · change 1 ≤ 128 * ℓ + 2 ^ 27; omega
    · change 2 ≤ 128 * ℓ + 2 ^ 27; omega
    · rw [hv2] at hFit2; obtain ⟨hep, hidx, _⟩ := hFit2
      have lep := hNatLen ep hep; have lidx := hNatLen idx hidx
      rcases m? with _ | m
      · change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++ [false]))).length ≤ 128 * ℓ + 2 ^ 27
        simp only [List.length_cons, List.length_append, List.length_nil]; omega
      · change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ 128 * ℓ + 2 ^ 27
        simp only [List.length_cons, List.length_append, encode_plain_len ℓ m]; omega
  rcases t with (((s | ij) | dl) | df) | cr
  · exact hSendArm
  · exact hSendArm
  · exact hRecvArm
  · exact hRecvArm
  · dsimp only [smRBits, spkSessRespCap]
    rcases hv3 : v.2.2 with _ | g
    · change 1 ≤ 128 * ℓ + 2 ^ 27; omega
    · change (true :: BitCodec.encode g).length ≤ 128 * ℓ + 2 ^ 27
      rw [List.length_cons]; have hg := hCorr g hv3; omega

/-- **Unified SPK / OuterCoin lifting context**: packages `reSampC ∘ dropSamplePtC ∘ liftC` across
`coinOnlyIface`, `extractPtPrfBaseIface`, and inline-`.ptEq` `Hop2` kits so every shared
`SpqrSim` / `DrSessionSim` / `KemFailTrack` `SessOK` proof is written once. -/
structure SpkLiftCtx (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) where
  {ι₀ : Type}
  {T₀ : OracleSpec ι₀}
  {ι' : Type}
  {T' : OracleSpec ι'}
  I₀ : Iface (atomicSig ℓ Pt) T₀
  Emb : TEmbed T₀ T'
  tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T'
  stbl : SampQTbl (withAtomicSmp I₀) T'
  hbad : ∀ s, isSamplePt s = true → (stbl s).isSome = true
  stbl_nonPt : ∀ s, isSamplePt s = false → (stbl s).isSome = false
  f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl))
  A : AnsPred (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)
  W : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)
  hw64 : 64 ≤ w
  hw192 : w ≤ 192
  hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768
  hCapFit : Fits w (64 * ℓ + 2 ^ 26)
  tbl_isSome_nonPtEq :
    ∀ o, o ≠ .inl (.inl (.inr .ptEq)) → (tbl o).isSome = (spkSessOpOf o).isSome
  wf_le_nonPtEq :
    ∀ o, o ≠ .inl (.inl (.inr .ptEq)) → ∀ x,
      W.f o x ≤
        1600 * (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost o +
          1600 * sessPureOpSz ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) w o x
  ws_le : ∀ s x, W.s s x ≤ 6
  samplePt_ok :
    ∀ (hs : (stbl (.base .pt)).isSome = true),
      W.q (.inr (.inl ⟨.base .pt, hs⟩)) () ≤ 524288 ∧
      ∀ y, A (.inr (.inl ⟨.base .pt, hs⟩)) () y → ValFitsW w (aEnc ℓ Pt) PtT y
  op_query_ok :
    ∀ (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
      (so : SessOp),
      o ≠ .inl (.inl (.inr .ptEq)) →
      (hso : spkSessOpOf o = some so) →
      ∀ (h : (tbl o).isSome = true),
        ∃ hraw : ((tbl o).get h).raw =
            (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o,
          (∀ Γ, ((tbl o).get h).postE Γ = hraw ▸ .var .zero) ∧
          (∀ x, W.q (.inl ⟨o, h⟩) x ≤
            spkOpDomSlope so *
              (1 + (sessOpTagBits so).length +
                ((((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).bitCodec
                  (by
                    rcases o with (((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
                    · exact nomatch hso
                    · trivial
                    · cases o <;> trivial
                    · cases o <;> trivial
                    · trivial
                    · trivial
                    · trivial
                    · cases o <;> trivial)).encode x).length) +
              spkOpQConst ℓ so) ∧
          (∀ x y, A (.inl ⟨o, h⟩) x y →
            ValFitsW w (aEnc ℓ Pt) ((tbl o).get h).raw y ∧
            (layEnc (aEnc ℓ Pt)
              (sLayPt ℓ Pt ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o)
                (adm_noTbl _ (spkCod_adm o so hso)))
              (hraw ▸ y)).length ≤ spkOpCapTight ℓ so)

namespace SpkLiftCtx

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)

/-- Compiled `reSampI` target interface of `ctx`. -/
@[expose, reducible] def J_rs : Iface (atomicSig ℓ Pt) ctx.T' :=
  reSampI (withBaseSmp (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)) ctx.f

/-- Lift an expression across `ctx` (`reSampC ∘ dropSamplePtC ∘ liftE`). -/
@[expose] def liftReE {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) ctx.J_rs Γ t :=
  reSampC ctx.f
    (dropSamplePtC (liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e)
      (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl
        isSamplePt e))

/-- Lift a computation across `ctx` (`reSampC ∘ dropSamplePtC ∘ liftC`). -/
@[expose] def liftReC {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) ctx.J_rs Γ t :=
  reSampC ctx.f
    (dropSamplePtC (liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl c)
      (noSamp_liftC_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl
        isSamplePt ctx.hbad c))

/-- Unified `SessOK` predicate specialized to `ctx`. -/
abbrev OK {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop)
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    (Q : Env Γ → t.denote → Prop) (B : ℕ) : Prop :=
  SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReC c) Q B

theorem liftReC_ret {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) :
    ctx.liftReC (.ret e) = ctx.liftReE e := rfl

theorem liftReC_bind {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ a)
    (k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀)
      (a :: Γ) b) :
    ctx.liftReC (.bind c k) = .bind (ctx.liftReC c) (ctx.liftReC k) := rfl

theorem qFree_eq_spkPureOnlyE {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (hno : noPtEqE e = true) :
    qFree ctx.tbl e = spkPureOnlyE e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
      obtain ⟨hno_o, ha⟩ := Bool.and_eq_true_iff.mp hno
      have hne : o ≠ .inl (.inl (.inr .ptEq)) := by
        rintro rfl; exact Bool.noConfusion hno_o
      dsimp only [qFree, spkPureOnlyE]
      rw [ctx.tbl_isSome_nonPtEq o hne, iha ha]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
      exact ih hno
  | add a b ih1 ih2 | sub a b ih1 ih2 | lt a b ih1 ih2 | eqN a b ih1 ih2 | and a b ih1 ih2
  | pair a b ih1 ih2 | cons a b ih1 ih2 | take a b ih1 ih2 | appendL _ a b ih1 ih2
  | findB _ a b ih1 ih2 | anyB _ a b ih1 ih2 | mapB _ a b ih1 ih2 | tget a b ih1 ih2
  | letE a b ih1 ih2 =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hno
      dsimp only [qFree, spkPureOnlyE]; rw [ih1 h1, ih2 h2]
  | ite a b c ih1 ih2 ih3 | caseOpt a b c ih1 ih2 ih3 | caseSum a b c ih1 ih2 ih3
  | foldrB _ a b c ih1 ih2 ih3 | tset a b c ih1 ih2 ih3 =>
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hno
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      dsimp only [qFree, spkPureOnlyE]; rw [ih1 h1, ih2 h2, ih3 h3]

theorem qFree_of_pure {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (hno : noPtEqE e = true) (hpure : spkPureOnlyE e = true) :
    qFree ctx.tbl e = true :=
  (ctx.qFree_eq_spkPureOnlyE e hno).trans hpure

private theorem noSamp_of_eq (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : c₁ = c₂)
    (h₁ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₁ = true) :
    noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true := by
  subst heq; exact h₁

private theorem liftRe_congr_aux (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : c₁ = c₂)
    (h₁ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₁ = true)
    (h₂ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true) :
    reSampC ctx.f
      (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₁ h₁) =
    reSampC ctx.f
      (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₂ h₂) := by
  subst heq; rfl

private theorem liftReE_congr (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e = c₂) :
    ctx.liftReE e =
      reSampC ctx.f
        (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₂
          (ctx.noSamp_of_eq heq
            (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt e))) :=
  ctx.liftRe_congr_aux heq _ _

private theorem liftReC_congr (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    {c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl c = c₂) :
    ctx.liftReC c =
      reSampC ctx.f
        (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₂
          (ctx.noSamp_of_eq heq
            (noSamp_liftC_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt
              ctx.hbad c))) :=
  ctx.liftRe_congr_aux heq _ _

theorem liftReE_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (hq : qFree ctx.tbl e = true) :
    ctx.liftReE e = .ret e :=
  ctx.liftReE_congr e (liftE_of_qFree_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e hq)

theorem liftReE_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ctx.liftReE (e.renameM ξ) = (ctx.liftReE e).renameM ξ := by
  have h1 := liftE_renameM_eq (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e ξ
  exact (ctx.liftReE_congr (e.renameM ξ) h1).trans
    ((congrArg (reSampC ctx.f) (dropSamplePtC_renameM_eq
      (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) _
      (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt e)
      ξ _)).trans (reSampC_renameM_eq ctx.f _ ξ))

theorem liftReC_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ctx.liftReC (c.renameM ξ) = (ctx.liftReC c).renameM ξ := by
  have h1 := liftC_renameM_eq (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl c ξ
  exact (ctx.liftReC_congr (c.renameM ξ) h1).trans
    ((congrArg (reSampC ctx.f) (dropSamplePtC_renameM_eq
      (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) _
      (noSamp_liftC_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt ctx.hbad c)
      ξ _)).trans (reSampC_renameM_eq ctx.f _ ξ))

theorem liftReC_ite_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (c d : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    (hq : qFree ctx.tbl b = true) :
    ctx.liftReC (.ite b c d) = .ite b (ctx.liftReC c) (ctx.liftReC d) :=
  ctx.liftReC_congr (.ite b c d) (ite_true_eq hq _ _)

theorem liftReC_caseOpt_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    (n : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    (s : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: Γ) t)
    (hq : qFree ctx.tbl e = true) :
    ctx.liftReC (.caseOpt e n s) = .caseOpt e (ctx.liftReC n) (ctx.liftReC s) :=
  ctx.liftReC_congr (.caseOpt e n s) (ite_true_eq hq _ _)

theorem liftReC_caseSum_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.sum a b))
    (l : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: Γ) t)
    (r : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (b :: Γ) t)
    (hq : qFree ctx.tbl e = true) :
    ctx.liftReC (.caseSum e l r) = .caseSum e (ctx.liftReC l) (ctx.liftReC r) :=
  ctx.liftReC_congr (.caseSum e l r) (ite_true_eq hq _ _)

theorem liftReC_iter_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (N : ℕ) (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (body : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (t :: Γ) t)
    (hq : qFree ctx.tbl e = true) :
    ctx.liftReC (.iter N e body) = .iter N e (ctx.liftReC body) :=
  ctx.liftReC_congr (.iter N e body) (ite_true_eq hq _ _)

theorem liftReC_findM_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (N : ℕ) (l : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list a))
    (body : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: Γ) .bool)
    (hq : qFree ctx.tbl l = true) :
    ctx.liftReC (.findM N l body) = .findM N l (ctx.liftReC body) :=
  ctx.liftReC_congr (.findM N l body) (ite_true_eq hq _ _)

theorem liftReC_anyM_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (N : ℕ) (l : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list a))
    (body : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: Γ) .bool)
    (hq : qFree ctx.tbl l = true) :
    ctx.liftReC (.anyM N l body) = .anyM N l (ctx.liftReC body) :=
  ctx.liftReC_congr (.anyM N l body) (ite_true_eq hq _ _)

theorem liftReC_foldM_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (N : ℕ) (l : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list a))
    (z : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ u)
    (fn : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: u :: Γ) u)
    (hql : qFree ctx.tbl l = true) (hqz : qFree ctx.tbl z = true) :
    ctx.liftReC (.foldM N l z fn) = .foldM N l z (ctx.liftReC fn) :=
  (ctx.liftReC_congr (.foldM N l z fn)
    (c₂ := .foldM N l z (liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl fn))
    (by dsimp only [liftC]; rw [hql, hqz]; rfl)).trans rfl

private theorem foldrAll_of_forall {α β : Type} (f : α → β → β) {Q : α → β → Prop}
    (hQ : ∀ x acc, Q x acc) : ∀ (xs : List α) (z : β),
      Computational.Proofs.ReductionDsl.CostAlg.IoWork.foldrAll f Q xs z
  | [], _ => trivial
  | x :: xs, z => ⟨hQ x (xs.foldr f z), foldrAll_of_forall f hQ xs z⟩

/-- Compositional `SessOK` for `ctx.liftReE (.letE a b)` regardless of whether `a` or `b`
contains tabled operations! -/
theorem ok_letE {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
    (eb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (a :: Γ) u)
    {Qa : Env Γ → a.denote → Prop} {Qu : Env Γ → u.denote → Prop} {Ba Bb : ℕ}
    (ha : ctx.OK P (.ret ea) Qa Ba)
    (hb : ctx.OK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (.ret eb)
      (fun ρ' y => Qu (envTl ρ') y) Bb) :
    ctx.OK P (.ret (.letE ea eb)) Qu (Ba + Bb) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.letE ea eb)) Qu (Ba + Bb)
  by_cases hq : qFree ctx.tbl (.letE ea eb) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hq
    rw [ctx.liftReE_of_qFree (.letE ea eb) hq]
    have ha' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ea) Qa Ba := by
      simpa only [OK, liftReC_ret, ctx.liftReE_of_qFree ea hqa] using ha
    have hb' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W
        (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (.ret eb)
        (fun ρ' y => Qu (envTl ρ') y) Bb := by
      simpa only [OK, liftReC_ret, ctx.liftReE_of_qFree eb hqb] using hb
    exact SessOK.ret ctx.A ctx.W
      (fun ρ hp hρ => by
        have hfa := ha'.fits ρ hp hρ
        have hva := exprFitsW_val w (aEnc ℓ Pt) ea ρ hρ hfa
        have hqa_v := ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp])
        exact ⟨hfa, hb'.fits (.cons (ea.eval ρ) ρ) ⟨hp, hqa_v⟩ ⟨hva, hρ⟩⟩)
      (fun ρ hp hρ => by
        have hfa := ha'.fits ρ hp hρ
        have hva := exprFitsW_val w (aEnc ℓ Pt) ea ρ hρ hfa
        have hqa_v := ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp])
        exact hb'.post (.cons (ea.eval ρ) ρ) ⟨hp, hqa_v⟩ ⟨hva, hρ⟩
          (eb.eval (.cons (ea.eval ρ) ρ)) (by simp [wireEval, gsupp]))
      (fun ρ hp hρ => by
        have hfa := ha'.fits ρ hp hρ
        have hva := exprFitsW_val w (aEnc ℓ Pt) ea ρ hρ hfa
        have hqa_v := ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp])
        exact Nat.add_le_add (ha'.dyn ρ hp hρ)
          (hb'.dyn (.cons (ea.eval ρ) ρ) ⟨hp, hqa_v⟩ ⟨hva, hρ⟩))
  · simp only [Bool.not_eq_true] at hq
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.letE ea eb) =
        .bind (liftE _ _ _ _ ea) (liftE _ _ _ _ eb) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
    have hle : ctx.liftReE (.letE ea eb) = .bind (ctx.liftReE ea) (ctx.liftReE eb) :=
      ctx.liftReE_congr (.letE ea eb) hl
    rw [hle]
    exact SessOK.bind ha hb

/-- Compositional `SessOK` for `ctx.liftReE (.pair ea eb)` regardless of `qFree`! -/
theorem ok_pairE {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
    (eb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ b)
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Ba Bb : ℕ}
    (ha : ctx.OK P (.ret ea) Qa Ba)
    (hb : ctx.OK P (.ret eb) Qb Bb) :
    ctx.OK P (.ret (.pair ea eb)) (fun ρ p => Qa ρ p.1 ∧ Qb ρ p.2) (Ba + Bb) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.pair ea eb)) _ (Ba + Bb)
  by_cases hq : qFree ctx.tbl (.pair ea eb) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hq
    rw [ctx.liftReE_of_qFree (.pair ea eb) hq]
    have ha' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ea) Qa Ba := by
      simpa only [OK, liftReC_ret, ctx.liftReE_of_qFree ea hqa] using ha
    have hb' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret eb) Qb Bb := by
      simpa only [OK, liftReC_ret, ctx.liftReE_of_qFree eb hqb] using hb
    exact SessOK.ret ctx.A ctx.W
      (fun ρ hp hρ => ⟨ha'.fits ρ hp hρ, hb'.fits ρ hp hρ⟩)
      (fun ρ hp hρ =>
        ⟨ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp]),
         hb'.post ρ hp hρ (eb.eval ρ) (by simp [wireEval, gsupp])⟩)
      (fun ρ hp hρ => Nat.add_le_add (ha'.dyn ρ hp hρ) (hb'.dyn ρ hp hρ))
  · simp only [Bool.not_eq_true] at hq
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (a :: Γ) u := fun ⦃_⦄ v => .succ v
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.pair ea eb) =
        .bind (liftE _ _ _ _ ea)
          (.bind ((liftE _ _ _ _ eb).renameM ξ_wk)
            (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl
    have hno_eb_wk : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
        isSamplePt ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl eb).renameM ξ_wk) =
        true :=
      (noSamp_renameM_eq (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
        isSamplePt (liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl eb) ξ_wk).trans
        (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt eb)
    have h1 : ctx.liftReE (.pair ea eb) =
        .bind (ctx.liftReE ea)
          (.bind (reSampC ctx.f (dropSamplePtC
            (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
            ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl eb).renameM ξ_wk) hno_eb_wk))
            (.ret (.pair (.var (.succ .zero)) (.var .zero)))) :=
      ctx.liftReE_congr (.pair ea eb) hl
    have hwk : reSampC ctx.f (dropSamplePtC
        (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
        ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl eb).renameM ξ_wk) hno_eb_wk) =
        (ctx.liftReE eb).renameM ξ_wk :=
      (congrArg (reSampC ctx.f) (dropSamplePtC_renameM_eq
        (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
        (liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl eb)
        (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt eb)
        ξ_wk hno_eb_wk)).trans (reSampC_renameM_eq ctx.f _ ξ_wk)
    rw [h1, hwk]
    refine (SessOK.bind ha (SessOK.bind
      (SessOK.renameM (Q' := fun ρ' y => Qb (envTl ρ') y) ξ_wk hb
        fun ρ' ⟨hp, _⟩ hρ' => by
          rcases ρ' with _ | ⟨va, ρ⟩
          exact ⟨ρ, hp, hρ'.2, (fun _ _ => rfl), fun _ hqb => hqb⟩)
      (SessOK.ret ctx.A ctx.W (e := .pair (.var (.succ .zero)) (.var .zero)) (B := 0)
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ'' ⟨⟨_, hqa⟩, hqb⟩ _ => by
          rcases ρ'' with _ | ⟨vb, _ | ⟨va, ρ0⟩⟩
          exact ⟨hqa, hqb⟩)
        (fun _ _ _ => le_rfl)))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Compositional `SessOK` for `ctx.liftReE (.some ea)` regardless of `qFree`! -/
theorem ok_someE {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
    {Qa : Env Γ → a.denote → Prop} {Ba : ℕ}
    (ha : ctx.OK P (.ret ea) Qa Ba) :
    ctx.OK P (.ret (.some ea)) (fun ρ opt => ∃ v, opt = some v ∧ Qa ρ v) Ba := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.some ea)) _ Ba
  by_cases hq : qFree ctx.tbl (.some ea) = true
  · rw [ctx.liftReE_of_qFree (.some ea) hq]
    have ha' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ea) Qa Ba := by
      simpa only [OK, liftReC_ret, ctx.liftReE_of_qFree ea hq] using ha
    exact SessOK.ret ctx.A ctx.W
      (fun ρ hp hρ => ha'.fits ρ hp hρ)
      (fun ρ hp hρ => ⟨ea.eval ρ, rfl, ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp])⟩)
      (fun ρ hp hρ => ha'.dyn ρ hp hρ)
  · simp only [Bool.not_eq_true] at hq
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.some ea) =
        .bind (liftE _ _ _ _ ea) (.ret (.some (.var .zero))) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
    have hle : ctx.liftReE (.some ea) = .bind (ctx.liftReE ea) (.ret (.some (.var .zero))) :=
      ctx.liftReE_congr (.some ea) hl
    rw [hle]
    exact (SessOK.bind ha (SessOK.ret ctx.A ctx.W (e := .some (.var .zero)) (B := 0)
      (fun _ _ _ => trivial)
      (fun ρ' ⟨_, hqa⟩ _ => by cases ρ'; exact ⟨_, rfl, hqa⟩)
      (fun _ _ _ => le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem postE_ret_ok {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    (A : AnsPred I) (W : SiteD O I) {raw cod dom : Ty S} {Γ : List (Ty S)}
    {PPrev : Env (dom :: Γ) → Prop}
    (Q : Env Γ → cod.denote → Prop)
    (e : Expr O (raw :: dom :: Γ) cod)
    (hraw : raw = cod)
    (he : e = hraw ▸ .var .zero) :
    SessOK w enc A W
      (fun ρ'' => PPrev (envTl ρ'') ∧ Q (envTl (envTl ρ'')) (hraw ▸ envHd ρ''))
      (.ret e)
      (fun ρ'' z => Q (envTl (envTl ρ'')) z) 0 := by
  cases hraw
  subst he
  exact SessOK.ret A W (fun _ _ _ => trivial)
    (fun ρ'' ⟨_, hq⟩ _ => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hq)
    (fun _ _ _ => le_rfl)

private theorem dite_true_eq {α : Sort _} {b : Bool} (hb : b = true)
    (t : (b = true) → α) (f : ¬(b = true) → α) :
    (if h : b = true then t h else f h) = t hb := by
  subst hb; rfl

private theorem dite_false_eq {α : Sort _} {b : Bool} (hb : b = false)
    (t : (b = true) → α) (f : ¬(b = true) → α) :
    (if h : b = true then t h else f h) = f (by rw [hb]; exact Bool.noConfusion) := by
  subst hb; rfl

/-- Compositional `SessOK` for any tabled non-`.ptEq` operator node `ctx.liftReE (.op o ea)`,
delivering BOTH `ValFitsW` (via `SessOK.valFitsW`) AND the tight encoded-answer bit-length bound
`(layEnc (aEnc ℓ Pt) (sLayPt ...) y).length ≤ spkOpCapTight ℓ so`! -/
theorem ok_op {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) (so : SessOp)
    (hne : o ≠ .inl (.inl (.inr .ptEq)))
    (hso : spkSessOpOf o = some so)
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o))
    {Qa : Env Γ → ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).denote → Prop}
    {Q : Env Γ → ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o).denote → Prop}
    {Ba Bq : ℕ}
    (ha : ctx.OK P (.ret ea) Qa Ba)
    (hBq : ∀ ρ x, P ρ → Qa ρ x →
      spkOpDomSlope so *
        (1 + (sessOpTagBits so).length +
          ((((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).bitCodec
            (by
              rcases o with (((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
              · exact nomatch hso
              · trivial
              · cases o <;> trivial
              · cases o <;> trivial
              · trivial
              · trivial
              · trivial
              · cases o <;> trivial)).encode x).length) +
        spkOpQConst ℓ so ≤ Bq)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      (layEnc (aEnc ℓ Pt)
        (sLayPt ℓ Pt ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o)
          (adm_noTbl _ (spkCod_adm o so hso))) y).length ≤ spkOpCapTight ℓ so →
      Q ρ y) :
    ctx.OK P (.ret (.op o ea)) Q (Ba + Bq) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.op o ea)) Q (Ba + Bq)
  have hisSome : (ctx.tbl o).isSome = true := by
    rw [ctx.tbl_isSome_nonPtEq o hne, hso]; rfl
  obtain ⟨hraw, hpost, hwq, hans⟩ := ctx.op_query_ok o so hne hso hisSome
  have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.op o ea) =
      .bind (liftE _ _ _ _ ea)
        (.bind (.query (I := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
          (Sum.inl ⟨o, hisSome⟩) (.var .zero))
          (.ret (((ctx.tbl o).get hisSome).postE _))) := by
    dsimp only [liftE]; simp only [hisSome, ↓reduceDIte]
  have hle : ctx.liftReE (.op o ea) =
      .bind (ctx.liftReE ea)
        (.bind (.query (I := ctx.J_rs) (Sum.inl ⟨o, hisSome⟩) (.var .zero))
          (.ret (((ctx.tbl o).get hisSome).postE _))) :=
    ctx.liftReE_congr (.op o ea) hl
  rw [hle]
  refine SessOK.bind (Bk := Bq) ha ?_
  have hq_step : SessOK w (aEnc ℓ Pt) ctx.A ctx.W
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (.query (I := ctx.J_rs) (Sum.inl ⟨o, hisSome⟩) (.var .zero))
      (fun ρ' y => Q (envTl ρ') (hraw ▸ y)) (0 + Bq) :=
    SessOK.query (w := w) (enc := aEnc ℓ Pt) (I := ctx.J_rs) (A := ctx.A) (W := ctx.W)
      (Q := fun ρ' y => Q (envTl ρ') (hraw ▸ y))
      (Be := 0) (Bq := Bq) (Sum.inl ⟨o, hisSome⟩) (.var .zero)
      (fun ρ' ⟨hp, hqa⟩ _ => by
        rcases ρ' with _ | ⟨x, ρ⟩
        exact ⟨trivial, le_rfl, (hwq x).trans (hBq ρ x hp hqa)⟩)
      (fun ρ' ⟨hp, hqa⟩ _ y hy => by
        rcases ρ' with _ | ⟨x, ρ⟩
        obtain ⟨hvy, hly⟩ := hans x y hy
        exact ⟨hvy, hQ ρ x (hraw ▸ y) hp hqa hly⟩)
  have hret_step := postE_ret_ok (w := w) (enc := aEnc ℓ Pt)
    (PPrev := fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
    ctx.A ctx.W Q (((ctx.tbl o).get hisSome).postE _) hraw (hpost _)
  exact (SessOK.bind (Qb := fun ρ' z => Q (envTl ρ') z) hq_step hret_step).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem ok_draw_nonPt {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (s' : UniformSamplerTag AtomicBaseUnif) {t : Ty (atomicSig ℓ Pt)}
    (hdom : ctx.J_rs.smp.sDom s' = .unit) (ht : ctx.J_rs.smp.sTy s' = t)
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t}
    (hle : ctx.liftReC c = ht ▸ .sample (I := ctx.J_rs) s' (hdom ▸ .unit))
    (hfit : ∀ y : t.denote, ValFitsW w (aEnc ℓ Pt) t y) :
    ctx.OK P c (fun _ _ => True) 6 := by
  subst ht
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReC c) (fun _ _ => True) 6
  rw [hle]
  exact (SessOK.sample (w := w) (enc := aEnc ℓ Pt) (I := ctx.J_rs) (A := ctx.A) (W := ctx.W)
      (Γ := Γ) (P := P) (Q := fun _ _ => True) (Be := 0) (Bs := 6) s' (hdom ▸ .unit)
      (fun _ _ _ => ⟨by cases hdom; trivial, by cases hdom; exact le_rfl, ctx.ws_le s' _⟩)
      (fun _ _ _ y _ => ⟨hfit y, trivial⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `SessOK` for uniform `BitVec 256` draw (`atomicDraw256`, cost `≤ 6`). -/
theorem ok_draw256 {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    ctx.OK P (.sample (UniformSamplerTag.base AtomicUnifBase.bv256) .unit) (fun _ _ => True) 6 := by
  have hl : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl
      (.sample (Γ := Γ) (UniformSamplerTag.base AtomicUnifBase.bv256) .unit) =
      .sample (I := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) (Γ := Γ)
        (UniformSamplerTag.base AtomicUnifBase.bv256) .unit := by
    dsimp only [liftC]; exact (dite_false_eq (ctx.stbl_nonPt (.base .bv256) rfl) _ _).trans rfl
  exact ctx.ok_draw_nonPt (.base .bv256) (t := BV256) rfl rfl
    (ctx.liftReC_congr (.sample (UniformSamplerTag.base AtomicUnifBase.bv256) .unit) hl) fun y => by
      let y0 : BitVec 256 := y
      change Fits w (BitCodec.encode y0).length; rw [encode_bitVec_length]
      exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) ctx.hw64)

/-- `SessOK` for uniform `BitVec 512` draw (`atomicDraw512`, cost `≤ 6`). -/
theorem ok_draw512 {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    ctx.OK P (.sample (UniformSamplerTag.base AtomicUnifBase.bv512) .unit) (fun _ _ => True) 6 := by
  have hl : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl
      (.sample (Γ := Γ) (UniformSamplerTag.base AtomicUnifBase.bv512) .unit) =
      .sample (I := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) (Γ := Γ)
        (UniformSamplerTag.base AtomicUnifBase.bv512) .unit := by
    dsimp only [liftC]; exact (dite_false_eq (ctx.stbl_nonPt (.base .bv512) rfl) _ _).trans rfl
  exact ctx.ok_draw_nonPt (.base .bv512) (t := BV512) rfl rfl
    (ctx.liftReC_congr (.sample (UniformSamplerTag.base AtomicUnifBase.bv512) .unit) hl) fun y => by
      let y0 : BitVec 512 := y
      change Fits w (BitCodec.encode y0).length; rw [encode_bitVec_length]
      exact lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) ctx.hw64)

/-- `SessOK` for uniform `Bool` draw (`.sample .bool .unit`, cost `≤ 6`). -/
theorem ok_drawBool {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    ctx.OK P (.sample UniformSamplerTag.bool .unit) (fun _ _ => True) 6 := by
  have hl : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl
      (.sample (Γ := Γ) UniformSamplerTag.bool .unit) =
      .sample (I := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) (Γ := Γ)
        UniformSamplerTag.bool .unit := by
    dsimp only [liftC]; exact (dite_false_eq (ctx.stbl_nonPt .bool rfl) _ _).trans rfl
  exact ctx.ok_draw_nonPt .bool rfl rfl
    (ctx.liftReC_congr (.sample UniformSamplerTag.bool .unit) hl) fun _ => trivial

/-- `SessOK` for uniform `Pt` draw (`.sample (.base .pt) .unit`, lifted to `.samplePt`, cost
`≤ 524288`). -/
theorem ok_samplePt {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    ctx.OK P (.sample (UniformSamplerTag.base AtomicUnifBase.pt) .unit) (fun _ _ => True) 524288 := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P
    (ctx.liftReC (.sample (UniformSamplerTag.base AtomicUnifBase.pt) .unit))
    (fun _ _ => True) 524288
  have hst : (ctx.stbl (UniformSamplerTag.base AtomicUnifBase.pt)).isSome = true :=
    ctx.hbad (UniformSamplerTag.base AtomicUnifBase.pt) rfl
  obtain ⟨hwq, hans⟩ := ctx.samplePt_ok hst
  have hl : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl
      (.sample (Γ := Γ) (UniformSamplerTag.base AtomicUnifBase.pt) .unit) =
      .query (I := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) (Γ := Γ)
        (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, hst⟩)) .unit := by
    dsimp only [liftC]
    exact (dite_true_eq hst _ _).trans rfl
  have hle : ctx.liftReC (.sample (UniformSamplerTag.base AtomicUnifBase.pt) .unit) =
      .query (I := ctx.J_rs)
        (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, hst⟩)) .unit :=
    ctx.liftReC_congr (.sample (UniformSamplerTag.base AtomicUnifBase.pt) .unit) hl
  rw [hle]
  have h0 : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P
      (.query (I := ctx.J_rs)
        (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, hst⟩)) .unit)
      (fun _ _ => True) (0 + 524288) :=
    SessOK.query (w := w) (enc := aEnc ℓ Pt) (I := ctx.J_rs) (A := ctx.A) (W := ctx.W)
      (Γ := Γ) (P := P) (Q := fun _ _ => True) (Be := 0) (Bq := 524288)
      (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, hst⟩)) .unit
      (fun _ _ _ => ⟨trivial, le_rfl, hwq⟩)
      (fun _ _ _ y hy => ⟨hans y hy, trivial⟩)
  exact h0.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Context-renaming transfer for `ctx.OK`. -/
theorem ok_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : ctx.OK P cm Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧
        (∀ y, Q ρ y → Q' ρ' y)) :
    ctx.OK P' (cm.renameM ξ) Q' B := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P' (ctx.liftReC (cm.renameM ξ)) Q' B
  rw [ctx.liftReC_renameM cm ξ]
  exact SessOK.renameM ξ h hpull

/-- 1-argument `wk1Comp` transfer for `ctx.OK`: lifts any `ctx.OK` on `[a]` to `a :: Γ`. -/
theorem ok_wk1Comp {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : a.denote → Prop} {P' : Env (a :: Γ) → Prop}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) [a] b)
    {Q : a.denote → b.denote → Prop} {Q' : Env (a :: Γ) → b.denote → Prop} {B : ℕ}
    (h : ctx.OK (fun ρ₀ => P (ρ₀.get .zero)) cm (fun ρ₀ y => Q (ρ₀.get .zero) y) B)
    (hP : ∀ ρ', P' ρ' → P (envHd ρ'))
    (hQ : ∀ ρ' y, P' ρ' → Q (envHd ρ') y → Q' ρ' y) :
    ctx.OK P'
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp (Γ := Γ) cm)
      Q' B := by
  rw [wk1Comp_eq_renameM]
  exact ctx.ok_renameM _ h fun ρ' hp' hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨.cons x .nil, hP (.cons x ρ) hp', ⟨hρ'.1, trivial⟩,
      (fun ⦃_⦄ v => by rcases v with _ | w; rfl; exact nomatch w),
      fun y hy => hQ (.cons x ρ) y hp' hy⟩

end SpkLiftCtx

private theorem flatTimeConst_dom_le_512 {ℓ : ℕ} {Pt : Type} (so : SessOp)
    (hflat : spqrOpFlat (match so with | .spqr o => o | _ => .spqrChainNextKey) = true) :
    flatTimeConst (sessDomTy ℓ Pt so) [] ≤ 512 := by
  rcases so with o | o | o | _ | _ | o | _
  · cases o <;> (dsimp only [sessDomTy, ReductionDsl.AtomicSymOp.dom, flatTimeConst]; decide)
  · cases o <;> (dsimp only [sessDomTy, ReductionDsl.AtomicGroupOp.dom, flatTimeConst]; decide)
  · cases o <;> first | exact absurd rfl hflat |
      (dsimp only [sessDomTy, ReductionDsl.AtomicSpqrKemOp.dom, flatTimeConst]; decide)
  · dsimp only [sessDomTy, flatTimeConst]; decide
  · dsimp only [sessDomTy, flatTimeConst]; decide
  · cases o <;> (dsimp only [sessDomTy, flatTimeConst]; decide)
  · dsimp only [sessDomTy, flatTimeConst]; decide

private theorem ndesTD_cod_le_spkOpQConst {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw192 : w ≤ 192)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) (so : SessOp)
    (hso : spkSessOpOf o = some so) (ftc : ℕ) (hftc : ftc ≤ 32768) :
    20 + ftc + spkOpCapTight ℓ so + 4 +
      ndesTD (sLayPt ℓ Pt ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o)
        (adm_noTbl _ (spkCod_adm o so hso))) w (spkOpCapTight ℓ so) + 18 ≤
      spkOpQConst ℓ so := by
  rcases o with (((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
  · exact nomatch hso
  all_goals injection hso with h'; subst h'
  all_goals try cases o
  all_goals
    dsimp only [atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps,
      ReductionDsl.atomicPtEncOps, ReductionDsl.atomicSymOps, ReductionDsl.atomicGroupOps,
      ReductionDsl.atomicPtDecOps, ReductionDsl.atomicCurveCheckOps, ReductionDsl.atomicSpqrKemOps,
      Ops.sum, Sum.elim, ReductionDsl.AtomicSymOp.cod, ReductionDsl.AtomicGroupOp.cod,
      ReductionDsl.AtomicSpqrKemOp.cod, PK, PtT, ReductionDsl.BV128, BV256, B, ReductionDsl.PlainT,
      U32, ReductionDsl.U64, ReductionDsl.spqrParamsT, ReductionDsl.spqrPrevEntryT,
      ReductionDsl.spqrDirT, ReductionDsl.spqrEpochLinkT, ReductionDsl.spqrChainT,
      spkOpCapTight, spkOpQConst, ndesTD, layK, sLayPt, aFramePt, Option.getD,
      Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size]
    omega

private theorem sessDomSer_time_bits {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (pre : List Bool) (so : SessOp)
    (ho : Computational.Proofs.WordRAM.Native.SessQuerySer.sessOpFlat so = true)
    (x : (sessDomTy ℓ Pt so).denote) :
    (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer (ℓ := ℓ) (Pt := Pt)
        w regQ_ge13 pre so ho).bits x =
      pre ++ BitCodec.encode
        (⟨so, Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomIn ℓ Pt so x⟩ :
          SessPrimQuery ℓ Pt) ∧
    ((Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer (ℓ := ℓ) (Pt := Pt)
        w regQ_ge13 pre so ho).bits x).length =
      pre.length + (sessOpTagBits so).length +
        (((sessDomTy ℓ Pt so).bitCodec (sessDom_noTbl so)).encode x).length ∧
    (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer (ℓ := ℓ) (Pt := Pt)
        w regQ_ge13 pre so ho).time x ≤
      48 * ((Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer (ℓ := ℓ) (Pt := Pt)
          w regQ_ge13 pre so ho).bits x).length +
        flatTimeConst (sessDomTy ℓ Pt so) [] := by
  refine ⟨Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer_bits w regQ_ge13 pre so ho x,
    ?_,
    Computational.Proofs.WordRAM.Native.SessQuerySer.prefixedFlatSer_time_le regQ_ge13
      (pre ++ sessOpTagBits so) (sessDomTy ℓ Pt so)
      (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDom_tyFlat so ho) x⟩
  dsimp only [Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer]
  rw [Computational.Proofs.WordRAM.Native.SessQuerySer.prefixedFlatSer_bits,
    List.length_append, List.length_append]

private theorem samplePt_tag_len : (sessOpTagBits .samplePt).length ≤ 10 := by
  change (BitCodec.encode (6 : Nat)).length ≤ 10
  have h := encode_nat_length_le 6
  have hb : bits 6 = 3 := by decide
  omega

private theorem mkSpkSamplePtTime {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιT : Type} {T : OracleSpec ιT} [BitCodec T.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + T)} (Bw : WireBij T I) (hw0 : 0 < w) (hw192 : w ≤ 192)
    (pfx : List Bool) (hpfx : pfx.length ≤ 1)
    (g : I.Tag) (hcod : I.cod g = PtT) (hcodNT : (I.cod g).NoTbl)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom g) []) (x : (I.dom g).denote)
    (hblen : (S0.bits x).length = pfx.length + (sessOpTagBits .samplePt).length)
    (ht : S0.time x ≤ 48 * (S0.bits x).length)
    (hqlen : (BitCodec.encode (Bw.toQ g x)).length = (S0.bits x).length) :
    (mkCapTagEntry Bw w hw0 (g := g) 2048 S0 hcodNT).2.2.2 x + 6 ≤ 524288 := by
  have htag := samplePt_tag_len
  have hK : layK (sLayPt ℓ Pt (I.cod g) hcodNT) = 147 := by
    revert hcodNT; rw [hcod]; intro _; rfl
  dsimp only [mkCapTagEntry, ndesTD] at ⊢; rw [hK]; omega

private theorem mkSpkOpQueryTime {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιT : Type} {T : OracleSpec ιT} [BitCodec T.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw192 : w ≤ 192) {I : Iface (atomicSig ℓ Pt) (unifSpec + T)} (Bw : WireBij T I)
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (so : SessOp) (hso : spkSessOpOf o = some so)
    (g : I.Tag) (hcodEq : I.cod g = (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o)
    (hcodNT : (I.cod g).NoTbl)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom g) [])
    (x : (I.dom g).denote) (domLen ftc : ℕ)
    (hftc : ftc ≤ 32768)
    (hblen : (S0.bits x).length ≤ domLen)
    (ht : 2 * S0.time x ≤ (spkOpDomSlope so - 1) * (S0.bits x).length + ftc)
    (hqlen : (BitCodec.encode (Bw.toQ g x)).length = (S0.bits x).length)
    (hslope : 1 ≤ spkOpDomSlope so) :
    (mkCapTagEntry Bw w hw0 (g := g) (spkOpCapTight ℓ so) S0 hcodNT).2.2.2 x + 6 ≤
      spkOpDomSlope so * domLen + spkOpQConst ℓ so := by
  have hc := ndesTD_cod_le_spkOpQConst (ℓ := ℓ) hw192 (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) o so hso ftc hftc
  have hcodB : ndesTD (sLayPt ℓ Pt (I.cod g) hcodNT) w (spkOpCapTight ℓ so) =
      ndesTD (sLayPt ℓ Pt ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o)
        (adm_noTbl _ (spkCod_adm o so hso))) w (spkOpCapTight ℓ so) := by
    revert hcodNT; rw [hcodEq]; intro _; rfl
  have hmul : spkOpDomSlope so * (S0.bits x).length ≤ spkOpDomSlope so * domLen :=
    Nat.mul_le_mul_left _ hblen
  have hsplit : (spkOpDomSlope so - 1) * (S0.bits x).length + (S0.bits x).length =
      spkOpDomSlope so * (S0.bits x).length := by
    have : spkOpDomSlope so - 1 + 1 = spkOpDomSlope so := Nat.sub_add_cancel hslope
    rw [← Nat.add_one_mul, this]
  dsimp only [mkCapTagEntry] at ⊢; rw [hcodB]; omega

private theorem spkFlatOp_time_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιT : Type} {T : OracleSpec ιT} [BitCodec T.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw192 : w ≤ 192) {I : Iface (atomicSig ℓ Pt) (unifSpec + T)} (Bw : WireBij T I)
    (pfx : List Bool) (hpfx : pfx.length ≤ 1)
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (so : SessOp) (hso : spkSessOpOf o = some so)
    (hflat : Computational.Proofs.WordRAM.Native.SessQuerySer.sessOpFlat so = true)
    (g : I.Tag) (hcodEq : I.cod g = (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o)
    (hcodNT : (I.cod g).NoTbl)
    (hslope : spkOpDomSlope so = 97)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom g) [])
    (x : (I.dom g).denote) (x' : (sessDomTy ℓ Pt so).denote) (domLen : ℕ)
    (hdomB : 1 + (sessOpTagBits so).length +
      (((sessDomTy ℓ Pt so).bitCodec (sessDom_noTbl so)).encode x').length = domLen)
    (hSbits : (S0.bits x).length =
      ((Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx so hflat).bits x').length)
    (hStime : S0.time x =
      (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx so hflat).time x')
    (hqlen : (BitCodec.encode (Bw.toQ g x)).length = (S0.bits x).length) :
    (mkCapTagEntry Bw w hw0 (g := g) (spkOpCapTight ℓ so) S0 hcodNT).2.2.2 x + 6 ≤
      spkOpDomSlope so * domLen + spkOpQConst ℓ so := by
  obtain ⟨_, hblen, ht⟩ := sessDomSer_time_bits (ℓ := ℓ) (w := w) (Pt := Pt) pfx so hflat x'
  have hftc0 := flatTimeConst_dom_le_512 (ℓ := ℓ) (Pt := Pt) so (by cases so <;> exact hflat)
  exact mkSpkOpQueryTime hw0 hw192 Bw o so hso g hcodEq hcodNT S0 x domLen
    (2 * flatTimeConst (sessDomTy ℓ Pt so) []) (by omega)
    (by rw [hSbits, hblen]; omega)
    (by rw [hStime, hSbits, hslope]; omega) hqlen (by omega)

theorem samplePtDomSer_props {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (pfx : List Bool) :
    (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx).bits () =
      pfx ++ BitCodec.encode (⟨.samplePt, ()⟩ : SessPrimQuery ℓ Pt) ∧
    ((samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx).bits ()).length =
      pfx.length + (sessOpTagBits .samplePt).length ∧
    (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx).time () ≤
      48 * ((samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx).bits ()).length := by
  obtain ⟨hb, hblen, ht⟩ := sessDomSer_time_bits (ℓ := ℓ) (w := w) (Pt := Pt) pfx .samplePt rfl ()
  have hu : (BitCodec.encode ()).length = 0 := encode_unit_length ()
  refine ⟨hb, ?_, by dsimp only [samplePtDomSer]; exact ht.trans (by dsimp only [flatTimeConst, sessDomTy]; omega)⟩
  change ((Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx .samplePt rfl).bits ()).length = _
  rw [hblen]; change pfx.length + (sessOpTagBits .samplePt).length + (BitCodec.encode ()).length = _; omega

theorem spkLiftCtx_samplePt_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιT : Type} {T : OracleSpec ιT} [BitCodec T.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + T)} (Bw : WireBij T I)
    (hw0 : 0 < w) (hw192 : w ≤ 192) (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (pfx : List Bool) (hpfx : pfx.length ≤ 1)
    (g : I.Tag) (hcod : I.cod g = PtT)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom g) []) (x : (I.dom g).denote)
    {wq : ℕ} {A : Pt → Prop}
    (hW : wq = (mkCapTagEntry Bw w hw0 (g := g) 2048 S0 (by rw [hcod]; trivial)).2.2.2 x + 6)
    (hSbits : S0.bits x = pfx ++ BitCodec.encode (⟨.samplePt, ()⟩ : SessPrimQuery ℓ Pt))
    (hSblen : (S0.bits x).length = pfx.length + (sessOpTagBits .samplePt).length)
    (hStime : S0.time x ≤ 48 * (S0.bits x).length)
    (hB : BitCodec.encode (Bw.toQ g x) = pfx ++ BitCodec.encode (⟨.samplePt, ()⟩ : SessPrimQuery ℓ Pt))
    (hA : ∀ y : Pt, A y → (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt PtT trivial) y).length ≤ 2048) :
    wq ≤ 524288 ∧ ∀ y : Pt, A y → ValFitsW w (aEnc ℓ Pt) PtT y := by
  rw [hW]
  exact ⟨mkSpkSamplePtTime Bw hw0 hw192 pfx hpfx g hcod (by rw [hcod]; trivial) S0 x
    hSblen hStime (congrArg List.length (hB.trans hSbits.symm)),
    fun y hy => valFitsW_of_layNoNatTag (sLayPt ℓ Pt PtT trivial) rfl y
      (fits_mono ((hA y hy).trans (by omega)) hCapFit)⟩

private theorem valFitsW_of_ty_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {r₁ r₂ : Ty (atomicSig ℓ Pt)} (h : r₁ = r₂) (y : r₁.denote)
    (hv : ValFitsW w (aEnc ℓ Pt) r₂ (h ▸ y)) : ValFitsW w (aEnc ℓ Pt) r₁ y := by
  subst h; exact hv

theorem spkLiftCtx_op_query_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ι₀ ι₁ : Type} {T₀ : OracleSpec ι₀} {T₁ : OracleSpec ι₁}
    [BitCodec T₁.Domain] {I₀ : Iface (atomicSig ℓ Pt) T₀} {Emb : TEmbed T₀ (unifSpec + T₁)}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (unifSpec + T₁)}
    {stbl : SampQTbl I₀ (unifSpec + T₁)}
    (Bw : WireBij T₁ (withBaseSmp (withOpQ I₀ Emb tbl stbl)))
    (hw0 : 0 < w) (hw192 : w ≤ 192) (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (pfx : List Bool) (hpfx : pfx.length ≤ 1)
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) (so : SessOp)
    (hso : spkSessOpOf o = some so) (h : (tbl o).isSome = true)
    (hdomNT : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).NoTbl)
    (hraw : ((tbl o).get h).raw = (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o)
    (hpost : ∀ Γ, ((tbl o).get h).postE Γ = hraw ▸ .var .zero)
    {wq : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).denote → ℕ}
    {A : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).denote →
      ((tbl o).get h).raw.denote → Prop}
    (hflatX : ∀ (hf : Computational.Proofs.WordRAM.Native.SessQuerySer.sessOpFlat so = true) x,
      ∃ (S0 : NSerI w (aEnc ℓ Pt) regQ ((withBaseSmp (withOpQ I₀ Emb tbl stbl)).dom (.inl ⟨o, h⟩)) [])
        (x' : (sessDomTy ℓ Pt so).denote),
        wq x = (mkCapTagEntry Bw w hw0 (g := .inl ⟨o, h⟩) (spkOpCapTight ℓ so) S0
          (by change ((tbl o).get h).raw.NoTbl; rw [hraw]; exact adm_noTbl _ (spkCod_adm o so hso))).2.2.2 x + 6 ∧
        (((sessDomTy ℓ Pt so).bitCodec (sessDom_noTbl so)).encode x').length =
          ((((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).bitCodec hdomNT).encode x).length ∧
        (S0.bits x).length = ((Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx so hf).bits x').length ∧
        S0.time x = (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx so hf).time x' ∧
        (BitCodec.encode (Bw.toQ (.inl ⟨o, h⟩) x)).length = (S0.bits x).length)
    (haddX : ∀ (ho : o = .inr .spqrChainAddEpoch) x,
      let Sadd : NSerI w (aEnc ℓ Pt) regQ ((withBaseSmp (withOpQ I₀ Emb tbl stbl)).dom (.inl ⟨o, h⟩)) [] :=
        by subst ho; exact spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx
      wq x = (mkCapTagEntry Bw w hw0 (g := .inl ⟨o, h⟩) (spkOpCapTight ℓ so) Sadd
        (by change ((tbl o).get h).raw.NoTbl; rw [hraw]; exact adm_noTbl _ (spkCod_adm o so hso))).2.2.2 x + 6 ∧
      BitCodec.encode (Bw.toQ (.inl ⟨o, h⟩) x) = Sadd.bits x)
    (hA : ∀ x y, A x y → (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o)
      (adm_noTbl _ (spkCod_adm o so hso))) (hraw ▸ y)).length ≤ spkOpCapTight ℓ so)
    (hcapLe : spkOpCapTight ℓ so ≤ 64 * ℓ + 2 ^ 26) :
    ∃ (hraw' : ((tbl o).get h).raw = (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o),
      (∀ Γ, ((tbl o).get h).postE Γ = hraw' ▸ .var .zero) ∧
      (∀ x, wq x ≤ spkOpDomSlope so * (1 + (sessOpTagBits so).length +
        ((((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).bitCodec hdomNT).encode x).length) + spkOpQConst ℓ so) ∧
      (∀ x y, A x y → ValFitsW w (aEnc ℓ Pt) ((tbl o).get h).raw y ∧
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o)
          (adm_noTbl _ (spkCod_adm o so hso))) (hraw' ▸ y)).length ≤ spkOpCapTight ℓ so) := by
  refine ⟨hraw, hpost, fun x => ?_, fun x y hy => ?_⟩
  · by_cases hf : Computational.Proofs.WordRAM.Native.SessQuerySer.sessOpFlat so = true
    · obtain ⟨S0, x', hwx, hdomEq, hSbits, hStime, hqlen⟩ := hflatX hf x
      rw [hwx]
      have hslope : spkOpDomSlope so = 97 := by
        rcases so with _ | _ | o' | _ | _ | _ | _ <;> try rfl
        cases o' <;> first | exact Bool.noConfusion hf | rfl
      exact spkFlatOp_time_ok hw0 hw192 Bw pfx hpfx o so hso hf (.inl ⟨o, h⟩) hraw
        (by change ((tbl o).get h).raw.NoTbl; rw [hraw]; exact adm_noTbl _ (spkCod_adm o so hso))
        hslope S0 x x' _ (by rw [hdomEq]) hSbits hStime hqlen
    · have ⟨ho, hso'⟩ : o = .inr .spqrChainAddEpoch ∧ so = .spqr .spqrChainAddEpoch := by
        rcases o with (((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
        · exact nomatch hso
        · injection hso with h'; subst h'; exact absurd rfl hf
        · injection hso with h'; subst h'; exact absurd rfl hf
        · injection hso with h'; subst h'; exact absurd rfl hf
        · injection hso with h'; subst h'; exact absurd rfl hf
        · injection hso with h'; subst h'; exact absurd rfl hf
        · injection hso with h'; subst h'; exact absurd rfl hf
        · injection hso with h'; subst h'; cases o <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl hf
      obtain ⟨hwx, hbq⟩ := haddX ho x
      subst ho; subst hso'; rw [hwx]
      have ht := spqrChainAddEpochDomSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx x
      have hb := spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx x
      let x' : (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).denote := x
      exact mkSpkOpQueryTime (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        hw0 hw192 Bw (.inr .spqrChainAddEpoch) (.spqr .spqrChainAddEpoch) rfl (.inl ⟨.inr .spqrChainAddEpoch, h⟩)
        hraw (by change ((tbl _).get h).raw.NoTbl; rw [hraw]; exact adm_noTbl _ (spkCod_adm _ _ rfl)) _ x _ 32768 le_rfl
        (by rw [hb, List.length_append]
            change pfx.length + (BitCodec.encode (SessOp.spqr .spqrChainAddEpoch) ++ BitCodec.encode (sessDomIn ℓ Pt (.spqr .spqrChainAddEpoch) x')).length ≤ _
            rw [List.length_append, ← sessDom_bitCodec (.spqr .spqrChainAddEpoch) (sessDom_noTbl (.spqr .spqrChainAddEpoch)) x']
            change pfx.length + ((sessOpTagBits (.spqr .spqrChainAddEpoch)).length +
              ((((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom (.inr .spqrChainAddEpoch)).bitCodec hdomNT).encode x).length) ≤ _
            omega)
        (by dsimp only [spkOpDomSlope]; omega) (congrArg List.length hbq) (by decide)
  · have hly := hA x y hy
    have hno : layNoNatTag (sLayPt ℓ Pt ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o)
        (adm_noTbl _ (spkCod_adm o so hso))) = true := by
      rcases o with (((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
      · exact nomatch hso
      · rfl
      · exact (layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl)
      · exact (layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl)
      · rfl
      · rfl
      · rfl
      · exact (layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl)
    refine ⟨valFitsW_of_ty_eq hraw y (valFitsW_of_layNoNatTag _ hno (hraw ▸ y) (fits_mono (hly.trans hcapLe) hCapFit)), hly⟩

private theorem symOpDomSer_eq_sessDomSer {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (pfx : List Bool) (o : ReductionDsl.AtomicSymOp)
    (hdomNT : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom
      (.inl (.inl (.inl (.inr (.inr o)))))).NoTbl)
    (hf : Computational.Proofs.WordRAM.Native.SessQuerySer.sessOpFlat (.sym o) = true)
    (x : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom
      (.inl (.inl (.inl (.inr (.inr o)))))).denote) :
    ∃ x' : (sessDomTy ℓ Pt (.sym o)).denote,
      (((sessDomTy ℓ Pt (.sym o)).bitCodec (sessDom_noTbl (.sym o))).encode x').length =
        ((((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom
          (.inl (.inl (.inl (.inr (.inr o)))))).bitCodec hdomNT).encode x).length ∧
      ((symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx o).bits x).length =
        ((Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer
          (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx (.sym o) hf).bits x').length ∧
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx o).time x =
        (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer
          (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx (.sym o) hf).time x' := by
  cases o <;> exact ⟨x, rfl, rfl, rfl⟩

private theorem grpOpDomSer_eq_sessDomSer {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (pfx : List Bool) (o : ReductionDsl.AtomicGroupOp)
    (hdomNT : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom
      (.inl (.inl (.inr o)))).NoTbl)
    (hf : Computational.Proofs.WordRAM.Native.SessQuerySer.sessOpFlat (.grp o) = true)
    (x : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom
      (.inl (.inl (.inr o)))).denote) :
    ∃ x' : (sessDomTy ℓ Pt (.grp o)).denote,
      (((sessDomTy ℓ Pt (.grp o)).bitCodec (sessDom_noTbl (.grp o))).encode x').length =
        ((((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom
          (.inl (.inl (.inr o)))).bitCodec hdomNT).encode x).length ∧
      ((grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx o).bits x).length =
        ((Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer
          (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx (.grp o) hf).bits x').length ∧
      (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx o).time x =
        (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer
          (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx (.grp o) hf).time x' := by
  cases o <;> exact ⟨x, rfl, rfl, rfl⟩

private theorem spqrFlatOpDomSer_eq_sessDomSer {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (pfx : List Bool) (o : ReductionDsl.AtomicSpqrKemOp)
    (hdomNT : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom (.inr o)).NoTbl)
    (hf : Computational.Proofs.WordRAM.Native.SessQuerySer.sessOpFlat (.spqr o) = true)
    (x : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom (.inr o)).denote) :
    ∃ x' : (sessDomTy ℓ Pt (.spqr o)).denote,
      (((sessDomTy ℓ Pt (.spqr o)).bitCodec (sessDom_noTbl (.spqr o))).encode x').length =
        ((((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom (.inr o)).bitCodec hdomNT).encode x).length ∧
      ((spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx o hf).bits x).length =
        ((Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer
          (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx (.spqr o) hf).bits x').length ∧
      (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx o hf).time x =
        (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDomSer
          (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx (.spqr o) hf).time x' := by
  cases o <;> first | exact Bool.noConfusion hf | exact ⟨x, rfl, rfl, rfl⟩

/-- Concrete `SpkLiftCtx` for `coinOnlyIface ℓ Pt` (`epoch0Red`, `uniformStartRed`). -/
@[expose] noncomputable def spkCoinLiftCtx (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam :=
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  let Bw := sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam
  { I₀ := coinOnlyIface ℓ Pt
    Emb := coinEmb (sessPrimSpec ℓ Pt)
    tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam
    stbl := ptStblC ℓ Pt
    hbad := by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl
    stbl_nonPt := by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl
    f := f
    A := sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    W := (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
    hw64 := hWin.1
    hw192 := hWin.2
    hPt768 := hPt768
    hCapFit := hCapFit
    tbl_isSome_nonPtEq := by rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o) _ <;> rfl
    wf_le_nonPtEq := fun _ _ _ => le_rfl
    ws_le := fun _ _ => le_rfl
    samplePt_ok := fun hs =>
      let ⟨hb, hbl, ht⟩ := samplePtDomSer_props (ℓ := ℓ) (w := w) (Pt := Pt) []
      spkLiftCtx_samplePt_ok Bw hw0 hWin.2 hCapFit [] (by decide) (.inr (.inl ⟨.base .pt, hs⟩)) rfl
        (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []) ()
        (by change (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0).XQ (.inr (.inl ⟨.base .pt, hs⟩)) () + 6 = _; rfl)
        hb hbl ht rfl (fun _ hy => hy)
    op_query_ok := fun o so _ hso h => by
      rcases o with (((_ | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
      · exact nomatch hso
      · injection hso with h'; subst h'
        exact spkLiftCtx_op_query_ok Bw hw0 hWin.2 hCapFit [] (by decide) _ _ rfl h _ rfl (fun _ => rfl)
          (fun _ x => ⟨_, x, rfl, rfl, rfl, rfl, by rw [ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] x, List.nil_append]; rfl⟩)
          (fun ho _ => nomatch ho) (fun _ _ hy => hy) (sessCoinBaseCapTight_le ℓ (.inl ⟨_, h⟩))
      · injection hso with h'; subst h'
        have hnt : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom (.inl (.inl (.inl (.inr (.inr o)))))).NoTbl := by cases o <;> repeat (first | exact trivial | constructor)
        exact spkLiftCtx_op_query_ok Bw hw0 hWin.2 hCapFit [] (by decide) (.inl (.inl (.inl (.inr (.inr o))))) (.sym o) rfl h hnt rfl (fun _ => rfl)
          (fun hf x =>
            let ⟨x', h1, h2, h3⟩ := symOpDomSer_eq_sessDomSer (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) [] o hnt hf x
            ⟨symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o, x',
              by change (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0).XQ (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩) x + 6 = _; rfl,
              h1, h2, h3, by rw [symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o x, List.nil_append]; rfl⟩)
          (fun ho _ => nomatch ho) (fun _ _ hy => hy) (sessCoinBaseCapTight_le ℓ (.inl ⟨_, h⟩))
      · injection hso with h'; subst h'
        have hnt : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom (.inl (.inl (.inr o)))).NoTbl := by cases o <;> repeat (first | exact trivial | constructor)
        exact spkLiftCtx_op_query_ok Bw hw0 hWin.2 hCapFit [] (by decide) (.inl (.inl (.inr o))) (.grp o) rfl h hnt rfl (fun _ => rfl)
          (fun hf x =>
            let ⟨x', h1, h2, h3⟩ := grpOpDomSer_eq_sessDomSer (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) [] o hnt hf x
            ⟨grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o, x',
              by change (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0).XQ (.inl ⟨.inl (.inl (.inr o)), h⟩) x + 6 = _; rfl,
              h1, h2, h3, by rw [grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o x, List.nil_append]; rfl⟩)
          (fun ho _ => nomatch ho) (fun _ _ hy => hy) (sessCoinBaseCapTight_le ℓ (.inl ⟨_, h⟩))
      · injection hso with h'; subst h'
        exact spkLiftCtx_op_query_ok Bw hw0 hWin.2 hCapFit [] (by decide) _ _ rfl h _ rfl (fun _ => rfl)
          (fun _ x => ⟨_, x, rfl, rfl, rfl, rfl, by rw [ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] x, List.nil_append]; rfl⟩)
          (fun ho _ => nomatch ho) (fun _ _ hy => hy) (sessCoinBaseCapTight_le ℓ (.inl ⟨_, h⟩))
      · injection hso with h'; subst h'
        exact spkLiftCtx_op_query_ok Bw hw0 hWin.2 hCapFit [] (by decide) _ _ rfl h _ rfl (fun _ => rfl)
          (fun _ x => ⟨_, x, rfl, rfl, rfl, rfl, by rw [curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .decEncCheck x, List.nil_append]; rfl⟩)
          (fun ho _ => nomatch ho) (fun _ _ hy => hy) (sessCoinBaseCapTight_le ℓ (.inl ⟨_, h⟩))
      · injection hso with h'; subst h'
        exact spkLiftCtx_op_query_ok Bw hw0 hWin.2 hCapFit [] (by decide) _ _ rfl h _ rfl (fun _ => rfl)
          (fun _ x => ⟨_, x, rfl, rfl, rfl, rfl, by rw [curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .checkRatchetKeyOnCurve x, List.nil_append]; rfl⟩)
          (fun ho _ => nomatch ho) (fun _ _ hy => hy) (sessCoinBaseCapTight_le ℓ (.inl ⟨_, h⟩))
      · injection hso with h'; subst h'
        have hnt : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom (.inr o)).NoTbl := by cases o <;> repeat (first | exact trivial | constructor)
        refine spkLiftCtx_op_query_ok Bw hw0 hWin.2 hCapFit [] (by decide) (.inr o) (.spqr o) rfl h hnt rfl (fun _ => rfl)
          (fun hf x =>
            let ⟨x', h1, h2, h3⟩ := spqrFlatOpDomSer_eq_sessDomSer (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) [] o hnt hf x
            ⟨spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o hf, x', ?_, h1, h2, h3,
              by rw [spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o hf x, List.nil_append]; rfl⟩)
          (fun ho x => ?_) (fun _ _ hy => hy) (sessCoinBaseCapTight_le ℓ (.inl ⟨_, h⟩))
        · change (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0).XQ (.inl ⟨.inr o, h⟩) x + 6 = _
          have hfo : spqrOpFlat o = true := hf
          dsimp only [Bw, sessCoinBaseQueryCodeTight]; simp only [hfo, ↓reduceDIte]
        · injection ho with ho'; subst ho'
          refine ⟨?_, (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] x).symm⟩
          change (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0).XQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩) x + 6 = _
          dsimp only [Bw, sessCoinBaseQueryCodeTight]; simp only [show spqrOpFlat .spqrChainAddEpoch = false from rfl, Bool.false_eq_true, ↓reduceDIte] }

/-- Concrete `SpkLiftCtx` for `extractPtPrfBaseIface ℓ Pt` (`spkLeakRed`). -/
@[expose] noncomputable def spkPtPrfLiftCtx (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam :=
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
  let Bw := sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)
  { I₀ := extractPtPrfBaseIface ℓ Pt
    Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)
    tbl := sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    stbl := ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)
    hbad := by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl
    stbl_nonPt := by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl
    f := f
    A := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    W := (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
    hw64 := hWin.1
    hw192 := hWin.2
    hPt768 := hPt768
    hCapFit := hCapFit
    tbl_isSome_nonPtEq := by rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o) _ <;> rfl
    wf_le_nonPtEq := fun _ _ _ => le_rfl
    ws_le := fun _ _ => le_rfl
    samplePt_ok := fun hs =>
      let ⟨hb, hbl, ht⟩ := samplePtDomSer_props (ℓ := ℓ) (w := w) (Pt := Pt) [false]
      spkLiftCtx_samplePt_ok Bw hw0 hWin.2 hCapFit [false] (by decide) (.inr (.inl ⟨.base .pt, hs⟩)) rfl
        (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) ()
        (by change (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0).XQ (.inr (.inl ⟨.base .pt, hs⟩)) () + 6 = _; rfl)
        hb hbl ht rfl (fun _ hy => hy)
    op_query_ok := fun o so _ hso h => by
      rcases o with (((_ | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
      · exact nomatch hso
      · injection hso with h'; subst h'
        exact spkLiftCtx_op_query_ok Bw hw0 hWin.2 hCapFit [false] (by decide) _ _ rfl h _ rfl (fun _ => rfl)
          (fun _ x => ⟨_, x, rfl, rfl, rfl, rfl, by rw [ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x]; rfl⟩)
          (fun ho _ => nomatch ho) (fun _ _ hy => hy) (sessBasePtPrfCapTight_le ℓ (.inl ⟨_, h⟩))
      · injection hso with h'; subst h'
        have hnt : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom (.inl (.inl (.inl (.inr (.inr o)))))).NoTbl := by cases o <;> repeat (first | exact trivial | constructor)
        exact spkLiftCtx_op_query_ok Bw hw0 hWin.2 hCapFit [false] (by decide) (.inl (.inl (.inl (.inr (.inr o))))) (.sym o) rfl h hnt rfl (fun _ => rfl)
          (fun hf x =>
            let ⟨x', h1, h2, h3⟩ := symOpDomSer_eq_sessDomSer (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) [false] o hnt hf x
            ⟨symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o, x',
              by change (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0).XQ (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩) x + 6 = _; rfl,
              h1, h2, h3, by rw [symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o x]; rfl⟩)
          (fun ho _ => nomatch ho) (fun _ _ hy => hy) (sessBasePtPrfCapTight_le ℓ (.inl ⟨_, h⟩))
      · injection hso with h'; subst h'
        have hnt : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom (.inl (.inl (.inr o)))).NoTbl := by cases o <;> repeat (first | exact trivial | constructor)
        exact spkLiftCtx_op_query_ok Bw hw0 hWin.2 hCapFit [false] (by decide) (.inl (.inl (.inr o))) (.grp o) rfl h hnt rfl (fun _ => rfl)
          (fun hf x =>
            let ⟨x', h1, h2, h3⟩ := grpOpDomSer_eq_sessDomSer (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) [false] o hnt hf x
            ⟨grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o, x',
              by change (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0).XQ (.inl ⟨.inl (.inl (.inr o)), h⟩) x + 6 = _; rfl,
              h1, h2, h3, by rw [grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o x]; rfl⟩)
          (fun ho _ => nomatch ho) (fun _ _ hy => hy) (sessBasePtPrfCapTight_le ℓ (.inl ⟨_, h⟩))
      · injection hso with h'; subst h'
        exact spkLiftCtx_op_query_ok Bw hw0 hWin.2 hCapFit [false] (by decide) _ _ rfl h _ rfl (fun _ => rfl)
          (fun _ x => ⟨_, x, rfl, rfl, rfl, rfl, by rw [ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x]; rfl⟩)
          (fun ho _ => nomatch ho) (fun _ _ hy => hy) (sessBasePtPrfCapTight_le ℓ (.inl ⟨_, h⟩))
      · injection hso with h'; subst h'
        exact spkLiftCtx_op_query_ok Bw hw0 hWin.2 hCapFit [false] (by decide) _ _ rfl h _ rfl (fun _ => rfl)
          (fun _ x => ⟨_, x, rfl, rfl, rfl, rfl, by rw [curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck x]; rfl⟩)
          (fun ho _ => nomatch ho) (fun _ _ hy => hy) (sessBasePtPrfCapTight_le ℓ (.inl ⟨_, h⟩))
      · injection hso with h'; subst h'
        exact spkLiftCtx_op_query_ok Bw hw0 hWin.2 hCapFit [false] (by decide) _ _ rfl h _ rfl (fun _ => rfl)
          (fun _ x => ⟨_, x, rfl, rfl, rfl, rfl, by rw [curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve x]; rfl⟩)
          (fun ho _ => nomatch ho) (fun _ _ hy => hy) (sessBasePtPrfCapTight_le ℓ (.inl ⟨_, h⟩))
      · injection hso with h'; subst h'
        have hnt : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom (.inr o)).NoTbl := by cases o <;> repeat (first | exact trivial | constructor)
        refine spkLiftCtx_op_query_ok Bw hw0 hWin.2 hCapFit [false] (by decide) (.inr o) (.spqr o) rfl h hnt rfl (fun _ => rfl)
          (fun hf x =>
            let ⟨x', h1, h2, h3⟩ := spqrFlatOpDomSer_eq_sessDomSer (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) [false] o hnt hf x
            ⟨spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o hf, x', ?_, h1, h2, h3,
              by rw [spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o hf x]; rfl⟩)
          (fun ho x => ?_) (fun _ _ hy => hy) (sessBasePtPrfCapTight_le ℓ (.inl ⟨_, h⟩))
        · change (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0).XQ (.inl ⟨.inr o, h⟩) x + 6 = _
          have hfo : spqrOpFlat o = true := hf
          dsimp only [Bw, sessBasePtPrfQueryCodeTight]; simp only [hfo, ↓reduceDIte]
        · injection ho with ho'; subst ho'
          refine ⟨?_, (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x).symm⟩
          change (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0).XQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩) x + 6 = _
          dsimp only [Bw, sessBasePtPrfQueryCodeTight]; simp only [show spqrOpFlat .spqrChainAddEpoch = false from rfl, Bool.false_eq_true, ↓reduceDIte] }

/-- `SessOK` for the `PtPrfG Pt` challenger query `.query () ea` under `spkPtPrfLiftCtx`
(`dynX ≤ Ba + 2 ^ 26`). -/
theorem spkPtPrfLiftCtx_ok_ptPrfQuery {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ PtT)
    {Ba : ℕ}
    (ha : (spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).OK
      P (.ret ea) (fun _ _ => True) Ba) :
    (spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).OK
      P (.query () ea) (fun _ _ => True) (Ba + 2 ^ 26) := by
  let ctx := spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  let hw0 := pos_of_ramWordWindow hWin
  have hw192 := hWin.2
  let Bw := sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)
  have hwq : ∀ x : Pt, ctx.W.q (Sum.inr (Sum.inr ())) x ≤ 2 ^ 26 := fun x => by
    change (mkCapTagEntry Bw w hw0 (g := Sum.inr (Sum.inr ())) (2 ^ 17)
        (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]) trivial).2.2.2 x + 6 ≤ 2 ^ 26
    have ht := prefixedFlatSer_time_le (w := w) (S := atomicSig ℓ Pt) regQ_ge13
      [true] (PtT (ℓ := ℓ) (Pt := Pt)) rfl x
    have hb := extractPtPrfChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] x
    have hblen : ((extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).bits x).length ≤
        769 := by
      rw [hb, List.length_append, List.length_cons, List.length_nil]
      have hp := hPt768 x; omega
    have hqlen : (BitCodec.encode (Bw.toQ (Sum.inr (Sum.inr ())) x)).length ≤ 769 := by
      change (true :: BitCodec.encode x).length ≤ 769
      rw [List.length_cons]; have hp := hPt768 x; omega
    have hK : layK (sLayPt ℓ Pt
        ((sessPtIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt)).cod (Sum.inr (Sum.inr ()))) trivial) = 147 := rfl
    have hftc : flatTimeConst (PtT (ℓ := ℓ) (Pt := Pt)) [] ≤ 512 :=
      flatTimeConst_dom_le_512 (ℓ := ℓ) (Pt := Pt) .ptEnc rfl
    dsimp only [mkCapTagEntry, extractPtPrfChalSer, ndesTD] at ht hblen ⊢
    rw [hK]
    omega
  have hans : ∀ (x : Pt) (y : BitVec 256), ctx.A (Sum.inr (Sum.inr ())) x y →
      ValFitsW w (aEnc ℓ Pt) BV256 y := fun _ y _ => by
    change Fits w (BitCodec.encode y).length
    rw [encode_bitVec_length]
    exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReC (.query () ea)) (fun _ _ => True)
    (Ba + 2 ^ 26)
  by_cases hq : qFree ctx.tbl ea = true
  · have hl : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.query () ea) =
        .query (I := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
          (Sum.inr (Sum.inr ())) ea :=
      ite_true_eq hq _ _
    have hle : ctx.liftReC (.query () ea) = .query (I := ctx.J_rs) (Sum.inr (Sum.inr ())) ea :=
      ctx.liftReC_congr (.query () ea) hl
    rw [hle]
    have ha' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ea) (fun _ _ => True) Ba := by
      simpa only [ctx, SpkLiftCtx.OK, SpkLiftCtx.liftReC_ret,
        (spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).liftReE_of_qFree
          ea hq] using ha
    exact SessOK.query (I := ctx.J_rs) (Sum.inr (Sum.inr ())) ea
      (fun ρ hp hρ => ⟨ha'.fits ρ hp hρ, ha'.dyn ρ hp hρ, hwq (ea.eval ρ)⟩)
      (fun _ _ _ y hy => ⟨hans _ y hy, trivial⟩)
  · simp only [Bool.not_eq_true] at hq
    have hl : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.query () ea) =
        .bind (liftE _ _ _ _ ea)
          (.query (I := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
            (Sum.inr (Sum.inr ())) (.var .zero)) :=
      ite_false_eq hq _ _
    have hle : ctx.liftReC (.query () ea) =
        .bind (ctx.liftReE ea) (.query (I := ctx.J_rs) (Sum.inr (Sum.inr ())) (.var .zero)) :=
      ctx.liftReC_congr (.query () ea) hl
    rw [hle]
    exact (SessOK.bind ha
      (SessOK.query (I := ctx.J_rs) (Be := 0) (Bq := 2 ^ 26) (Sum.inr (Sum.inr ())) (.var .zero)
        (fun ρ' _ _ => by cases ρ'; exact ⟨trivial, le_rfl, hwq _⟩)
        (fun ρ' _ _ y hy => by cases ρ'; exact ⟨hans _ y hy, trivial⟩))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

end SpkLiftCtxSection

end Computational.Proofs.WordRAM.Session.SpkSessOKLib
