/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto  -- proof-setup: allow-public-import mkPubAtomicC, parseRecvAtomicC, knownSeedDecryptAtomicFastC, and wire/curve helpers appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap  -- proof-setup: allow-public-import SimFig8WireSnap.{mkPubAtomicC, parseRecvAtomicC} appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import RAMWidthOK and sessionRAMTimeMax appear in exported fits_wire_of_ramWidthOK
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase  -- proof-setup: allow-public-import sessBaseIface, spqrSiteD1600, liftSessReC, liftSessReE, and sessOpAnsCap appear in exported signatures
import Computational.Proofs.E2E.Dsl.SpqrSimChain
import Computational.Proofs.E2E.Dsl.SpqrSimHist
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.SpqrSimSend
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompXBCongrA
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Computational.Proofs.WordRAM.Session.SpkDrSimSpqr
import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-!
# Polymorphic `SessOK` Certificates for SPQR, Wire/Curve Helpers, & Snapshot Seed Decryption

**Not trusted.** Shared cryptographic `SessOK` module consumed by both `#51` (`simFig8` on
`Fig8G Pt ℓ`) and `#52` (`simDeliverForge` on `Fig8DFG Pt ℓ`), polymorphic over any target oracle
interface `{ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}`.

Internal proofs are parameterized over a single `CryptoSOKCtx` record carrying the regime bounds,
answer predicate `A`, query code `qc`, and `CryptoQuerySuite` certificate. Public exports preserve
the exact standalone signatures expected by `#51` and `#52` callers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK

open Computational.Proofs.E2E.Dsl.SpqrSimChain (clearLinkSendNextExpr linksClearSendPrefixExpr
  listDropExpr listGetExpr listSetExpr spqrAddEpochOptComp spqrBraidRecvC spqrBraidSendC
  spqrChainAddEpochC spqrChainFromVnC spqrChainNextKeyC spqrChainSendKeyComp spqrEpochIdxExpr
  spqrNegotiateInitC spqrResolveChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimHist (spqrChainRecvKeyComp spqrDirKeyComp
  spqrDirKeyFwdComp spqrKeyAdvanceComp spqrKeyAdvanceFuelComp spqrKeyAdvanceStep spqrListRevExpr
  spqrPrevGcExpr spqrPrevGcFuelExpr spqrPrevGetExpr spqrPrevGetFuelExpr)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrPreambleT spqrRecvComp spqrRecvGreaterComp
  spqrRecvPrepStateComp spqrRecvV1BodyComp spqrRunRecvChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimSend (spqrRunSendChainComp spqrSendComp)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (emptyE2EIface eval_sessPureOp
  liftCompEmpty liftCtx liftExpr liftTy sessPtDecOp sessPureOp
  sessSpqrKemOp sessSymOp spqrRecvAtomicC spqrSendAtomicC wk1Comp wk1Ren zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (addrCheckE candFinishIterC
  candK1EntryE candK2EntryE candK3EntryE candK4CurE candK4InnerE candT chainCountStepE
  ckCandNatE effSaltE findSomeOptB getLastOptB gpRecvChains gpSenderChain
  hmacOneE kDecryptAtomicE kDecryptAtomicPE knownSeedBAtomicFastC
  knownSeedDecryptAtomicFastC mkPubAtomicC mkPubRawAtomicC optBytesLitE orElseOptE parseBodyE
  parseRecvAtomicC parseRecvRawAtomicC serializedPartyAddresses_len_le_36 snapCandFastE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simBaseT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet idKeyAtomLitE liftFig8Expr
  sOpPure sOpSym ssPq ssUnackA)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX_le_mul)
open Computational.Proofs.ReductionDsl.Fig8Atomic (lPubOfExpr)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eOps e2eSig)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBCongrA (wireEval_gsupp_congr)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_liftE queriesIn_renameM)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat Shp valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (queriesIn_reSampC reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm spqrCod_adm
  symCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (dropSamplePtC_eq_poly
  dropSamplePtC_renameM_poly exprFitsW_of_noGrowE exprWork_of_exprNoOp exprWork_of_noOpE
  liftSessReC_caseOpt_sessOK liftSessReC_caseSum_qFree_sessOK liftSessReE_not_sessOK noGrowE
  noGrow_sessOK noOpE_of_noGrowE noSamp_renameM_poly pure_mem_gsupp_poly qFree_of_exprNoOp
  reSampC_renameM_poly renComp_eq_renameM sLayPtK_spqr_cod_le sat_bv256 sat_bytes32_of_len_le
  sat_idKey sat_pk sat_u32)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC isSamplePt noSamp
  noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfChalQC_tight sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj caps_primAnsShp
  dom_noTbl_of_primTag_poly layEnc_len_le_tyDomBits mkSessQueryCodeAll_cap_prim_XQ_le_exact
  outerPrimCap primHmacTagExtraPoly prim_cod_adm_and_noNat_poly
  sat_primAnsShp_of_layEnc spqrSiteD1600 tagQuerySlope toQ_prim_encode_len_le_poly tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (isFixedShpTy
  liftSessReE_caseOpt_sessOK liftSessReE_ite_sessOK liftSessReE_letE_sessOK liftSessReE_pair_sessOK
  liftSessReE_some_sessOK optBytesLitE_ok pureOp_siteD1600_le sat_primAnsShp_of_isFixedShpTy)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseOpt_qFree liftSessReC_ite_qFree liftSessReC_iter_qFree liftSessReC_renameM
  liftSessReE liftSessReE_of_qFree)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet (chainKeySeed messageKeySeed)
open _root_.CryptoGames.SM (boolEq minN_eval otherE pGet sendsInE)
open _root_.CryptoVerification.E2E (Bytes paramsV1 ratchetCostBudgetN toU8)
open _root_.CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits RAMWidthOK ramQueryIOK ramTime ramTime0 ramTimeK)
open _root_.ReductionDsl (AtomicPureOp AtomicSort AtomicSpqrKemOp AtomicSymOp B BV128 BV256 BV512 Comp Env
  Expr GhostStT IdKey Iface Ops PK PlainT PtT SMTag SMTagDF Sig Ty U32 U64 U8 Var
  atomicPureOps atomicSessionOps atomicSig bits drSenderChainT fig8CtT fig8SmIface
  fig8SmIfaceDF ghostPartsT lctT liftRen lpubT signalParsedT spqrChainT spqrDirT spqrEpochLinkT
  spqrParamsT spqrPrevEntryT spqrStatePartsT spqrVnT wireSaltCtT)
open _root_.SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (GhostSnapWF ghostSnapWF_ioW_split
  ghostSnapWF_valFitsW_parts outerPureHooks_sound spqrStatePartsConstShp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap dfSessQueryCodeAll_opCap
  f8ChalQC_tight35 f8SessQueryCodeAll_opCap fig8ChalAnsA_opCap mkSessQueryCodeAll_opCap
  sessAnsPred_opCap sessOpAnsCap sessOpAnsCap_le_primCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (SpqrChainJoinable SpqrChainRaw
  bitCodec_encode_len_le_shpEncCap capShp minEncBits ok_spqrStateSplit sat_capShp_of_encode_le
  shpEncCap spqrChain_noTbl spqrDirWorkShp spqrVnWorkShp)
open Computational.Proofs.WordRAM.Session.SpkDrSimSpqr (emptyE2ECompLift ok_spqrRecvGreaterComp
  ok_spqrResolveChainComp ok_spqrRunRecvChainComp ok_spqrRunSendChainComp)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit (list_io_le_c noPtUnit_io_le_two_mul_encode
  ok_spqrParsePreamble_core opt_io_le_c prod_io_le_c)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx spkOpCapTight spkOpDomSlope
  spkOpQConst)

local notation:25 h:25 " <~ " hB:26 =>
  SessOK.conseq h (fun _ hp => hp) (fun _ _ _ hq => hq) hB
local notation:25 h:25 " <~T " hB:26 =>
  SessOK.conseq h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB

/-! ## §1. `CryptoQuerySuite` & Concrete `#51`/`#52` Instances -/

section CryptoSuite

/-- Extra wire-tag bit allowance for parametric `.hmacSha256Op m` on a primitive `sessTblL` tag. -/
abbrev primHmacTagExtra := @primHmacTagExtraPoly

/-- Query-serialization slope (`4097` for `.spqrChainAddEpoch`, `97` for flat primitive ops). -/
@[expose] def primQuerySlope {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true }) : ℕ :=
  match g₁.1 with
  | .inr .spqrChainAddEpoch => 4097
  | _ => 97

@[expose] def checkNoTbl {S : Sig} : Ty S → Bool
  | .base _ | .unit | .bool | .nat => true
  | .opt t | .list t => checkNoTbl t
  | .prod t u | .sum t u => checkNoTbl t && checkNoTbl u
  | .tbl _ => false

theorem noTbl_of_check {S : Sig} : ∀ t : Ty S, checkNoTbl t = true → t.NoTbl
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h | .list t, h => noTbl_of_check t h
  | .prod t u, h | .sum t u, h =>
      let ⟨ht, hu⟩ := Bool.and_eq_true_iff.mp h
      ⟨noTbl_of_check t ht, noTbl_of_check u hu⟩
  | .tbl _, h => nomatch h

abbrev dom_noTbl_of_primTag := @dom_noTbl_of_primTag_poly

theorem cod_adm_of_primTag {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true }) :
    adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod (.inl g₁)) = true := by
  rcases g₁ with ⟨(((_ | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩
  · exact nomatch h
  · rfl
  · exact symCod_adm o
  · exact grpCod_adm o
  · rfl
  · rfl
  · rfl
  · exact spqrCod_adm o

/-- Target-polymorphic primitive-query certificate on `sessBaseIface … I` giving per-`SessOp`
encoded answer bounds (`sessOpAnsCap ℓ`) and exact `layEnc`-driven `XQ + 6` bounds. -/
structure CryptoQuerySuite {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {ιW : Type} {W : OracleSpec ιW} (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) : Prop where
  ans_prim :
    ∀ (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true }) x y,
      A (.inl g₁) x y →
      let codTy := (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod (.inl g₁)
      let cap := match sessOpOfBaseTag (I := I) (.inl g₁) with
        | some o => sessOpAnsCap ℓ o
        | none => outerPrimCap ℓ
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt codTy
        (adm_noTbl codTy (cod_adm_of_primTag g₁))) y).length ≤ cap ∧
        NatLeavesLt 1 codTy y
  xq_prim :
    ∀ (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true })
      (qbits : ℕ) x,
      let domTy := (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁)
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt domTy (dom_noTbl_of_primTag g₁)) x).length ≤ qbits →
      let codTy := (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod (.inl g₁)
      let cap := match sessOpOfBaseTag (I := I) (.inl g₁) with
        | some o => sessOpAnsCap ℓ o
        | none => outerPrimCap ℓ
      let K_cod := sLayPtK codTy
      qc.XQ (.inl g₁) x + 6 ≤
        primQuerySlope g₁ * (24 + primHmacTagExtra g₁ + qbits) +
          (K_cod + 2) * cap + K_cod + w + 33000

private theorem mkCryptoQuerySuite_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [MainSecurity.OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I) (hw0 : 0 < w)
    (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop) (qcC : QueryCode I) :
    CryptoQuerySuite C K Dh encPt encT decT lam I w hw0
      (sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ) A_chal)
      (mkSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) wb w hw0 (sessOpAnsCap ℓ) qcC) where
  ans_prim g₁ x y hy := by
    obtain ⟨_, hlenEq, hnl⟩ := prim_cod_adm_and_noNat_poly wb g₁ x y
    dsimp only [sessAnsPred_opCap] at hy
    refine ⟨hlenEq.trans_le ?_, hnl⟩
    cases hs : sessOpOfBaseTag (I := I) (.inl g₁) with
    | none =>
        rw [hs] at hy
        exact hy.trans (Nat.zero_le _)
    | some _ =>
        rw [hs] at hy
        exact hy
  xq_prim g₁ qbits x hx := by
    let capAt : ℕ := match sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := I) (.inl g₁) with
      | some o => sessOpAnsCap ℓ o
      | none => 0
    have hex := mkSessQueryCodeAll_cap_prim_XQ_le_exact (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (cap := capAt) wb hw0 qcC (.inl g₁)
      (fun _ h => nomatch h) x
    have hslopeEq : tagQuerySlope (I := I) (.inl g₁) = primQuerySlope g₁ := by
      rcases g₁ with ⟨_ | (_ | _), _⟩
      all_goals rfl
    have hcap : capAt ≤
        match sessOpOfBaseTag (I := I) (.inl g₁) with
        | some o => sessOpAnsCap ℓ o
        | none => outerPrimCap ℓ := by
      dsimp only [capAt]
      cases sessOpOfBaseTag (I := I) (.inl g₁) with
      | none => exact Nat.zero_le _
      | some _ => exact le_rfl
    rw [hslopeEq] at hex
    exact hex.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left _ (toQ_prim_encode_len_le_poly wb g₁ qbits x hx))
        (Nat.mul_le_mul_left _ hcap)) _) _) _)

/-- Concrete `CryptoQuerySuite` instance for `#52` (`simDeliverForge`) at
`(dfChalAnsA_opCap, dfSessQueryCodeAll_opCap)`. -/
theorem dfCryptoQuerySuite_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (hw0 : 0 < w) (capTag : SMTagDF → ℕ) :
    CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) capTag fig8CapNat)
      (dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag fig8CapNat) :=
  mkCryptoQuerySuite_opCap C K Dh encPt encT decT lam (fig8SmDFWireBij ℓ Pt) hw0 _
    (dfChalQC_tight w hw0 capTag fig8CapNat)

/-- Concrete `CryptoQuerySuite` instance for `#51` (`simFig8`) at
`(fig8ChalAnsA_opCap, f8SessQueryCodeAll_opCap)`. -/
theorem f8CryptoQuerySuite_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (hw0 : 0 < w) (capTag : SMTag → ℕ) :
    CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) capTag fig8CapNat)
      (f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag fig8CapNat) :=
  mkCryptoQuerySuite_opCap C K Dh encPt encT decT lam (fig8SmWireBij ℓ Pt) hw0 _
    (f8ChalQC_tight35 w hw0 capTag fig8CapNat)

end CryptoSuite

/-- Per-entry invariant on encoded corruption-snapshot triples `(qB, (ep, g)) : (snapT ℓ Pt).denote`:
`ep ≤ 2 ^ 62` (so `ep + 1` and `ep + 2` never overflow 64 bits) and `GhostSnapWF g`. -/
@[expose] def SnapEntryWF (e : Bool × ℕ × GhostState Bytes) : Prop :=
  e.2.1 ≤ 2 ^ 62 ∧ GhostSnapWF e.2.2

/-! ## §2. Generic `PureE` Combinators & Query-Subset Bridge -/

section GenericHelpers

variable {S : Sig} {O : Ops S} {w : ℕ}

section PureEHelpers

variable {enc : (b : S.Base) → S.den b → List Bool} {wf : (o : O.Op) → (O.dom o).denote → ℕ}

/-- Bundled pure-expression certificate: `exprFitsW`, evaluation postcondition `Q`, and `exprWork ≤ B`. -/
private def PureE (enc : (b : S.Base) → S.den b → List Bool)
    (wf : (o : O.Op) → (O.dom o).denote → ℕ) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (ρ : Env Γ) (Q : t.denote → Prop) (B : ℕ) : Prop :=
  exprFitsW w enc e ρ ∧ Q (e.eval ρ) ∧ exprWork wf e ρ ≤ B

private theorem PureE.weaken {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {ρ : Env Γ}
    {Q Q' : t.denote → Prop} {B B' : ℕ} (h : PureE (w := w) enc wf e ρ Q B)
    (hQ : Q (e.eval ρ) → Q' (e.eval ρ)) (hB : B ≤ B') : PureE (w := w) enc wf e ρ Q' B' :=
  ⟨h.1, hQ h.2.1, h.2.2.trans hB⟩

private theorem PureE.leB {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {ρ : Env Γ}
    {Q : t.denote → Prop} {B B' : ℕ} (h : PureE (w := w) enc wf e ρ Q B) (hB : B ≤ B') :
    PureE (w := w) enc wf e ρ Q B' :=
  ⟨h.1, h.2.1, h.2.2.trans hB⟩

private theorem PureE.triv {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {ρ : Env Γ}
    {Q : t.denote → Prop} {B B' : ℕ} (h : PureE (w := w) enc wf e ρ Q B) (hB : B ≤ B') :
    PureE (w := w) enc wf e ρ (fun _ => True) B' :=
  ⟨h.1, trivial, h.2.2.trans hB⟩

private theorem PureE.noGrow {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {ρ : Env Γ}
    {Q : t.denote → Prop} (hng : noGrowE e = true := by rfl) (hQ : Q (e.eval ρ)) :
    PureE (w := w) enc wf e ρ Q 0 :=
  ⟨exprFitsW_of_noGrowE w enc e hng ρ, hQ, le_of_eq (exprWork_of_noOpE wf e (noOpE_of_noGrowE e hng) ρ)⟩

private theorem PureE.noGrowT {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {ρ : Env Γ}
    (hng : noGrowE e = true := by rfl) : PureE (w := w) enc wf e ρ (fun _ => True) 0 :=
  PureE.noGrow hng trivial

private theorem PureE.noneE {Γ : List (Ty S)} {a : Ty S} {ρ : Env Γ}
    {Q : Option a.denote → Prop} {B : ℕ} (hQ : Q none) :
    PureE (w := w) enc wf (.none : Expr O Γ (.opt a)) ρ Q B :=
  ⟨trivial, hQ, Nat.zero_le B⟩

private theorem PureE.pair {Γ : List (Ty S)} {t u : Ty S} {a : Expr O Γ t} {b : Expr O Γ u}
    {ρ : Env Γ} {Qa : t.denote → Prop} {Qb : u.denote → Prop} {Ba Bb : ℕ}
    (ha : PureE (w := w) enc wf a ρ Qa Ba) (hb : PureE (w := w) enc wf b ρ Qb Bb) :
    PureE (w := w) enc wf (.pair a b) ρ (fun p => Qa p.1 ∧ Qb p.2) (Ba + Bb) :=
  ⟨⟨ha.1, hb.1⟩, ⟨ha.2.1, hb.2.1⟩, Nat.add_le_add ha.2.2 hb.2.2⟩

private theorem PureE.letE {Γ : List (Ty S)} {a b : Ty S} {e : Expr O Γ a}
    {body : Expr O (a :: Γ) b} {ρ : Env Γ} {Qa : a.denote → Prop} {Qb : b.denote → Prop}
    {Ba Bb : ℕ} (ha : PureE (w := w) enc wf e ρ Qa Ba)
    (hb : Qa (e.eval ρ) → PureE (w := w) enc wf body (.cons (e.eval ρ) ρ) Qb Bb) :
    PureE (w := w) enc wf (.letE e body) ρ Qb (Ba + Bb) :=
  let hb' := hb ha.2.1
  ⟨⟨ha.1, hb'.1⟩, hb'.2.1, Nat.add_le_add ha.2.2 hb'.2.2⟩

private theorem PureE.ite {Γ : List (Ty S)} {t : Ty S} {c : Expr O Γ .bool}
    {a b : Expr O Γ t} {ρ : Env Γ} {Q : t.denote → Prop} {Bc B : ℕ}
    (hc : PureE (w := w) enc wf c ρ (fun _ => True) Bc)
    (ha : c.eval ρ = true → exprFitsW w enc a ρ ∧ Q (a.eval ρ))
    (hb : c.eval ρ = false → exprFitsW w enc b ρ ∧ Q (b.eval ρ))
    (hwa : exprWork wf a ρ ≤ B) (hwb : exprWork wf b ρ ≤ B) :
    PureE (w := w) enc wf (.ite c a b) ρ Q (Bc + B) := by
  have hwk := Nat.add_le_add hc.2.2 (Nat.max_le.mpr ⟨hwa, hwb⟩)
  cases h : c.eval ρ with
  | false =>
      have ⟨h1, h2⟩ := hb h
      exact ⟨⟨hc.1, by simp only [h, Bool.false_eq_true, ↓reduceIte, h1]⟩,
        by simp only [Expr.eval, h, Bool.false_eq_true, ↓reduceIte, h2], hwk⟩
  | true =>
      have ⟨h1, h2⟩ := ha h
      exact ⟨⟨hc.1, by simp only [h, ↓reduceIte, h1]⟩, by simp only [Expr.eval, h, ↓reduceIte, h2], hwk⟩

private theorem PureE.iteChoice {Γ : List (Ty S)} {t : Ty S} {c : Expr O Γ .bool}
    {a b : Expr O Γ t} {ρ : Env Γ} {Q : t.denote → Prop} {Bc B : ℕ}
    (hc : PureE (w := w) enc wf c ρ (fun _ => True) Bc)
    (ha : PureE (w := w) enc wf a ρ Q B) (hb : PureE (w := w) enc wf b ρ Q B) :
    PureE (w := w) enc wf (.ite c a b) ρ Q (Bc + B) :=
  PureE.ite hc (fun _ => ⟨ha.1, ha.2.1⟩) (fun _ => ⟨hb.1, hb.2.1⟩) ha.2.2 hb.2.2

private theorem PureE.iteNone {Γ : List (Ty S)} {t : Ty S} {c : Expr O Γ .bool}
    {a : Expr O Γ (.opt t)} {ρ : Env Γ} {Q : Option t.denote → Prop} {Bc B : ℕ}
    (hc : PureE (w := w) enc wf c ρ (fun _ => True) Bc)
    (ha : PureE (w := w) enc wf a ρ Q B) (hNone : Q none) :
    PureE (w := w) enc wf (.ite c a .none) ρ Q (Bc + B) :=
  PureE.iteChoice hc ha (PureE.noneE hNone)

private theorem PureE.caseOpt {Γ : List (Ty S)} {a b : Ty S} {e : Expr O Γ (.opt a)}
    {n : Expr O Γ b} {s : Expr O (a :: Γ) b} {ρ : Env Γ} {Qa : a.denote → Prop}
    {Qb : b.denote → Prop} {Be B : ℕ}
    (he : PureE (w := w) enc wf e ρ (fun x => ∀ v, x = some v → Qa v) Be)
    (hn : e.eval ρ = none → PureE (w := w) enc wf n ρ Qb B)
    (hs : ∀ v, e.eval ρ = some v → Qa v → PureE (w := w) enc wf s (.cons v ρ) Qb B) :
    PureE (w := w) enc wf (.caseOpt e n s) ρ Qb (Be + B) := by
  cases h : e.eval ρ with
  | none =>
      have h' := hn h
      exact ⟨⟨he.1, by simp only [h, h'.1]⟩, by simp only [Expr.eval, h, h'.2.1],
        by simpa only [exprWork, h, Option.elim_none] using Nat.add_le_add he.2.2 h'.2.2⟩
  | some v =>
      have h' := hs v h (he.2.1 v h)
      exact ⟨⟨he.1, by simp only [h, h'.1]⟩, by simp only [Expr.eval, h, h'.2.1],
        by simpa only [exprWork, h, Option.elim_some] using Nat.add_le_add he.2.2 h'.2.2⟩

private theorem PureE.findB {Γ : List (Ty S)} {t : Ty S} {K : ℕ}
    {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool} {ρ : Env Γ} {Bl Bp : ℕ}
    (hK : Fits w K) (hl : PureE (w := w) enc wf l ρ (fun _ => True) Bl)
    (hp : ∀ x, PureE (w := w) enc wf p (.cons x ρ) (fun _ => True) Bp) :
    PureE (w := w) enc wf (.findB K l p) ρ (fun _ => True) (Bl + K * Bp) :=
  ⟨⟨hK, hl.1, fun x _ => (hp x).1⟩, trivial,
    Nat.add_le_add hl.2.2 (loopX_le_mul K Bp _ fun x => (hp x).2.2)⟩

private theorem PureE.foldrB {Γ : List (Ty S)} {α β : Ty S} {K : ℕ}
    {xs : Expr O Γ (.list α)} {z : Expr O Γ β} {f : Expr O (α :: β :: Γ) β} {ρ : Env Γ}
    {X : α.denote → Prop} {Inv : β.denote → Prop} {Bxs Bz Bf : ℕ}
    (hK : Fits w K) (hxs : PureE (w := w) enc wf xs ρ (fun l => ∀ x ∈ l.take K, X x) Bxs)
    (hz : PureE (w := w) enc wf z ρ Inv Bz)
    (hf : ∀ x acc, X x → Inv acc → PureE (w := w) enc wf f (.cons x (.cons acc ρ)) Inv Bf) :
    PureE (w := w) enc wf (.foldrB K xs z f) ρ Inv (Bxs + Bz + K * Bf) := by
  let step := fun x a => f.eval (.cons x (.cons a ρ))
  have haux : ∀ ys : List α.denote, (∀ x ∈ ys, X x) →
      Inv (ys.foldr step (z.eval ρ)) ∧
      foldrX step (fun x a => exprWork wf f (.cons x (.cons a ρ))) ys (z.eval ρ) ≤ ys.length * Bf ∧
      (∀ j x, ys[j]? = some x →
        exprFitsW w enc f (.cons x (.cons ((ys.drop (j + 1)).foldr step (z.eval ρ)) ρ))) := by
    intro ys
    induction ys with
    | nil =>
        intro _
        exact ⟨hz.2.1, Nat.zero_le _, fun _ _ h => nomatch h⟩
    | cons y ys ih =>
        intro hm
        obtain ⟨hi, hw, hfit⟩ := ih fun x hx => hm x (List.mem_cons_of_mem y hx)
        have hs := hf y _ (hm y List.mem_cons_self) hi
        refine ⟨hs.2.1, ?_, fun j x hj => match j, hj with
          | 0, hj => Option.some.inj hj ▸ hs.1
          | j + 1, hj => hfit j x hj⟩
        simp only [foldrX, List.length_cons, Nat.succ_mul]
        have := hs.2.2
        omega
  obtain ⟨hi, hw, hfit⟩ := haux ((xs.eval ρ).take K) hxs.2.1
  exact ⟨⟨hK, hxs.1, hz.1, hfit⟩, hi,
    Nat.add_le_add (Nat.add_le_add hxs.2.2 hz.2.2)
      (hw.trans (Nat.mul_le_mul_right Bf (List.length_take_le K (xs.eval ρ))))⟩

end PureEHelpers

private theorem eval_v0 {a : Ty S} {Γ : List (Ty S)} :
    ∀ ρ : Env (a :: Γ), (Expr.v0 : Expr O (a :: Γ) a).eval ρ = envHd ρ
  | .cons _ _ => rfl
private theorem eval_v1 {a b : Ty S} {Γ : List (Ty S)} :
    ∀ ρ : Env (a :: b :: Γ), (Expr.v1 : Expr O (a :: b :: Γ) b).eval ρ = envHd (envTl ρ)
  | .cons _ (.cons _ _) => rfl
private theorem eval_v2 {a b c : Ty S} {Γ : List (Ty S)} :
    ∀ ρ : Env (a :: b :: c :: Γ),
      (Expr.v2 : Expr O (a :: b :: c :: Γ) c).eval ρ = envHd (envTl (envTl ρ))
  | .cons _ (.cons _ (.cons _ _)) => rfl
private theorem eval_v3 {a b c d : Ty S} {Γ : List (Ty S)} :
    ∀ ρ : Env (a :: b :: c :: d :: Γ),
      (Expr.v3 : Expr O (a :: b :: c :: d :: Γ) d).eval ρ = envHd (envTl (envTl (envTl ρ)))
  | .cons _ (.cons _ (.cons _ (.cons _ _))) => rfl
private theorem eval_v4 {a b c d e : Ty S} {Γ : List (Ty S)} :
    ∀ ρ : Env (a :: b :: c :: d :: e :: Γ),
      (Expr.v4 : Expr O (a :: b :: c :: d :: e :: Γ) e).eval ρ =
        envHd (envTl (envTl (envTl (envTl ρ))))
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => rfl

section QuerySubsetBridge

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem compFitsW_anti_of_queriesIn {enc : (b : S.Base) → S.den b → List Bool}
    {A₁ A₂ : AnsPred I} {U : I.Tag → Prop} (hA : ∀ g, U g → ∀ x y, A₁ g x y ↔ A₂ g x y) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn U c → ∀ ρ : Env Γ,
      compFitsW w enc A₂ c ρ → compFitsW w enc A₁ c ρ
  | _, _, .ret _, _, _, h | _, _, .sample _ _, _, _, h => h
  | _, _, .query g _, hg, _, h => ⟨h.1, fun y hy => h.2 y ((hA g hg _ y).mp hy)⟩
  | _, _, .bind c k, hc, ρ, h =>
      ⟨compFitsW_anti_of_queriesIn hA c hc.1 ρ h.1, fun x hx =>
        let ⟨hvx, hkx⟩ := h.2 x (wireEval_gsupp_congr A₁ A₂ hA c hc.1 ρ ▸ hx)
        ⟨hvx, compFitsW_anti_of_queriesIn hA k hc.2 (.cons x ρ) hkx⟩⟩
  | _, _, .ite b c d, hc, ρ, h => ⟨h.1, by
      cases hx : b.eval ρ
      · exact compFitsW_anti_of_queriesIn hA d hc.2 ρ (by simpa [hx] using h.2)
      · exact compFitsW_anti_of_queriesIn hA c hc.1 ρ (by simpa [hx] using h.2)⟩
  | _, _, .caseOpt e n s, hc, ρ, h => ⟨h.1, by
      cases hx : e.eval ρ
      · exact compFitsW_anti_of_queriesIn hA n hc.1 ρ (by simpa [hx] using h.2)
      · exact compFitsW_anti_of_queriesIn hA s hc.2 (.cons _ ρ) (by simpa [hx] using h.2)⟩
  | _, _, .caseSum e l r, hc, ρ, h => ⟨h.1, by
      cases hx : e.eval ρ
      · exact compFitsW_anti_of_queriesIn hA l hc.1 (.cons _ ρ) (by simpa [hx] using h.2)
      · exact compFitsW_anti_of_queriesIn hA r hc.2 (.cons _ ρ) (by simpa [hx] using h.2)⟩
  | _, _, .iter _ e body, hc, ρ, h =>
      ⟨h.1, h.2.1, fun j hj a ha =>
        let ⟨hva, hba⟩ := h.2.2 j hj a (wireEval_gsupp_congr A₁ A₂ hA (.iter j e body) hc ρ ▸ ha)
        ⟨hva, compFitsW_anti_of_queriesIn hA body hc (.cons a ρ) hba⟩⟩
  | _, _, .findM _ _ p, hc, ρ, h | _, _, .anyM _ _ p, hc, ρ, h | _, _, .mapM _ _ p, hc, ρ, h =>
      ⟨h.1, h.2.1, fun x hx => compFitsW_anti_of_queriesIn hA p hc (.cons x ρ) (h.2.2 x hx)⟩
  | _, _, .consumeFirstM _ _ p _, hc, ρ, h =>
      ⟨h.1, h.2.1, fun x hx =>
        ⟨compFitsW_anti_of_queriesIn hA p hc (.cons x ρ) (h.2.2 x hx).1, (h.2.2 x hx).2⟩⟩
  | _, _, .foldM _ l z f, hc, ρ, h =>
      ⟨h.1, h.2.1, h.2.2.1, fun j hj x hx a ha =>
        let ⟨hva, hfa⟩ := h.2.2.2 j hj x hx a (wireEval_gsupp_congr A₁ A₂ hA (.foldM j l z f) hc ρ ▸ ha)
        ⟨hva, compFitsW_anti_of_queriesIn hA f hc (.cons x (.cons a ρ)) hfa⟩⟩

private theorem dynX_eq_of_queriesIn {A₁ A₂ : AnsPred I} {W₁ W₂ : SiteD O I} {U : I.Tag → Prop}
    (hWf : W₁.f = W₂.f) (hWs : W₁.s = W₂.s) (hA : ∀ g, U g → ∀ x y, A₁ g x y ↔ A₂ g x y)
    (hWq : ∀ g, U g → ∀ x, W₁.q g x = W₂.q g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn U c → ∀ ρ : Env Γ,
      dynX A₁ W₁ c ρ = dynX A₂ W₂ c ρ
  | _, _, .ret _, _, _ => by simp only [dynX, hWf]
  | _, _, .sample _ _, _, _ => by simp only [dynX, hWf, hWs]
  | _, _, .query g e, hq, ρ => by simp only [dynX, hWf, hWq g hq (e.eval ρ)]
  | _, _, .bind c k, hc, ρ => by
      dsimp only [dynX]
      rw [dynX_eq_of_queriesIn hWf hWs hA hWq c hc.1 ρ, wireEval_gsupp_congr A₁ A₂ hA c hc.1 ρ]
      congr 2
      ext v
      exact exists_congr fun x => and_congr_right fun _ => by
        simp only [dynX_eq_of_queriesIn hWf hWs hA hWq k hc.2 (.cons x ρ)]
  | _, _, .ite b c d, hc, ρ => by
      simp only [dynX, hWf]
      cases b.eval ρ with
      | false => exact congrArg (_ + ·) (dynX_eq_of_queriesIn hWf hWs hA hWq d hc.2 ρ)
      | true => exact congrArg (_ + ·) (dynX_eq_of_queriesIn hWf hWs hA hWq c hc.1 ρ)
  | _, _, .caseOpt e n s, hc, ρ => by
      simp only [dynX, hWf]
      cases e.eval ρ with
      | none => exact congrArg (_ + ·) (dynX_eq_of_queriesIn hWf hWs hA hWq n hc.1 ρ)
      | some _ => exact congrArg (_ + ·) (dynX_eq_of_queriesIn hWf hWs hA hWq s hc.2 (.cons _ ρ))
  | _, _, .caseSum e l r, hc, ρ => by
      simp only [dynX, hWf]
      cases e.eval ρ with
      | inl _ => exact congrArg (_ + ·) (dynX_eq_of_queriesIn hWf hWs hA hWq l hc.1 (.cons _ ρ))
      | inr _ => exact congrArg (_ + ·) (dynX_eq_of_queriesIn hWf hWs hA hWq r hc.2 (.cons _ ρ))
  | _, _, .iter _ e body, hc, ρ => by
      simp only [dynX, hWf]
      congr 3
      ext v
      exact exists_congr fun k => and_congr_right fun _ => exists_congr fun a =>
        and_congr
          (show a ∈ gsupp I A₁ (wireEval (.iter k e body) ρ) ↔
              a ∈ gsupp I A₂ (wireEval (.iter k e body) ρ) by
            rw [wireEval_gsupp_congr A₁ A₂ hA (.iter k e body) hc ρ])
          (by rw [dynX_eq_of_queriesIn hWf hWs hA hWq body hc (.cons a ρ)])
  | _, _, .findM _ _ p, hc, ρ | _, _, .anyM _ _ p, hc, ρ | _, _, .mapM _ _ p, hc, ρ => by
      simp only [dynX, hWf]
      congr 2
      funext x
      exact dynX_eq_of_queriesIn hWf hWs hA hWq p hc (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, hc, ρ => by
      simp only [dynX, hWf]
      congr 2
      funext x
      exact congrArg (· + _) (dynX_eq_of_queriesIn hWf hWs hA hWq p hc (.cons x ρ))
  | _, _, .foldM _ l z f, hc, ρ => by
      simp only [dynX, hWf]
      congr 3
      ext v
      exact exists_congr fun k => and_congr_right fun _ => exists_congr fun x =>
        and_congr_right fun _ => exists_congr fun acc =>
          and_congr
            (show acc ∈ gsupp I A₁ (wireEval (.foldM k l z f) ρ) ↔
                acc ∈ gsupp I A₂ (wireEval (.foldM k l z f) ρ) by
              rw [wireEval_gsupp_congr A₁ A₂ hA (.foldM k l z f) hc ρ])
            (by rw [dynX_eq_of_queriesIn hWf hWs hA hWq f hc (.cons x (.cons acc ρ))])

end QuerySubsetBridge

end GenericHelpers

local macro "ev_simp" : tactic =>
  `(tactic| simp only [Expr.eval, eval_v0, eval_v1, eval_v2, eval_v3, eval_v4])
local macro "ev_use" t:term : tactic =>
  `(tactic| simpa only [Expr.eval, eval_v0, eval_v1, eval_v2, eval_v3, eval_v4] using $t)

private def isSpqrChainOp : AtomicSpqrKemOp → Bool
  | .spqrChainFromVn | .spqrChainAddEpoch | .spqrChainNextKey => true
  | _ => false

private def isE2EAllowedSpqrChainOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K_ml : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eOps ℓ zeroPqxdhPrims C K_ml decT encT).Op → Prop
  | .inl _ => True
  | .inr (.inr .spqrChainFromVn) | .inr (.inr .spqrChainAddEpoch)
  | .inr (.inr .spqrChainNextKey) => True
  | .inr (.inr _) | .inr (.inl _) => False

/-! ## §3. Shared `CryptoSOKCtx` Parameterized Engine -/

/-- Bundled cryptographic `SessOK` regime context unifying all internal SPQR, wire/curve, and
snapshot-decryption proofs under a single parameterized record. -/
private structure CryptoSOKCtx (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K_ml : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {ιW : Type} (W : OracleSpec ιW) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) where
  hw64 : 64 ≤ w
  hw192 : w ≤ 192
  hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512
  hℓ : ℓ < 10 ^ 6
  A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))
  qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
  hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc

section CryptoSOKImpl

set_option linter.unusedSectionVars false

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type}
  {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "aOps" => atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam
local notation "sTbl" => sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam
local notation "sLiftC" =>
  liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) sTbl (ptStbl ℓ Pt W I)
local notation "sBaseI" => sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "lReE" => liftSessReE C K_ml Dh encPt encT decT lam I
local notation "lReC" => liftSessReC C K_ml Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "eOps" => e2eOps ℓ zeroPqxdhPrims C K_ml decT encT
local notation "csLiftE" => liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)
local notation "csLiftCE" => liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)

local notation "CCtx" => CryptoSOKCtx ℓ w Pt C K_ml Dh encPt encT decT lam W I
local notation "EU8" => Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.U8 (ℓ := ℓ)
local notation "EU32" => Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.U32 (ℓ := ℓ)
local notation "EU64" => Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.U64 (ℓ := ℓ)
local notation "EBV256" => Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV256 (ℓ := ℓ)
local notation "EBV512" => Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV512 (ℓ := ℓ)
local notation "EB" => Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.B (ℓ := ℓ)
local notation "EVnT" => Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrVnT (ℓ := ℓ)
local notation "EChainT" => Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrChainT (ℓ := ℓ)
local notation "EPartsT" =>
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrStatePartsT (ℓ := ℓ)

private theorem CryptoSOKCtx.hw0 (ctx : CCtx) : 0 < w := by
  have := ctx.hw64
  omega

private theorem CryptoSOKCtx.hPt768 (ctx : CCtx) : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 :=
  fun p => (ctx.hPt p).trans (by decide)

private theorem CryptoSOKCtx.fits64 (ctx : CCtx) {n : ℕ} (hn : n < 2 ^ 64) : Fits w n :=
  lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) ctx.hw64)

private noncomputable abbrev CryptoSOKCtx.WD (ctx : CCtx) := WD16 ctx.hw0 ctx.qc

private abbrev CryptoSOKCtx.OK (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig} :=
  SOKw ctx.A ctx.WD (Γ := Γ) (t := t)

private abbrev CryptoSOKCtx.lE (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig} :=
  lReE ctx.hw0 (Γ := Γ) (t := t)

private abbrev CryptoSOKCtx.lC (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig} :=
  lReC ctx.hw0 (Γ := Γ) (t := t)

private abbrev CryptoSOKCtx.PE (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig} :=
  PureE (O := aOps) (w := w) sEnc ctx.WD.f (Γ := Γ) (t := t)

@[local simp] private theorem ty_io_bytes (bw : ℕ+) (bs : Bytes) :
    (B (ℓ := ℓ) (Pt := Pt) bw).io bs = (bs.length + 31) / 32 + 1 := rfl

private theorem eval_lift_v0 {a : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} :
    ∀ ρ : Env (liftCtx (Pt := Pt) (a :: Γ)), (csLiftE (.v0 : Expr eOps (a :: Γ) a)).eval ρ = envHd ρ
  | .cons _ _ => rfl
private theorem eval_lift_v1 {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} :
    ∀ ρ : Env (liftCtx (Pt := Pt) (a :: b :: Γ)),
      (csLiftE (.v1 : Expr eOps (a :: b :: Γ) b)).eval ρ = envHd (envTl ρ)
  | .cons _ (.cons _ _) => rfl
private theorem eval_lift_v2 {a b c : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} :
    ∀ ρ : Env (liftCtx (Pt := Pt) (a :: b :: c :: Γ)),
      (csLiftE (.v2 : Expr eOps (a :: b :: c :: Γ) c)).eval ρ = envHd (envTl (envTl ρ))
  | .cons _ (.cons _ (.cons _ _)) => rfl
private theorem eval_lift_v3 {a b c d : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} :
    ∀ ρ : Env (liftCtx (Pt := Pt) (a :: b :: c :: d :: Γ)),
      (csLiftE (.v3 : Expr eOps (a :: b :: c :: d :: Γ) d)).eval ρ =
        envHd (envTl (envTl (envTl ρ)))
  | .cons _ (.cons _ (.cons _ (.cons _ _))) => rfl
private theorem eval_lift_v4 {a b c d e : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} :
    ∀ ρ : Env (liftCtx (Pt := Pt) (a :: b :: c :: d :: e :: Γ)),
      (csLiftE (.v4 : Expr eOps (a :: b :: c :: d :: e :: Γ) e)).eval ρ =
        envHd (envTl (envTl (envTl (envTl ρ))))
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => rfl
private theorem eval_lift_v5 {a b c d e f : Ty (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} :
    ∀ ρ : Env (liftCtx (Pt := Pt) (a :: b :: c :: d :: e :: f :: Γ)),
      (csLiftE (.v5 : Expr eOps (a :: b :: c :: d :: e :: f :: Γ) f)).eval ρ =
        envHd (envTl (envTl (envTl (envTl (envTl ρ)))))
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))) => rfl

local macro "lev_simp" : tactic =>
  `(tactic| simp only [liftExpr, Expr.eval, eval_lift_v0, eval_lift_v1, eval_lift_v2,
    eval_lift_v3, eval_lift_v4, eval_lift_v5])
local macro "lev_use" t:term : tactic =>
  `(tactic| simpa only [liftExpr, Expr.eval, eval_lift_v0, eval_lift_v1, eval_lift_v2,
    eval_lift_v3, eval_lift_v4, eval_lift_v5] using $t)

/-! ### §3A. Primitive Query Combinators & `SessOK` Control Rules -/

local macro "rw_primOp_lift" ctx:term:max g1:term:max e:term:max a:term:max : tactic =>
  `(tactic| (
    dsimp only [CryptoSOKCtx.lE]
    rw [show lReE ($ctx).hw0 $e = .bind (lReE ($ctx).hw0 $a)
        (.bind (Comp.query (I := reSampI sBaseI (sReFn ($ctx).hw0)) (.inl $g1) .v0) (.ret .v0)) from
      congrArg (reSampC _) (dropSamplePtC_eq_poly
        (J := sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
        (c₂ := .bind (sLiftC (.ret $a))
          (.bind (Comp.query (I := withAtomicSmp
            (sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) (.inl $g1) .v0) (.ret .v0)))
        rfl _ (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I sTbl (.ret $a), rfl⟩))]))

private def symOpExtra : AtomicSymOp → ℕ
  | .hmacSha256Op k => 2 * bits k.1
  | _ => 0

private theorem CryptoSOKCtx.noGrow (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} (e : Expr aOps Γ t)
    (hng : noGrowE e = true := by rfl)
    (hpost : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → Q ρ (e.eval ρ)) :
    ctx.OK P (ctx.lE e) Q 0 :=
  noGrow_sessOK e hng hpost

private theorem CryptoSOKCtx.noGrowT (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig}
    {P : Env Γ → Prop} (e : Expr aOps Γ t) (hng : noGrowE e = true := by rfl) :
    ctx.OK P (ctx.lE e) (fun _ _ => True) 0 :=
  ctx.noGrow e hng fun _ _ _ => trivial

private theorem CryptoSOKCtx.retQF (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {e : Expr aOps Γ t} {B : ℕ}
    (hq : qFree sTbl e = true)
    (h : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → ctx.PE e ρ (Q ρ) B) :
    ctx.OK P (ctx.lE e) Q B := by
  dsimp only [CryptoSOKCtx.lE]
  rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I ctx.hw0 e hq]
  exact SessOK.ret ctx.A ctx.WD (fun ρ hp hρ => (h ρ hp hρ).1)
    (fun ρ hp hρ => (h ρ hp hρ).2.1) (fun ρ hp hρ => (h ρ hp hρ).2.2)

private theorem CryptoSOKCtx.retCQF (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {e : Expr aOps Γ t} {B : ℕ}
    (hq : qFree sTbl e = true)
    (h : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → ctx.PE e ρ (Q ρ) B) :
    ctx.OK P (ctx.lC (.ret e)) Q B :=
  ctx.retQF hq h

private theorem CryptoSOKCtx.noneOK' (ctx : CCtx) {Γ : List (Ty sSig)} {a : Ty sSig}
    {P : Env Γ → Prop} {Q : Env Γ → Option a.denote → Prop} {B : ℕ}
    (hQ : ∀ ρ, P ρ → Q ρ none) :
    ctx.OK P (ctx.lE (.none : Expr _ Γ (.opt a))) Q B :=
  (ctx.noGrow .none rfl fun ρ hp _ => hQ ρ hp) <~ Nat.zero_le B

private theorem CryptoSOKCtx.noneOK (ctx : CCtx) {Γ : List (Ty sSig)} {a : Ty sSig}
    {P : Env Γ → Prop} {R : Env Γ → a.denote → Prop} {B : ℕ} :
    ctx.OK P (ctx.lE (.none : Expr _ Γ (.opt a))) (fun ρ y => ∀ o, y = some o → R ρ o) B :=
  ctx.noneOK' fun _ _ _ h => nomatch h

/-- Shared primitive-op `SessOK` wrapper unifying `spqrOp8M`, `symOpTrue`, and `ptDecOK`. -/
private theorem CryptoSOKCtx.primOp_lay_sessOK (ctx : CCtx)
    (g₁ : { o // (sTbl o).isSome = true }) (so : SessOp)
    (htag : sessOpOfBaseTag (I := I) (.inl g₁) = some so) (qbits Kmax Bmax : ℕ)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} {a : Expr aOps Γ ((sBaseI).dom (.inl g₁))}
    {Q : Env Γ → ((sBaseI).cod (.inl g₁)).denote → Prop} {Ba : ℕ}
    (ha : ctx.OK P (ctx.lE a) (fun _ va =>
      (layEnc sEnc (sLayPt ℓ Pt _ (dom_noTbl_of_primTag (I := I) g₁)) va).length ≤ qbits) Ba)
    (hK : sLayPtK ((sBaseI).cod (.inl g₁)) ≤ Kmax)
    (hQ : ∀ ρ y, P ρ →
      (layEnc sEnc (sLayPt ℓ Pt _ (adm_noTbl _ (cod_adm_of_primTag (I := I) g₁))) y).length ≤
        sessOpAnsCap ℓ so → Q ρ y)
    (hB : Ba + (primQuerySlope g₁ * (24 + primHmacTagExtra g₁ + qbits) +
      (Kmax + 2) * sessOpAnsCap ℓ so + Kmax + w + 33000) ≤ Bmax) :
    ctx.OK P (.bind (ctx.lE a) (.bind (Comp.query (I := reSampI sBaseI (sReFn ctx.hw0)) (.inl g₁) .v0)
      (.ret .v0))) Q Bmax := by
  have hcapFits : Fits w (sessOpAnsCap ℓ so) := ctx.fits64 (lt_of_le_of_lt (sessOpAnsCap_le_primCap ℓ so)
    (by
      have := ctx.hℓ
      omega))
  have hq := SessOK.query (w := w) (enc := sEnc) (I := reSampI sBaseI (sReFn ctx.hw0))
    (A := ctx.A) (W := ctx.WD) (.inl g₁) .v0 (Be := 0)
    (Bq := primQuerySlope g₁ * (24 + primHmacTagExtra g₁ + qbits) +
      (Kmax + 2) * sessOpAnsCap ℓ so + Kmax + w + 33000)
    (P := fun ρ' => P (envTl ρ') ∧
      (layEnc sEnc (sLayPt ℓ Pt _ (dom_noTbl_of_primTag (I := I) g₁)) (envHd ρ')).length ≤ qbits)
    (Q := fun ρ' y => Q (envTl ρ') y)
    (fun ρ' hp' _ => by
      rcases ρ' with _ | ⟨x, ρ0⟩
      have hxq := ctx.hCrypto.xq_prim g₁ qbits x hp'.2
      rw [htag] at hxq
      have hm := Nat.mul_le_mul_right (sessOpAnsCap ℓ so) (Nat.add_le_add_right hK 2)
      dsimp only [CryptoSOKCtx.WD, spqrSiteD1600, SiteD.ofSize] at hK hxq hm ⊢
      exact ⟨trivial, le_rfl, by
        change ctx.qc.XQ (.inl g₁) x + 6 ≤ _
        omega⟩)
    (fun ρ' hp' _ y hy => by
      rcases ρ' with _ | ⟨x, ρ0⟩
      obtain ⟨hlay, hnl⟩ := ctx.hCrypto.ans_prim g₁ x y hy
      rw [htag] at hlay
      exact ⟨valFitsW_of_sat sEnc w _ _ y
        (caps_primAnsShp ctx.hw64 ctx.hℓ hcapFits (Nat.two_pow_pos w) _)
        (sat_primAnsShp_of_layEnc ctx.hPt768 _ (cod_adm_of_primTag (I := I) g₁) y hlay hnl),
        hQ _ y hp'.1 hlay⟩)
  exact (SessOK.bind ha (SessOK.bind hq (SessOK.ret ctx.A ctx.WD (e := .v0) (B := 0)
    (fun _ _ _ => trivial) (fun ρ'' hp'' _ => eval_v0 ρ'' ▸ hp''.2) (fun _ _ _ => le_rfl)))) <~ (by
    simpa only [Nat.zero_add, Nat.add_zero] using hB)

/-- Shared `SessOK` wrapper for the three `8 MiB`-capped SPQR braid/negotiate ops. -/
private theorem CryptoSOKCtx.spqrOp8M (ctx : CCtx) (o : AtomicSpqrKemOp)
    (qbits Kmax B0 : ℕ) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {Q : Env Γ → (o.cod ℓ Pt).denote → Prop} {a : Expr aOps Γ (o.dom ℓ Pt)}
    (hng : noGrowE a = true := by rfl)
    (hdom : ∀ ρ, P ρ →
      (layEnc sEnc (sLayPt ℓ Pt (o.dom ℓ Pt)
        (dom_noTbl_of_primTag (I := I) (⟨.inr o, rfl⟩ : { op // (sTbl op).isSome = true })))
        (a.eval ρ)).length ≤ qbits)
    (hQ : ∀ ρ y, P ρ →
      (layEnc sEnc (sLayPt ℓ Pt (o.cod ℓ Pt) (adm_noTbl _ (spqrCod_adm o))) y).length ≤ 2 ^ 23 →
      Q ρ y)
    (hB : 97 * (24 + qbits) + (Kmax + 2) * 8388608 + Kmax + 33000 ≤ B0)
    (hcap : sessOpAnsCap ℓ (.spqr o) = 2 ^ 23 := by rfl)
    (hK : sLayPtK (o.cod ℓ Pt) ≤ Kmax := by
      dsimp only [AtomicSpqrKemOp.cod, sLayPtK, B, U64, BV256]
      decide)
    (hslope : primQuerySlope (⟨.inr o, rfl⟩ : { op // (sTbl op).isSome = true }) = 97 := by rfl)
    (hhex : primHmacTagExtra (⟨.inr o, rfl⟩ : { op // (sTbl op).isSome = true }) = 0 := by rfl) :
    ctx.OK P (ctx.lE (sessSpqrKemOp o a)) Q (w + B0) := by
  let g₁ : { op // (sTbl op).isSome = true } := ⟨.inr o, rfl⟩
  rw_primOp_lift ctx g₁ (sessSpqrKemOp o a) a
  refine ctx.primOp_lay_sessOK g₁ (.spqr o) rfl qbits Kmax (w + B0)
    (ctx.noGrow a hng fun ρ hp _ => hdom ρ hp) hK (fun ρ y hp hy => hQ ρ y hp (hcap ▸ hy)) ?_
  rw [hslope, hhex, hcap]
  exact (Nat.le_of_eq (by ring)).trans (Nat.add_le_add_left hB w)

private theorem CryptoSOKCtx.symOpTrue (ctx : CCtx) (o : AtomicSymOp)
    (sh : Shp (o.dom ℓ Pt)) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {a : Expr aOps Γ (o.dom ℓ Pt)} {Ba Bmax : ℕ}
    (ha : ctx.OK P (ctx.lE a) (fun _ va => SatE (o.dom ℓ Pt) sh va) Ba)
    (hB : Ba + (97 * (24 + symOpExtra o + tyDomBits (o.dom ℓ Pt) sh) +
        632 * sessOpAnsCap ℓ (.sym o) + w + 33630) ≤ Bmax) :
    ctx.OK P (ctx.lE (sessSymOp o a)) (fun _ _ => True) Bmax := by
  let g₁ : { op // (sTbl op).isSome = true } := ⟨.inl (.inl (.inl (.inr (.inr o)))), rfl⟩
  rw_primOp_lift ctx g₁ (sessSymOp o a) a
  refine ctx.primOp_lay_sessOK g₁ (.sym o) rfl (tyDomBits (o.dom ℓ Pt) sh) 630 Bmax
    (ha.conseq (fun _ h => h) (fun _ va _ hva =>
      layEnc_len_le_tyDomBits (o.dom ℓ Pt) (dom_noTbl_of_primTag (I := I) g₁) sh va hva) le_rfl)
    (by
      change sLayPtK (o.cod ℓ Pt) ≤ 630
      cases o
      all_goals
        dsimp only [AtomicSymOp.cod, B, BV128, BV256, PK, PlainT, U32, sLayPtK]
        decide) (fun _ _ _ _ => trivial) (by
      rw [show primQuerySlope g₁ = 97 from rfl,
        show primHmacTagExtra g₁ = symOpExtra o by
          cases o
          all_goals rfl]
      exact (Nat.le_of_eq (by ring)).trans hB)

private theorem CryptoSOKCtx.symOp1024 (ctx : CCtx) (o : AtomicSymOp) (sh : Shp (o.dom ℓ Pt))
    (hcap : sessOpAnsCap ℓ (.sym o) = 1024 := by rfl) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {a : Expr aOps Γ (o.dom ℓ Pt)} {Ba Bmax : ℕ}
    (ha : ctx.OK P (ctx.lE a) (fun _ va => SatE (o.dom ℓ Pt) sh va) Ba)
    (hB : Ba + 97 * (24 + symOpExtra o + tyDomBits (o.dom ℓ Pt) sh) + w + 680798 ≤ Bmax) :
    ctx.OK P (ctx.lE (sessSymOp o a)) (fun _ _ => True) Bmax :=
  ctx.symOpTrue o sh ha (by
    rw [hcap]
    exact (Nat.le_of_eq (by ring)).trans hB)

private theorem CryptoSOKCtx.ptDecOK (ctx : CCtx) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {a : Expr aOps Γ PK} {Ba : ℕ} (ha : ctx.OK P (ctx.lE a) (fun _ va => SatE PK (2, 256) va) Ba) :
    ctx.OK P (ctx.lE (sessPtDecOp .ptDecPk a)) (fun _ y => SatE (.opt PtT) (1, 768) y)
      (Ba + w + 800000) := by
  let g₁ : { op // (sTbl op).isSome = true } := ⟨.inl (.inr (.inl .ptDecPk)), rfl⟩
  rw_primOp_lift ctx g₁ (sessPtDecOp .ptDecPk a) a
  exact ctx.primOp_lay_sessOK g₁ .ptDec rfl (tyDomBits (PK (ℓ := ℓ) (Pt := Pt)) (2, 256)) 600
    (Ba + w + 800000)
    (ha.conseq (fun _ h => h) (fun _ va _ hva =>
      layEnc_len_le_tyDomBits _ (dom_noTbl_of_primTag (I := I) g₁) (2, 256) va hva) le_rfl)
    (by
      change sLayPtK (Ty.opt (PtT (ℓ := ℓ) (Pt := Pt))) ≤ 600
      dsimp only [sLayPtK, PtT]
      decide)
    (fun _ y _ _ => sat_primAnsShp_of_isFixedShpTy ctx.hPt768 (.opt PtT) rfl y) (by
      have hdom : tyDomBits (PK (ℓ := ℓ) (Pt := Pt)) (2, 256) ≤ 1000 := by
        dsimp only [tyDomBits, PK, B]
        decide
      change Ba + (97 * (24 + 0 + tyDomBits (PK (ℓ := ℓ) (Pt := Pt)) (2, 256)) +
        602 * 1024 + 600 + w + 33000) ≤ Ba + w + 800000
      omega)

private theorem CryptoSOKCtx.bindC (ctx : CCtx) {Γ : List (Ty sSig)} {a b : Ty sSig}
    {P : Env Γ → Prop} {R : Env Γ → a.denote → Prop} {Q : Env Γ → b.denote → Prop}
    {c : Comp aOps (withAtomicSmp I) Γ a} {k : Comp aOps (withAtomicSmp I) (a :: Γ) b}
    {B₁ B₂ B : ℕ} (hc : ctx.OK P (ctx.lC c) R B₁)
    (hk : ctx.OK (fun ρ' => P (envTl ρ') ∧ R (envTl ρ') (envHd ρ')) (ctx.lC k)
      (fun ρ' y => Q (envTl ρ') y) B₂) (hB : B₁ + B₂ ≤ B) :
    ctx.OK P (ctx.lC (.bind c k)) Q B := by
  dsimp only [CryptoSOKCtx.lC]
  rw [liftSessReC_bind]
  exact (SessOK.bind hc hk) <~ hB

private theorem CryptoSOKCtx.bindNG (ctx : CCtx) {Γ : List (Ty sSig)} {a b : Ty sSig}
    {P : Env Γ → Prop} {R : Env Γ → a.denote → Prop} {Q : Env Γ → b.denote → Prop}
    {e : Expr aOps Γ a} {k : Comp aOps (withAtomicSmp I) (a :: Γ) b} {B : ℕ}
    (hng : noGrowE e = true := by rfl) (hR : ∀ ρ, P ρ → R ρ (e.eval ρ))
    (hk : ctx.OK (fun ρ' => P (envTl ρ') ∧ R (envTl ρ') (envHd ρ')) (ctx.lC k)
      (fun ρ' y => Q (envTl ρ') y) B) :
    ctx.OK P (ctx.lC (.bind (.ret e) k)) Q B :=
  ctx.bindC (ctx.noGrow e hng fun ρ hp _ => hR ρ hp) hk (Nat.zero_add B).le

private theorem CryptoSOKCtx.iteC (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {b : Expr aOps Γ .bool}
    {c d : Comp aOps (withAtomicSmp I) Γ t} {Bb Bt B : ℕ} (hq : qFree sTbl b = true)
    (hb : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → ctx.PE b ρ (fun _ => True) Bb)
    (ht : ctx.OK (fun ρ => P ρ ∧ b.eval ρ = true) (ctx.lC c) Q Bt)
    (hf : ctx.OK (fun ρ => P ρ ∧ b.eval ρ = false) (ctx.lC d) Q Bt) (hB : Bb + Bt ≤ B) :
    ctx.OK P (ctx.lC (.ite b c d)) Q B := by
  dsimp only [CryptoSOKCtx.lC]
  rw [liftSessReC_ite_qFree C K_ml Dh encPt encT decT lam I ctx.hw0 b c d hq]
  exact (SessOK.ite (fun ρ hp hρ => ⟨(hb ρ hp hρ).1, (hb ρ hp hρ).2.2⟩) ht hf) <~ hB

private theorem CryptoSOKCtx.iteC_none (ctx : CCtx) {Γ : List (Ty sSig)} {a : Ty sSig}
    {P : Env Γ → Prop} {R : Env Γ → a.denote → Prop} {b : Expr aOps Γ .bool}
    {d : Comp aOps (withAtomicSmp I) Γ (.opt a)} {Bb Bt B : ℕ} (hq : qFree sTbl b = true)
    (hb : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → ctx.PE b ρ (fun _ => True) Bb)
    (hf : ctx.OK (fun ρ => P ρ ∧ b.eval ρ = false) (ctx.lC d)
      (fun ρ y => ∀ o, y = some o → R ρ o) Bt) (hB : Bb + Bt ≤ B) :
    ctx.OK P (ctx.lC (.ite b (.ret .none) d)) (fun ρ y => ∀ o, y = some o → R ρ o) B :=
  ctx.iteC hq hb ctx.noneOK hf hB

private theorem CryptoSOKCtx.caseOptC (ctx : CCtx) {Γ : List (Ty sSig)} {a b : Ty sSig}
    {P : Env Γ → Prop} {Q : Env Γ → b.denote → Prop} (Qa : Env Γ → a.denote → Prop)
    {e : Expr aOps Γ (.opt a)} {n : Comp aOps (withAtomicSmp I) Γ b}
    {s : Comp aOps (withAtomicSmp I) (a :: Γ) b} {Be Bn B : ℕ} (hq : qFree sTbl e = true)
    (he : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → ctx.PE e ρ (fun v => ∀ x, v = some x → Qa ρ x) Be)
    (hn : ctx.OK (fun ρ => P ρ ∧ e.eval ρ = none) (ctx.lC n) Q Bn)
    (hs : ctx.OK (fun ρ' => (P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ')) ∧
      Qa (envTl ρ') (envHd ρ')) (ctx.lC s) (fun ρ' y => Q (envTl ρ') y) Bn) (hB : Be + Bn ≤ B) :
    ctx.OK P (ctx.lC (.caseOpt e n s)) Q B := by
  dsimp only [CryptoSOKCtx.lC]
  rw [liftSessReC_caseOpt_qFree C K_ml Dh encPt encT decT lam I ctx.hw0 e n s hq]
  exact (SessOK.caseOpt (Qa := fun ρ x => e.eval ρ = some x ∧ Qa ρ x)
    (fun ρ hp hρ =>
      let ⟨hf, hqa, hw⟩ := he ρ hp hρ
      ⟨hf, hw, fun x hx => ⟨hx, hqa x hx⟩⟩) hn
    (hs.conseq (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) (fun _ _ _ h => h) le_rfl)) <~ hB

private theorem CryptoSOKCtx.caseOptNGNone (ctx : CCtx) {Γ : List (Ty sSig)} {a b : Ty sSig}
    {P : Env Γ → Prop} {R : Env Γ → b.denote → Prop} (Qa : Env Γ → a.denote → Prop)
    {e : Expr aOps Γ (.opt a)} {s : Comp aOps (withAtomicSmp I) (a :: Γ) (.opt b)} {B : ℕ}
    (hng : noGrowE e = true := by rfl)
    (hQa : ∀ ρ, P ρ → ∀ x, e.eval ρ = some x → Qa ρ x)
    (hs : ctx.OK (fun ρ' => (P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ')) ∧
      Qa (envTl ρ') (envHd ρ')) (ctx.lC s) (fun ρ' y => ∀ o, y = some o → R (envTl ρ') o) B) :
    ctx.OK P (ctx.lC (.caseOpt e (.ret .none) s)) (fun ρ y => ∀ o, y = some o → R ρ o) B :=
  ctx.caseOptC Qa (Be := 0) (Bn := B) (qFree_of_exprNoOp _ e (noOpE_of_noGrowE _ hng))
    (fun ρ hp _ => PureE.noGrow hng (hQa ρ hp)) (ctx.noneOK) hs (Nat.zero_add B).le

private theorem CryptoSOKCtx.bindOptProjNone (ctx : CCtx) {Γ : List (Ty sSig)} {a b d : Ty sSig}
    {P : Env Γ → Prop} {Ra : Env Γ → a.denote → Prop} {Qb : Env (a :: Γ) → b.denote → Prop}
    {R : Env Γ → d.denote → Prop}
    {c : Comp aOps (withAtomicSmp I) Γ a} {proj : Expr aOps (a :: Γ) (.opt b)}
    {s : Comp aOps (withAtomicSmp I) (b :: a :: Γ) (.opt d)} {B₁ B₂ B : ℕ}
    (hng : noGrowE proj = true := by rfl) (hc : ctx.OK P (ctx.lC c) Ra B₁)
    (hQb : ∀ ρ₁, P (envTl ρ₁) → Ra (envTl ρ₁) (envHd ρ₁) → ∀ x, proj.eval ρ₁ = some x → Qb ρ₁ x)
    (hs : ctx.OK (fun ρ₂ => ((P (envTl (envTl ρ₂)) ∧ Ra (envTl (envTl ρ₂)) (envHd (envTl ρ₂))) ∧
      proj.eval (envTl ρ₂) = some (envHd ρ₂)) ∧ Qb (envTl ρ₂) (envHd ρ₂))
      (ctx.lC s) (fun ρ₂ y => ∀ o, y = some o → R (envTl (envTl ρ₂)) o) B₂)
    (hB : B₁ + B₂ ≤ B) :
    ctx.OK P (ctx.lC (.bind c (.caseOpt proj (.ret .none) s)))
      (fun ρ y => ∀ o, y = some o → R ρ o) B :=
  ctx.bindC hc (ctx.caseOptNGNone Qb hng (fun ρ₁ hp₁ => hQb ρ₁ hp₁.1 hp₁.2) hs) hB

private theorem CryptoSOKCtx.bindOptNone (ctx : CCtx) {Γ : List (Ty sSig)} {a d : Ty sSig}
    {P : Env Γ → Prop} {Qa : a.denote → Prop} {R : Env Γ → d.denote → Prop}
    {c : Comp aOps (withAtomicSmp I) Γ (.opt a)}
    {s : Comp aOps (withAtomicSmp I) (a :: .opt a :: Γ) (.opt d)} {B₁ B₂ B : ℕ}
    (hc : ctx.OK P (ctx.lC c) (fun _ y => ∀ x, y = some x → Qa x) B₁)
    (hs : ctx.OK (fun ρ₂ => ((P (envTl (envTl ρ₂)) ∧ ∀ x, envHd (envTl ρ₂) = some x → Qa x) ∧
      envHd (envTl ρ₂) = some (envHd ρ₂)) ∧ Qa (envHd ρ₂))
      (ctx.lC s) (fun ρ₂ y => ∀ o, y = some o → R (envTl (envTl ρ₂)) o) B₂)
    (hB : B₁ + B₂ ≤ B) :
    ctx.OK P (ctx.lC (.bind c (.caseOpt .v0 (.ret .none) s)))
      (fun ρ y => ∀ o, y = some o → R ρ o) B :=
  ctx.bindOptProjNone (Qb := fun _ x => Qa x) rfl hc
    (fun ρ₁ _ h => eval_v0 ρ₁ ▸ h)
    (hs.conseq (fun ρ₂ h => by simpa only [eval_v0] using h) (fun _ _ _ h => h) le_rfl) hB

private theorem orElseOptE_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {α : Ty sSig}
    {P : Env Γ → Prop} {x y : Expr aOps Γ (.opt α)} {Qα : Env Γ → α.denote → Prop} {Bx By : ℕ}
    (hx : ctx.OK P (ctx.lE x) (fun ρ r => ∀ v, r = some v → Qα ρ v) Bx)
    (hy : ctx.OK P (ctx.lE y) (fun ρ r => ∀ v, r = some v → Qα ρ v) By) :
    ctx.OK P (ctx.lE (orElseOptE x y)) (fun ρ r => ∀ v, r = some v → Qα ρ v) (Bx + By) :=
  liftSessReE_caseOpt_sessOK hx hy
    ((ctx.noGrow (.some .v0) rfl fun ρ' hp' _ _ hv => by
      rw [Expr.eval, eval_v0] at hv
      exact Option.some.inj hv ▸ hp'.2) <~ Nat.zero_le By)

/-! ### §3B. `SpkLiftCtx` Bridge, Pure-Op Helpers, & `findSomeOptB` -/

@[local simp] private theorem hlcBind {Δ a b} (c : Comp eOps (emptyE2EIface (withAtomicSmp I)) Δ a)
    (k : Comp _ _ (a :: Δ) b) : csLiftCE (.bind c k) = .bind (csLiftCE c) (csLiftCE k) := rfl
@[local simp] private theorem hlcRet {Δ a} (x : Expr eOps Δ a) :
    csLiftCE (.ret x) = .ret (csLiftE x) := rfl
@[local simp] private theorem hlcIte {Δ a} (b : Expr eOps Δ .bool)
    (t f : Comp _ (emptyE2EIface (withAtomicSmp I)) Δ a) :
    csLiftCE (.ite b t f) = .ite (csLiftE b) (csLiftCE t) (csLiftCE f) := rfl
@[local simp] private theorem hlcOpt {Δ a b} (x : Expr eOps Δ (.opt a))
    (n : Comp _ (emptyE2EIface (withAtomicSmp I)) Δ b) (s : Comp _ _ (a :: Δ) b) :
    csLiftCE (.caseOpt x n s) = .caseOpt (csLiftE x) (csLiftCE n) (csLiftCE s) := rfl
@[local simp] private theorem hleV0 {Δ a} :
    csLiftE (.v0 : Expr eOps (a :: Δ) a) = .v0 := rfl
@[local simp] private theorem hleNone {Δ a} :
    csLiftE (.none : Expr eOps Δ (.opt a)) = .none := rfl

private theorem layEnc_opt_some {t : Ty sSig} {l : Lay t} (x : t.denote) :
    layEnc sEnc (.opt l) (some x) = true :: layEnc sEnc l x := by
  rw [layEnc]

private theorem queriesIn_dropSamplePtC_local {O : Ops sSig} {ι : Type} {T : OracleSpec ι}
    {J : Iface sSig T} (U : J.Tag → Prop) :
    ∀ {Γ : List (Ty sSig)} {t : Ty sSig} (c : Comp O (withAtomicSmp J) Γ t)
      (h : noSamp isSamplePt c = true),
      QueriesIn (I := withAtomicSmp J) U c → QueriesIn (I := withBaseSmp J) U (dropSamplePtC c h)
  | _, _, .ret _, _, _ => trivial
  | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, _, _ => by
      rcases s with _ | _ | (_ | _ | _ | _)
      all_goals trivial
  | _, _, .bind c k, h, hc | _, _, .ite _ c k, h, hc | _, _, .caseOpt _ c k, h, hc
  | _, _, .caseSum _ c k, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨queriesIn_dropSamplePtC_local U c h.1 hc.1,
        queriesIn_dropSamplePtC_local U k h.2 hc.2⟩
  | _, _, .iter _ _ b, h, hc | _, _, .findM _ _ b, h, hc | _, _, .anyM _ _ b, h, hc
  | _, _, .mapM _ _ b, h, hc | _, _, .consumeFirstM _ _ b _, h, hc
  | _, _, .foldM _ _ _ b, h, hc => queriesIn_dropSamplePtC_local U b h hc

private def isSpqrChainTag (g : (sBaseI).Tag) : Bool :=
  match g with
  | .inl ⟨.inr o, _⟩ => isSpqrChainOp o
  | _ => false

private theorem compOps_spqrChainOps_of_e2e :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr eOps Γ t),
      ExprOps (isE2EAllowedSpqrChainOp (Pt := Pt)) e →
      ExprOps (fun o => ∀ (h : (sTbl o).isSome = true),
        isSpqrChainTag (I := I) (.inl ⟨o, h⟩) = true) (csLiftE e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op o a, ho => by
      have iha := compOps_spqrChainOps_of_e2e a ho.2
      rcases o with p | (_ | c)
      · cases p
        all_goals exact ⟨(fun h => nomatch h), iha⟩
      · exact ho.1.elim
      · cases c with
        | spqrChainFromVn | spqrChainAddEpoch | spqrChainNextKey => exact ⟨fun _ => rfl, iha⟩
        | _ => exact ho.1.elim
  | _, _, .mulK _ a, ho | _, _, .divK _ a, ho | _, _, .modK _ a, ho | _, _, .not a, ho
  | _, _, .fst a, ho | _, _, .snd a, ho | _, _, .inl a, ho | _, _, .inr a, ho
  | _, _, .some a, ho | _, _, .len a, ho | _, _, .tconst a, ho =>
      compOps_spqrChainOps_of_e2e a ho
  | _, _, .add a b, ho | _, _, .sub a b, ho | _, _, .lt a b, ho | _, _, .eqN a b, ho
  | _, _, .and a b, ho | _, _, .pair a b, ho | _, _, .cons a b, ho | _, _, .take a b, ho
  | _, _, .appendL _ a b, ho | _, _, .findB _ a b, ho | _, _, .anyB _ a b, ho
  | _, _, .mapB _ a b, ho | _, _, .tget a b, ho | _, _, .letE a b, ho =>
      ⟨compOps_spqrChainOps_of_e2e a ho.1, compOps_spqrChainOps_of_e2e b ho.2⟩
  | _, _, .ite a b c, ho | _, _, .caseOpt a b c, ho | _, _, .caseSum a b c, ho
  | _, _, .foldrB _ a b c, ho | _, _, .tset a b c, ho =>
      ⟨compOps_spqrChainOps_of_e2e a ho.1, compOps_spqrChainOps_of_e2e b ho.2.1,
       compOps_spqrChainOps_of_e2e c ho.2.2⟩

private theorem queriesIn_liftC_csLiftCE :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp eOps (emptyE2EIface (withAtomicSmp I)) Γ t),
      CompOps (isE2EAllowedSpqrChainOp (Pt := Pt)) c →
      QueriesIn (I := withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) sTbl (ptStbl ℓ Pt W I))
        (fun g => isSpqrChainTag (I := I) g = true) (sLiftC (csLiftCE c))
  | _, _, .ret e, ho => queriesIn_liftE (csLiftE e) (compOps_spqrChainOps_of_e2e e ho)
  | _, _, .bind c k, ho => ⟨queriesIn_liftC_csLiftCE c ho.1, queriesIn_liftC_csLiftCE k ho.2⟩
  | _, _, .sample s _, _ => s.elim
  | _, _, .query g _, _ => g.elim
  | _, _, .ite b c d, ho | _, _, .caseOpt b c d, ho | _, _, .caseSum b c d, ho => by
      simp only [liftCompEmpty, liftC]
      split_ifs
      · exact ⟨queriesIn_liftC_csLiftCE c ho.2.1, queriesIn_liftC_csLiftCE d ho.2.2⟩
      · exact ⟨queriesIn_liftE _ (compOps_spqrChainOps_of_e2e b ho.1),
          (queriesIn_renameM _ _).2 (queriesIn_liftC_csLiftCE c ho.2.1),
          (queriesIn_renameM _ _).2 (queriesIn_liftC_csLiftCE d ho.2.2)⟩
  | _, _, .iter _ e b, ho | _, _, .findM _ e b, ho | _, _, .anyM _ e b, ho | _, _, .mapM _ e b, ho => by
      simp only [liftCompEmpty, liftC]
      split_ifs
      · exact queriesIn_liftC_csLiftCE b ho.2
      · exact ⟨queriesIn_liftE _ (compOps_spqrChainOps_of_e2e e ho.1),
          (queriesIn_renameM _ _).2 (queriesIn_liftC_csLiftCE b ho.2)⟩
  | _, _, .consumeFirstM _ l p mk, ho => by
      simp only [liftCompEmpty, liftC]
      split_ifs
      · exact queriesIn_liftC_csLiftCE p ho.2.1
      · exact ⟨queriesIn_liftE _ (compOps_spqrChainOps_of_e2e l ho.1),
          ⟨(queriesIn_renameM _ _).2 (queriesIn_liftE _ (compOps_spqrChainOps_of_e2e mk ho.2.2)), trivial⟩,
          ⟨trivial, (queriesIn_renameM _ _).2 (queriesIn_liftC_csLiftCE p ho.2.1)⟩, trivial⟩
  | _, _, .foldM _ l z f, ho => by
      simp only [liftCompEmpty, liftC]
      split_ifs
      · exact queriesIn_liftC_csLiftCE f ho.2.2
      · exact ⟨queriesIn_liftE _ (compOps_spqrChainOps_of_e2e l ho.1),
          (queriesIn_renameM _ _).2 (queriesIn_liftE _ (compOps_spqrChainOps_of_e2e z ho.2.1)),
          (queriesIn_renameM _ _).2 (queriesIn_liftC_csLiftCE f ho.2.2)⟩

/-- Unified `SpkLiftCtx` restricting answers and query weights to the three SPQR chain ops
(`spqrChainFromVn`, `spqrChainAddEpoch`, `spqrChainNextKey`) while retaining `ctx.WD.f`. -/
private noncomputable abbrev mkSpqrChainCtx (ctx : CCtx) :
    SpkLiftCtx ℓ w Pt C K_ml Dh encPt encT decT lam where
  I₀ := I
  Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  tbl := sTbl
  stbl := ptStbl ℓ Pt W I
  hbad := by
    rintro (_ | _ | (_ | _ | _ | _)) h
    all_goals
      first
      | exact Bool.noConfusion h
      | rfl
  stbl_nonPt := by
    rintro (_ | _ | (_ | _ | _ | _)) h
    all_goals
      first
      | exact Bool.noConfusion h
      | rfl
  f := sReFn ctx.hw0
  A := fun g x y => if isSpqrChainTag (I := I) g = true then ctx.A g x y else False
  W := { ctx.WD with q := fun g x => if isSpqrChainTag (I := I) g = true then ctx.WD.q g x else 0 }
  hw64 := ctx.hw64
  hw192 := ctx.hw192
  hPt768 := ctx.hPt768
  hCapFit := ctx.fits64 (by
    have := ctx.hℓ
    omega)
  tbl_isSome_nonPtEq := by
    rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o) _
    all_goals rfl
  wf_le_nonPtEq := fun _ _ _ => le_rfl
  ws_le := fun _ _ => le_rfl
  samplePt_ok := fun _ => ⟨Nat.zero_le _, fun _ h => h.elim⟩
  op_query_ok := fun o so _ hso h => by
    rcases o with (((_ | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
    · exact nomatch hso
    case inr =>
      injection hso with h'
      subst h'
      refine ⟨rfl, fun _ => rfl, fun x => ?_, fun x y hy => ?_⟩
      · have hxEq : (layEnc sEnc (sLayPt ℓ Pt ((sBaseI).dom (.inl ⟨.inr o, h⟩))
            (dom_noTbl_of_primTag (I := I) ⟨.inr o, h⟩)) x).length =
            ((((aOps).dom (.inr o)).bitCodec (dom_noTbl_of_primTag (I := I) ⟨.inr o, h⟩)).encode
              x).length :=
          congrArg List.length (sLayPt_layEnc (ℓ := ℓ) (Pt := Pt) ((sBaseI).dom (.inl ⟨.inr o, h⟩))
            (dom_noTbl_of_primTag (I := I) ⟨.inr o, h⟩) x)
        have hxq := ctx.hCrypto.xq_prim ⟨.inr o, h⟩ _ x hxEq.le
        have hK3500 := sLayPtK_spqr_cod_le (ℓ := ℓ) (Pt := Pt) o
        have hw192 := ctx.hw192
        cases o with
        | spqrChainFromVn | spqrChainAddEpoch =>
            change sLayPtK ((sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I).cod
              (.inl ⟨.inr _, h⟩)) ≤ 3500 at hK3500
            dsimp only [isSpqrChainTag, isSpqrChainOp, CryptoSOKCtx.WD, spqrSiteD1600, SiteD.ofSize,
              primQuerySlope, primHmacTagExtra, primHmacTagExtraPoly, sessOpOfBaseTag, sessOpAnsCap,
              spkOpDomSlope, spkOpQConst, sessBaseIface, withBaseSmp] at hxq ⊢
            simp only [↓reduceIte]
            have h23 : (2 ^ 23 : ℕ) = 8388608 := by norm_num
            rw [h23] at hxq
            omega
        | spqrChainNextKey =>
            have hK800 : sLayPtK ((sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I).cod
                (.inl ⟨.inr .spqrChainNextKey, h⟩)) ≤ 800 := by
              change sLayPtK (AtomicSpqrKemOp.spqrChainNextKey.cod ℓ Pt) ≤ 800
              dsimp only [AtomicSpqrKemOp.cod, U32, BV256, B, sLayPtK]
              decide
            dsimp only [isSpqrChainTag, isSpqrChainOp, CryptoSOKCtx.WD, spqrSiteD1600, SiteD.ofSize,
              primQuerySlope, primHmacTagExtra, primHmacTagExtraPoly, sessOpOfBaseTag, sessOpAnsCap,
              spkOpDomSlope, spkOpQConst, sessBaseIface, withBaseSmp] at hxq ⊢
            simp only [↓reduceIte]
            omega
        | _ => exact Nat.zero_le _
      · cases ho : isSpqrChainOp o with
        | false => simp only [isSpqrChainTag, ho, Bool.false_eq_true, ↓reduceIte] at hy
        | true =>
            simp only [isSpqrChainTag, ho, ↓reduceIte] at hy
            obtain ⟨hlay, hnl⟩ := ctx.hCrypto.ans_prim ⟨.inr o, h⟩ x y hy
            have hcapLe : sessOpAnsCap ℓ (.spqr o) ≤ spkOpCapTight ℓ (.spqr o) ∧
                spkOpCapTight ℓ (.spqr o) < 2 ^ 64 := by
              cases o with
              | spqrChainFromVn | spqrChainAddEpoch | spqrChainNextKey =>
                  dsimp only [sessOpAnsCap, spkOpCapTight]
                  norm_num
              | _ => exact absurd ho (by decide)
            exact ⟨valFitsW_of_sat sEnc w _ _ y
              (caps_primAnsShp ctx.hw64 ctx.hℓ (ctx.fits64 (lt_of_le_of_lt hcapLe.1 hcapLe.2))
                (Nat.two_pow_pos w) _)
              (sat_primAnsShp_of_layEnc ctx.hPt768 _ (cod_adm_of_primTag (I := I) ⟨.inr o, h⟩) y
                hlay hnl), hlay.trans hcapLe.1⟩
    all_goals
      injection hso with h'
      subst h'
      exact ⟨rfl, fun _ => rfl, fun _ => Nat.zero_le _, fun _ _ hy => hy.elim⟩

local macro "spqr_chain_ops" : tactic =>
  `(tactic| (
    dsimp only [spqrRunSendChainComp, spqrRecvGreaterComp, spqrRunRecvChainComp,
      spqrResolveChainComp, spqrChainFromVnC, spqrAddEpochOptComp, spqrChainAddEpochC,
      spqrChainSendKeyComp, spqrChainNextKeyC, spqrEpochIdxExpr, linksClearSendPrefixExpr,
      clearLinkSendNextExpr, listDropExpr, listGetExpr, listSetExpr, spqrChainRecvKeyComp,
      spqrDirKeyComp, spqrDirKeyFwdComp, spqrKeyAdvanceComp, spqrKeyAdvanceFuelComp,
      spqrKeyAdvanceStep, spqrListRevExpr, spqrPrevGetExpr, spqrPrevGetFuelExpr,
      spqrPrevGcExpr, spqrPrevGcFuelExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
      Expr.v5, Expr.v6, e2ePureOp, e2eCryptoOp, CompOps, ExprOps, isE2EAllowedSpqrChainOp]
    repeat' (
      first
      | exact trivial
      | exact rfl
      | constructor)))

private theorem lift_spqrChain_sessOK_of_ctx (ctx : CCtx) {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {c : Comp eOps (emptyE2EIface (withAtomicSmp I)) Γ t}
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (hctx : (mkSpqrChainCtx ctx).OK P (csLiftCE c) Q B)
    (ho : CompOps (isE2EAllowedSpqrChainOp (Pt := Pt)) c := by spqr_chain_ops) :
    ctx.OK P (ctx.lC (csLiftCE c)) Q B := by
  have hc : QueriesIn (I := reSampI sBaseI (sReFn ctx.hw0))
      (fun g => isSpqrChainTag (I := I) g = true) (ctx.lC (csLiftCE c)) :=
    (queriesIn_reSampC (sReFn ctx.hw0) _ _).mpr
      (queriesIn_dropSamplePtC_local (J := sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I) _ _
        (noSamplePt_liftC W I sTbl (csLiftCE c)) (queriesIn_liftC_csLiftCE c ho))
  have hctx' : SOKw (mkSpqrChainCtx ctx).A (mkSpqrChainCtx ctx).W P (ctx.lC (csLiftCE c)) Q B := hctx
  have hA : ∀ g : (reSampI sBaseI (sReFn ctx.hw0)).Tag,
      isSpqrChainTag (I := I) g = true → ∀ x y, ctx.A g x y ↔ (mkSpqrChainCtx ctx).A g x y :=
    fun g hg _ _ => by simp only [hg, ↓reduceIte]
  exact ⟨fun ρ hp hρ =>
      compFitsW_anti_of_queriesIn (I := reSampI sBaseI (sReFn ctx.hw0)) (w := w) (enc := sEnc)
        hA (ctx.lC (csLiftCE c)) hc ρ (hctx'.fits ρ hp hρ),
    fun ρ hp hρ y hy => hctx'.post ρ hp hρ y
      ((wireEval_gsupp_congr (I := reSampI sBaseI (sReFn ctx.hw0)) ctx.A _ hA _ hc ρ) ▸ hy),
    fun ρ hp hρ => (dynX_eq_of_queriesIn (I := reSampI sBaseI (sReFn ctx.hw0))
      (W₁ := ctx.WD) (W₂ := (mkSpqrChainCtx ctx).W) rfl rfl hA
      (fun g hg _ => by simp only [hg, ↓reduceIte]) _ hc ρ).le.trans (hctx'.dyn ρ hp hρ)⟩

private theorem ok_ret_noGrow {sctx : SpkLiftCtx ℓ w Pt C K_ml Dh encPt encT decT lam}
    {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    (e : Expr aOps Γ t) (hng : noGrowE e = true := by rfl)
    (hQ : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → Q ρ (e.eval ρ)) :
    sctx.OK P (.ret e) Q 0 := by
  change SOKw sctx.A sctx.W P (sctx.liftReC (.ret e)) Q 0
  have hno := noOpE_of_noGrowE e hng
  rw [sctx.liftReC_ret, sctx.liftReE_of_qFree e (qFree_of_exprNoOp sctx.tbl e hno)]
  exact SessOK.ret sctx.A sctx.W (fun ρ _ _ => exprFitsW_of_noGrowE w sEnc e hng ρ) hQ
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpE sctx.W.f e hno ρ))

private theorem ok_ret_triv {sctx : SpkLiftCtx ℓ w Pt C K_ml Dh encPt encT decT lam}
    {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop} (e : Expr aOps Γ t)
    (hng : noGrowE e = true := by rfl) : sctx.OK P (.ret e) (fun _ _ => True) 0 :=
  ok_ret_noGrow e hng fun _ _ _ => trivial

/-- Transport any `qFree` `SpkLiftCtx.OK (.ret e)` proof directly to `ctx.OK (ctx.lE e)`. -/
private theorem CryptoSOKCtx.ofSpkRet (ctx : CCtx) {Γ : List (Ty sSig)} {t : Ty sSig}
    {P : Env Γ → Prop} {e : Expr aOps Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hq : qFree sTbl e = true) (h : (mkSpqrChainCtx ctx).OK P (.ret e) Q B) :
    ctx.OK P (ctx.lE e) Q B := by
  have h1 : (mkSpqrChainCtx ctx).liftReC (.ret e) = .ret e :=
    (mkSpqrChainCtx ctx).liftReE_of_qFree e hq
  dsimp only [CryptoSOKCtx.lE]
  rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I ctx.hw0 e hq]
  have h' : SOKw (mkSpqrChainCtx ctx).A (mkSpqrChainCtx ctx).W P (.ret e) Q B := h1 ▸ h
  exact SessOK.ret ctx.A ctx.WD h'.fits
    (fun ρ hp hρ => h'.post ρ hp hρ _ (pure_mem_gsupp_poly _)) h'.dyn

private theorem liftSessReE_findSomeOptB_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {α β : Ty sSig}
    {P : Env Γ → Prop} (Ls : ℕ) (hLs64 : Ls + 1 < 2 ^ 64) {xs : Expr aOps Γ (.list α)}
    {f : Expr aOps (α :: .opt β :: Γ) (.opt β)} {XElem : Env Γ → α.denote → Prop}
    {Qβ : Env Γ → β.denote → Prop} {Bxs Bf : ℕ}
    (hxs : ctx.OK P (ctx.lE xs) (fun ρ l => ∀ x ∈ l.take Ls, XElem ρ x) Bxs)
    (hf : ctx.OK (fun ρ' => P (envTl (envTl ρ')) ∧ XElem (envTl (envTl ρ')) (envHd ρ'))
      (ctx.lE f) (fun ρ' y => ∀ b, y = some b → Qβ (envTl (envTl ρ')) b) Bf) :
    ctx.OK P (ctx.lE (findSomeOptB Ls xs f)) (fun ρ y => ∀ b, y = some b → Qβ ρ b)
      (Bxs + Ls * Bf) := by
  have hLs : Fits w Ls := ctx.fits64 (by omega)
  let stepE : Expr aOps (α :: .opt β :: Γ) (.opt β) := .caseOpt f .v1 (.some .v0)
  have hstep : ctx.OK (fun ρ' : Env (α :: .opt β :: Γ) =>
      P (envTl (envTl ρ')) ∧ XElem (envTl (envTl ρ')) (envHd ρ') ∧
        (∀ b, envHd (envTl ρ') = some b → Qβ (envTl (envTl ρ')) b)) (ctx.lE stepE)
      (fun ρ' y => ∀ b, y = some b → Qβ (envTl (envTl ρ')) b) Bf :=
    (liftSessReE_caseOpt_sessOK
      (hf.conseq (fun _ hp => ⟨hp.1, hp.2.1⟩) (fun _ _ _ h => h) le_rfl) (Bbody := 0)
      (ctx.noGrow .v1 rfl fun ρ' hp' _ => by ev_use hp'.2.2)
      (ctx.noGrow (.some .v0) rfl fun ρ'' hp'' _ _ hb => Option.some.inj (by ev_use hb) ▸ hp''.2)) <~
      (by omega)
  by_cases hq : qFree sTbl (findSomeOptB Ls xs f) = true
  · dsimp only [CryptoSOKCtx.lE] at hxs hstep ⊢
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I ctx.hw0 xs
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hq).1).1] at hxs
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I ctx.hw0 stepE
      (Bool.and_eq_true_iff.mp hq).2] at hstep
    exact ctx.retQF hq fun ρ hp hρ =>
      (PureE.foldrB (X := fun x => ValFitsW w sEnc α x ∧ XElem ρ x)
        (Inv := fun acc => ValFitsW w sEnc (.opt β) acc ∧ ∀ b, acc = some b → Qβ ρ b) hLs
        ⟨hxs.fits ρ hp hρ, fun x hx =>
          ⟨(exprFitsW_val w sEnc xs ρ hρ (hxs.fits ρ hp hρ)).2 x (List.mem_of_mem_take hx),
           hxs.post ρ hp hρ _ (pure_mem_gsupp_poly _) x hx⟩, hxs.dyn ρ hp hρ⟩
        (PureE.noGrow (e := .none) rfl ⟨trivial, fun _ h => nomatch h⟩)
        fun x acc hx hacc =>
          let ρ' : Env (α :: .opt β :: Γ) := .cons x (.cons acc ρ)
          let hfs := hstep.fits ρ' ⟨hp, hx.2, hacc.2⟩ ⟨hx.1, hacc.1, hρ⟩
          ⟨hfs, ⟨exprFitsW_val w sEnc stepE ρ' ⟨hx.1, hacc.1, hρ⟩ hfs,
            hstep.post ρ' ⟨hp, hx.2, hacc.2⟩ ⟨hx.1, hacc.1, hρ⟩ _ (pure_mem_gsupp_poly _)⟩,
            hstep.dyn ρ' ⟨hp, hx.2, hacc.2⟩ ⟨hx.1, hacc.1, hρ⟩⟩).weaken (·.2) (by omega)
  · let ξ₃ : ∀ ⦃u⦄, Var Γ u → Var (.opt β :: .list α :: .list α :: Γ) u :=
      fun ⦃_⦄ v => .succ (.succ (.succ v))
    let lst : Comp aOps (withAtomicSmp (sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
        (α :: .opt β :: Γ) (.opt β) := sLiftC (.ret stepE)
    have hnsst : noSamp (J := withAtomicSmp (sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
        isSamplePt (lst.renameM (liftRen (liftRen ξ₃))) = true :=
      (noSamp_renameM_poly (J := withAtomicSmp (sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
        isSamplePt (liftRen (liftRen ξ₃)) lst).trans (noSamplePt_liftC W I sTbl (.ret stepE))
    have heq : ctx.lE (findSomeOptB Ls xs f) = .bind (ctx.lE xs)
        (.bind (.foldM Ls .v0 .nil (.ret (.cons .v0 .v1))) (.bind (.ret .none)
          (.foldM Ls .v1 .v0 ((ctx.lE stepE).renameM (liftRen (liftRen ξ₃)))))) := by
      dsimp only [CryptoSOKCtx.lE, liftSessReE, liftSessReC]
      rw [dropSamplePtC_eq_poly (J := sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
        (c₂ := .bind (sLiftC (.ret xs)) (.bind (.foldM Ls .v0 .nil (.ret (.cons .v0 .v1)))
          (.bind (.ret .none) (.foldM Ls .v1 .v0 (lst.renameM (liftRen (liftRen ξ₃)))))))
        (by
          dsimp only [findSomeOptB, liftC, liftE, guardQ, Comp.wk2, Comp.wk1, Comp.renameM,
            Expr.renameM, lst] at hq ⊢
          simp only [hq]
          rfl)
        (noSamplePt_liftC W I sTbl _)
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I sTbl _,
          Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨rfl, hnsst⟩⟩⟩)]
      dsimp only [dropSamplePtC, reSampC]
      congr 4
      rw [dropSamplePtC_renameM_poly (J := sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
        (liftRen (liftRen ξ₃)) lst (noSamplePt_liftC W I sTbl _) hnsst, reSampC_renameM_poly]
    rw [heq]
    let tl3 : Env (.opt β :: .list α :: .list α :: Γ) → Env Γ := fun ρ => envTl (envTl (envTl ρ))
    exact (SessOK.bind hxs (SessOK.bind
      ((SessOK.foldM (enc := sEnc) (W := ctx.WD) (u := .list α) Ls .v0 .nil (.ret (.cons .v0 .v1))
        (fun ρ₁ x => XElem (envTl ρ₁) x) (fun ρ₁ j rev => rev.length = j ∧ ∀ x ∈ rev, XElem (envTl ρ₁) x)
        (Bl := 0) (Bz := 0) (Bf := 0) hLs (fun ρ₁ hp₁ _ => ⟨trivial, le_rfl, eval_v0 ρ₁ ▸ hp₁.2⟩)
        (fun _ _ _ => ⟨trivial, le_rfl, rfl, fun _ h => nomatch h⟩) fun j hjLs =>
          SessOK.ret ctx.A ctx.WD
            (fun _ hpf _ => ⟨trivial, trivial, lt_of_le_of_lt (by
              simp only [eval_v1, hpf.2.2.1]
              exact Nat.succ_le_of_lt hjLs) hLs⟩)
            (fun _ hpf _ => by
              ev_simp
              exact ⟨by rw [List.length_cons, hpf.2.2.1],
                fun y hy => (List.mem_cons.mp hy).elim (· ▸ hpf.2.1) (hpf.2.2.2 y)⟩)
            (fun _ _ _ => le_rfl)).conseq
        (Q' := fun ρ₁ (rev : List α.denote) => rev.length ≤ Ls ∧ ∀ x ∈ rev, XElem (envTl ρ₁) x) (B' := 0)
        (fun _ hp => hp) (fun _ _ _ ⟨hlen, hm⟩ => ⟨hlen ▸ Nat.min_le_left Ls _, hm⟩) (by omega))
      (SessOK.bind (SessOK.ret ctx.A ctx.WD (Q := fun _ (z : Option β.denote) => z = none) (B := 0)
          (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl))
        ((SessOK.foldM (enc := sEnc) (W := ctx.WD) (u := .opt β) Ls .v1 .v0
          ((ctx.lE stepE).renameM (liftRen (liftRen ξ₃)))
          (fun ρ₃ x => XElem (tl3 ρ₃) x) (fun ρ₃ _ acc => ∀ b, acc = some b → Qβ (tl3 ρ₃) b)
          (Bl := 0) (Bz := 0) (Bf := Bf) hLs
          (fun ρ₃ hp₃ _ => ⟨trivial, le_rfl, fun x hx =>
            hp₃.1.2.2 x (List.mem_of_mem_take (by simpa only [eval_v0, eval_v1] using hx))⟩)
          (fun ρ₃ hp₃ _ => ⟨trivial, le_rfl, fun _ hb => nomatch (eval_v0 ρ₃ ▸ hb).symm.trans hp₃.2⟩)
          fun _ _ => hstep.renameM (liftRen (liftRen ξ₃)) fun ρf hpf hρf => by
            rcases ρf with _ | ⟨x, _ | ⟨acc, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ₀⟩⟩⟩⟩⟩
            exact ⟨.cons x (.cons acc ρ₀), ⟨hpf.1.1.1.1, hpf.2.1, hpf.2.2⟩, ⟨hρf.1, hρf.2.1, hρf.2.2.2.2.2⟩,
              fun _ v => by
                rcases v with _ | (_ | _)
                all_goals rfl,
              fun _ hy => hy⟩).conseq (B' := Ls * Bf) (fun _ h => h) (fun _ _ _ h => h) (by omega))))) <~ (by omega)

private theorem valFitsW_fixed (ctx : CCtx) (t : Ty sSig) (hf : isFixedShpTy t = true := by rfl)
    (x : t.denote) : ValFitsW w sEnc t x :=
  valFitsW_of_sat sEnc w t _ x
    (caps_primAnsShp ctx.hw64 ctx.hℓ (ctx.fits64 (by norm_num)) (Nat.two_pow_pos w) t)
    (sat_primAnsShp_of_isFixedShpTy ctx.hPt768 t hf x)

private theorem valFitsW_bytes_of_le (ctx : CCtx) (bw : ℕ+) (bs : Bytes) (hlen : bs.length ≤ 2 ^ 28) :
    ValFitsW w sEnc (B bw) bs := by
  show (sEnc (.bytes bw) bs).length < 2 ^ w
  rw [aEnc_bytes_length]
  have h28 : 9 * (2 ^ 28 : ℕ) + 1 < 2 ^ 64 := by norm_num
  exact ctx.fits64 (by omega)

private theorem valFitsW_bytes_of_fits {b : ℕ} (hb : Fits w (400 * b + 2 ^ 31)) (bw : ℕ+)
    (bs : Bytes) (hlen : bs.length ≤ b + 8) : ValFitsW w sEnc (B bw) bs := by
  show (sEnc (.bytes bw) bs).length < 2 ^ w
  rw [aEnc_bytes_length]
  have h31 : (2 ^ 31 : ℕ) = 2147483648 := by norm_num
  exact lt_of_le_of_lt (by omega : 9 * bs.length + 1 ≤ 400 * b + 2 ^ 31) hb

private theorem bio_fits_of_fits400 {b Bio : ℕ} (hb : Fits w (400 * b + 2 ^ 31))
    (hBio : Bio ≤ 4 * (b / 32) + 50) : Fits w (3072 * (Bio + 1)) := by
  have h31 : (2 ^ 31 : ℕ) = 2147483648 := by norm_num
  exact lt_of_le_of_lt (by omega : 3072 * (Bio + 1) ≤ 400 * b + 2 ^ 31) hb

private theorem bits_div256_zero_of_fits (ctx : CCtx) {b n : ℕ}
    (hb : Fits w (400 * b + 2 ^ 31)) (hn : n ≤ b) : bits n / 256 = 0 := by
  have hlt192 : n < 2 ^ 192 := lt_of_lt_of_le (lt_of_le_of_lt (by omega : n ≤ 400 * b + 2 ^ 31) hb)
    (Nat.pow_le_pow_right (by norm_num) ctx.hw192)
  have := (bits_mono (Nat.le_pred_of_lt hlt192)).trans (by decide : bits (2 ^ 192 - 1) ≤ 192)
  omega

private theorem PureE.pureOp_fits (ctx : CCtx) {Γ : List (Ty sSig)} (p : AtomicPureOp)
    (a : Expr aOps Γ (p.dom ℓ Pt)) (ρ : Env Γ) {Qa : (p.dom ℓ Pt).denote → Prop}
    {Q : (p.cod ℓ Pt).denote → Prop} {Ba Bio B : ℕ} (hBio : Fits w (3072 * (Bio + 1)))
    (ha : ctx.PE a ρ Qa Ba)
    (hvf : ValFitsW w sEnc (p.cod ℓ Pt) (AtomicPureOp.eval ℓ Pt p (a.eval ρ)))
    (hio : (atomicPureOps ℓ Pt).ioW p (a.eval ρ) ≤ Bio)
    (hQ : Q (AtomicPureOp.eval ℓ Pt p (a.eval ρ)))
    (hB : Ba + 1600 * ((atomicPureOps ℓ Pt).cost p + Bio) ≤ B) :
    ctx.PE (sessPureOp p a) ρ Q B :=
  ⟨⟨ha.1, hvf, lt_of_le_of_lt (Nat.mul_le_mul (by
      dsimp only [opFitsK]
      have := ctx.hw192
      omega : opFitsK * w ≤ 3072) (Nat.add_le_add_right hio 1)) hBio⟩,
    (eval_sessPureOp p a ρ).symm ▸ hQ,
    (Nat.add_le_add ha.2.2 ((pureOp_siteD1600_le (C := C) (K_ml := K_ml) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) ctx.hw64 ctx.qc p (a.eval ρ)).trans
      (Nat.mul_le_mul_left 1600 (Nat.add_le_add_left hio _)))).trans hB⟩

private theorem PureE.smallOp (ctx : CCtx) {Γ : List (Ty sSig)} (p : AtomicPureOp)
    (a : Expr aOps Γ (p.dom ℓ Pt)) (ρ : Env Γ) {Qa : (p.dom ℓ Pt).denote → Prop}
    {Q : (p.cod ℓ Pt).denote → Prop} {Ba : ℕ} (ha : ctx.PE a ρ Qa Ba)
    (hvf : ValFitsW w sEnc (p.cod ℓ Pt) (AtomicPureOp.eval ℓ Pt p (a.eval ρ)))
    (hio : (atomicPureOps ℓ Pt).ioW p (a.eval ρ) ≤ 50)
    (hQ : Q (AtomicPureOp.eval ℓ Pt p (a.eval ρ)))
    (hcost : (atomicPureOps ℓ Pt).cost p ≤ 100 := by
      dsimp only [atomicPureOps, AtomicPureOp.cost]
      decide) :
    ctx.PE (sessPureOp p a) ρ Q (Ba + 250000) :=
  PureE.pureOp_fits ctx p a ρ (Bio := 50) (ctx.fits64 (by norm_num)) ha hvf hio hQ (by omega)

private def isTinyPureOp : AtomicPureOp → Bool
  | .u8Lit _ | .u32Lit _ | .bv256Lit _ | .u8Eq | .u8Lt | .u32Eq | .u32ToNat | .pkEq => true
  | _ => false

private theorem PureE.tinyOp (ctx : CCtx) (p : AtomicPureOp) (hp : isTinyPureOp p = true := by rfl)
    {Γ : List (Ty sSig)} (a : Expr aOps Γ (p.dom ℓ Pt)) (ρ : Env Γ)
    {Qa : (p.dom ℓ Pt).denote → Prop} {Ba : ℕ} (ha : ctx.PE a ρ Qa Ba) :
    ctx.PE (sessPureOp p a) ρ (fun v => v = p.eval ℓ Pt (a.eval ρ)) (Ba + 250000) := by
  have hcore : ValFitsW w sEnc (p.cod ℓ Pt) (p.eval ℓ Pt (a.eval ρ)) ∧
      (atomicPureOps ℓ Pt).cost p ≤ 100 ∧ (atomicPureOps ℓ Pt).ioW p (a.eval ρ) ≤ 50 := by
    cases p with
    | u8Lit _ | u32Lit _ | bv256Lit _ | u8Eq | u8Lt | u32Eq | pkEq =>
        exact ⟨valFitsW_fixed ctx _ rfl _,
          by dsimp only [atomicPureOps, AtomicPureOp.cost]
             omega,
          by dsimp only [atomicPureOps, Ops.ioW, AtomicPureOp.dom, AtomicPureOp.cod, Ty.io,
               atomicSig, AtomicSort.io, U8, U32, BV256, PK]
             decide⟩
    | u32ToNat =>
        have hb := (bits_mono (Nat.le_pred_of_lt (a.eval ρ).isLt)).trans (by decide : bits (2 ^ 32 - 1) ≤ 32)
        refine ⟨ctx.fits64 (lt_trans (a.eval ρ).isLt (by norm_num)), by
          dsimp only [atomicPureOps, AtomicPureOp.cost]
          decide, ?_⟩
        change 1 + (bits (a.eval ρ).toNat / 256 + 1) ≤ 50
        omega
    | _ => exact Bool.noConfusion hp
  exact PureE.smallOp ctx p a ρ ha hcore.1 hcore.2.2 rfl hcore.2.1

private theorem PureE.tinyOpT (ctx : CCtx) (p : AtomicPureOp) (hp : isTinyPureOp p = true := by rfl)
    {Γ : List (Ty sSig)} (a : Expr aOps Γ (p.dom ℓ Pt)) (ρ : Env Γ)
    {Qa : (p.dom ℓ Pt).denote → Prop} {Ba : ℕ} (ha : ctx.PE a ρ Qa Ba) :
    ctx.PE (sessPureOp p a) ρ (fun _ => True) (Ba + 250000) :=
  (PureE.tinyOp ctx p hp a ρ ha).triv le_rfl

private theorem PureE.tinyOpNG (ctx : CCtx) (p : AtomicPureOp) (hp : isTinyPureOp p = true := by rfl)
    {Γ : List (Ty sSig)} (a : Expr aOps Γ (p.dom ℓ Pt)) (ρ : Env Γ)
    (hng : noGrowE a = true := by rfl) :
    ctx.PE (sessPureOp p a) ρ (fun _ => True) (2 ^ 19) :=
  (PureE.tinyOpT ctx p hp a ρ (PureE.noGrowT hng)).leB (by norm_num)

private theorem PureE.andNoGrow (ctx : CCtx) {Γ : List (Ty sSig)} {a b : Expr aOps Γ .bool}
    {ρ : Env Γ} {Ba : ℕ} (ha : ctx.PE a ρ (fun _ => True) Ba) (hng : noGrowE b = true := by rfl) :
    ctx.PE (.and a b) ρ (fun _ => True) Ba :=
  ⟨⟨ha.1, exprFitsW_of_noGrowE w sEnc b hng ρ⟩, trivial,
    by simpa only [exprWork, exprWork_of_noOpE ctx.WD.f b (noOpE_of_noGrowE b hng) ρ, Nat.add_zero]
      using ha.2.2⟩

private theorem PureE.u8EqZero (ctx : CCtx) {Γ : List (Ty sSig)} (a : Expr aOps Γ U8) (ρ : Env Γ)
    (hng : noGrowE a = true := by rfl) :
    ctx.PE (sessPureOp .u8Eq (.pair a (sessPureOp (.u8Lit 0#8) .unit))) ρ (fun _ => True) (2 ^ 20) :=
  (PureE.tinyOpT ctx .u8Eq rfl _ ρ
    (PureE.pair (PureE.noGrowT hng) (PureE.tinyOpT ctx (.u8Lit 0#8) rfl .unit ρ PureE.noGrowT))).leB
    (by norm_num)

private theorem PureE.bytesLit (ctx : CCtx) {Γ : List (Ty sSig)} (bw : ℕ+) (bs : Bytes)
    (hbw : (bw : ℕ) ≤ 64) (hbs : bs.length ≤ 64) (ρ : Env Γ) :
    ctx.PE (sessPureOp (.bytesLit bw bs) .unit) ρ (fun v => v = bs) 250000 :=
  PureE.pureOp_fits ctx (.bytesLit bw bs) .unit ρ (Bio := 10) (ctx.fits64 (by norm_num))
    PureE.noGrowT (valFitsW_bytes_of_le ctx bw bs (hbs.trans (by norm_num)))
    (by
      change 1 + ((bs.length + 31) / 32 + 1) ≤ 10
      omega)
    rfl (by
      change 0 + 1600 * (((bw : ℕ) + bs.length) + 10) ≤ 250000
      omega)

private theorem PureE.bytesLen32 (ctx : CCtx) {bW : ℕ} (hbW : Fits w (400 * bW + 2 ^ 31))
    {Γ : List (Ty sSig)} (a : Expr aOps Γ (B 32)) (ρ : Env Γ)
    (ha : ctx.PE a ρ (fun bs => bs.length ≤ bW) 0) :
    ctx.PE (sessPureOp (.bytesLen 32) a) ρ (fun v => v = (a.eval ρ).length) (50 * bW + 50000) :=
  PureE.pureOp_fits ctx (.bytesLen 32) a ρ (Bio := bW / 32 + 5)
    (bio_fits_of_fits400 hbW (by omega)) ha
    (lt_of_le_of_lt (by
      have := ha.2.1
      omega : (a.eval ρ).length ≤ 400 * bW + 2 ^ 31) hbW)
    (by
      change ((a.eval ρ).length + 31) / 32 + 1 + (bits (a.eval ρ).length / 256 + 1) ≤ _
      rw [bits_div256_zero_of_fits ctx hbW ha.2.1]
      have := ha.2.1
      omega)
    rfl (by
      have hcost : (atomicPureOps ℓ Pt).cost (.bytesLen 32) ≤ 20 := by
        dsimp only [atomicPureOps, AtomicPureOp.cost]
        decide
      omega)

private theorem PureE.ctrAdd1 (ctx : CCtx) {Γ : List (Ty sSig)} (u : Expr aOps Γ U32) (ρ : Env Γ)
    (hu0 : ctx.PE u ρ (fun _ => True) 0) :
    ctx.PE (.add (sOpPure .u32ToNat u) (.nat 1)) ρ (fun v => v = (u.eval ρ).toNat + 1) (2 ^ 19) :=
  let hu := PureE.tinyOp ctx .u32ToNat rfl u ρ hu0
  ⟨⟨hu.1, ctx.fits64 (by norm_num),
    ctx.fits64 (hu.2.1 ▸ lt_trans (Nat.add_lt_add_right (u.eval ρ).isLt 1) (by norm_num))⟩,
    congrArg (· + 1) hu.2.1, (Nat.add_le_add_right hu.2.2 0).trans (by norm_num)⟩

private theorem sat_bytes32_of_len_le_mono {k b : ℕ} {bs : Bytes} (h : bs.length ≤ b)
    (hk : (b + 31) / 32 ≤ k) : SatE (B 32) (k, 9 * b + 1) bs :=
  let hs := sat_bytes32_of_len_le (ℓ := ℓ) (Pt := Pt) h
  ⟨hs.1.trans hk, hs.2⟩

private theorem PureE.optBytesLit36 (ctx : CCtx) {Γ : List (Ty sSig)} (o : Option Bytes)
    (ho : ∀ bs, o = some bs → bs.length ≤ 36) (ρ : Env Γ) :
    ctx.PE (optBytesLitE o : Expr aOps Γ (.opt (B 32))) ρ
      (fun v => ∀ bs, v = some bs → bs.length ≤ 36) (2 ^ 19) := by
  cases ho' : o with
  | none => exact ⟨trivial, (fun _ h => nomatch h), Nat.zero_le _⟩
  | some bs =>
      have hlit := PureE.bytesLit ctx 32 bs (by norm_num) ((ho bs ho').trans (by norm_num)) ρ
      exact ⟨hlit.1, fun _ h => Option.some.inj (hlit.2.1 ▸ h) ▸ ho bs ho',
        hlit.2.2.trans (by norm_num)⟩

private abbrev StatePartsWF (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (parts : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  Sat (aEnc ℓ Pt) spqrStatePartsT spqrStatePartsConstShp parts

private theorem spqrStateSplit_parts_post' (ctx : CCtx)
    {parts : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote} (h : StatePartsWF ℓ Pt parts) :
    (∀ v1, parts.1 = some v1 → v1.length ≤ 64000) ∧
      SatE (.opt (B 32)) (200000, 2 ^ 20) parts.1 ∧
      SatE (.opt spqrVnT) spqrVnWorkShp parts.2.1 ∧
      (∀ ch, parts.2.2 = some ch → SpqrChainRaw ℓ Pt ch) := by
  refine ⟨fun v1 hv1 => ?_, ?_, h.2.1, fun ch hch => ?_⟩
  · have hb : (sEnc (.bytes 32) v1).length ≤ 576001 := (hv1 ▸ h.1).2
    rw [aEnc_bytes_length] at hb
    omega
  · cases h1 : parts.1 with
    | none => exact trivial
    | some v1 =>
        have hv1 := h1 ▸ h.1
        exact ⟨hv1.1.trans (by
            dsimp only [spqrStatePartsConstShp]
            omega),
          hv1.2.trans (by
            dsimp only [spqrStatePartsConstShp]
            omega)⟩
  · have h22 := h.2.2
    rw [hch] at h22
    have henc : (((spqrChainT (ℓ := ℓ) (Pt := Pt)).bitCodec spqrChain_noTbl).encode ch).length ≤ 2 ^ 23 :=
      (bitCodec_encode_len_le_shpEncCap spqrChainT spqrChain_noTbl spqrStatePartsConstShp.2.2
        ch h22).trans (by
          dsimp only [spqrChainT, spqrParamsT, spqrEpochLinkT, spqrDirT, spqrPrevEntryT,
            B, U8, U32, U64, BV256, spqrStatePartsConstShp, shpEncCap]
          decide)
    exact ⟨sat_capShp_of_encode_le ctx.hPt768 spqrChainT spqrChain_noTbl rfl ch henc, henc⟩

private theorem PureE.spqrStateSplit (ctx : CCtx) {Γ : List (Ty sSig)}
    (a : Expr aOps Γ (B 32)) (ρ : Env Γ)
    (ha : ctx.PE a ρ (fun bs => bs.length ≤ 3600000) 0) :
    ctx.PE (sessPureOp .spqrStateSplit a) ρ
      (fun v => ∀ parts, v = some parts → StatePartsWF ℓ Pt parts) (2 ^ 30) := by
  have hok := ctx.ofSpkRet (e := sessPureOp .spqrStateSplit .v0) rfl
    (ok_spqrStateSplit (Γ := [B 32]) (mkSpqrChainCtx ctx) (P := fun ρ' => envHd ρ' = a.eval ρ) .v0
      (Ba := 0) (ok_ret_noGrow .v0 rfl fun ρ' hp' _ => by
        rw [eval_v0, hp', aEnc_bytes_length]
        have := ha.2.1
        omega))
  have hρ0 : EnvFitsW w sEnc (.cons (a.eval ρ) .nil : Env [B 32]) :=
    ⟨valFitsW_bytes_of_le ctx 32 _ (ha.2.1.trans (by norm_num)), trivial⟩
  dsimp only [CryptoSOKCtx.lE] at hok
  rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I ctx.hw0 _ rfl] at hok
  have hfits := hok.fits _ rfl hρ0
  have hpost := hok.post _ rfl hρ0 _ (pure_mem_gsupp_poly _)
  have hdyn := hok.dyn _ rfl hρ0
  dsimp only [Expr.v0, Expr.eval, Env.get, compFitsW, exprFitsW, dynX, exprWork] at hfits hdyn
  exact ⟨⟨ha.1, hfits.2.1, hfits.2.2⟩, fun parts hp => by
      rw [eval_sessPureOp] at hp
      rw [eval_sessPureOp, eval_v0, envHd, hp] at hpost
      exact hpost,
    (Nat.add_le_add ha.2.2 ((Nat.zero_add _).symm.le.trans hdyn)).trans (Nat.zero_add _).le⟩

private theorem len_le_2pow20_of_9_le {n : ℕ} (h : 9 * n + 1 ≤ 2 ^ 23) : n ≤ 2 ^ 20 := by
  omega

private theorem PureE.spqrStateJoin (ctx : CCtx) {Γ : List (Ty sSig)}
    (a : Expr aOps Γ spqrStatePartsT) (ρ : Env Γ) {Ba : ℕ}
    (ha : ctx.PE a ρ (fun p => (∀ v1, p.1 = some v1 → v1.length ≤ 2 ^ 20) ∧
      SatE (.opt spqrVnT) spqrVnWorkShp p.2.1 ∧
      (∀ ch, p.2.2 = some ch → SpqrChainJoinable ℓ Pt ch)) Ba) :
    ctx.PE (sessPureOp .spqrStateJoin a) ρ (fun bs => bs.length ≤ 352000) (Ba + 2 ^ 37) := by
  have hlen : (AtomicPureOp.eval ℓ Pt .spqrStateJoin (a.eval ρ)).length ≤ 352000 :=
    List.length_take_le (32 * 11000) _
  have hchIo : ∀ ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote, SpqrChainJoinable ℓ Pt ch →
      (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch ≤ 2 ^ 24 := fun ch hch => by
    rcases hch.2 with hlen4 | henc
    · have hoptDir : ∀ x, SatE (.opt spqrDirT) (spqrDirWorkShp ℓ Pt) x →
          (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io x ≤ 1550001 := fun x hx =>
        opt_io_le_c (c := 1550000) x fun d hd => by
          rw [hd] at hx
          have hcur : (d.2.1.length + 31) / 32 ≤ 2 ^ 23 / 9 + 1 := hx.2.1.1
          have htlEnc : (sEnc (.bytes 35) d.2.2.2).length ≤ 2 ^ 23 := hx.2.2.2.2
          rw [aEnc_bytes_length] at htlEnc
          exact (prod_io_le_c (ca := 1) le_rfl (prod_io_le_c (ca := 2 ^ 23 / 9 + 2)
            (show (d.2.1.length + 31) / 32 + 1 ≤ _ by omega)
            (prod_io_le_c (list_io_le_c (a := spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) 3 29026 d.2.2.1
              (hx.2.2.1.1.trans (by
                dsimp only [spqrDirWorkShp, capShp, spqrDirT, spqrPrevEntryT, minEncBits, U32, BV256, B]
                norm_num)) fun _ _ => le_rfl)
              (cb := 30000) (show (d.2.2.2.length + 31) / 32 + 1 ≤ 30000 by omega)))).trans (by decide)
      have hnr : (ch.2.2.2.1.length + 31) / 32 ≤ 2 ^ 23 / 9 + 1 := hch.1.2.2.2.1.1
      have hlks := list_io_le_c (a := spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) 3100010 4 ch.2.2.1 hlen4
        fun lk hlk => (prod_io_le_c (hoptDir _ (hch.1.2.2.1.2 lk hlk).1)
          (hoptDir _ (hch.1.2.2.1.2 lk hlk).2)).trans (by decide)
      exact (prod_io_le_c (ca := 1) le_rfl (prod_io_le_c (ca := 1) le_rfl
        (prod_io_le_c (hlks.trans (by decide : 1 + 3100010 * 4 ≤ 12500000))
          (prod_io_le_c (ca := 2 ^ 23 / 9 + 2) (show (ch.2.2.2.1.length + 31) / 32 + 1 ≤ _ by omega)
            (prod_io_le_c (ca := 1) le_rfl
              (opt_io_le_c (t := spqrParamsT (ℓ := ℓ) (Pt := Pt)) (c := 3) ch.2.2.2.2.2
                fun _ _ => le_rfl)))))).trans (by decide)
    · exact (noPtUnit_io_le_two_mul_encode (spqrChainT (ℓ := ℓ) (Pt := Pt)) rfl spqrChain_noTbl ch).2.trans
        (by omega)
  exact PureE.pureOp_fits ctx .spqrStateJoin a ρ (Bio := 26000000) (ctx.fits64 (by norm_num)) ha
    (valFitsW_bytes_of_le ctx 32 _ (hlen.trans (by norm_num))) (by
      obtain ⟨hv1P, hvnS, hchP⟩ := ha.2.1
      rcases hav : a.eval ρ with ⟨v1?, vn?, ch?⟩
      rw [hav] at hv1P hvnS hchP hlen
      exact (Nat.add_le_add (prod_io_le_c (ca := 33000)
          ((opt_io_le_c (c := 32999) v1? fun v1 hv1 => by
            have := hv1P v1 hv1
            simp only [ty_io_bytes]
            omega).trans (by decide))
          (prod_io_le_c (ca := 25)
            ((opt_io_le_c (c := 24) vn? fun ⟨auth, _, _, par?⟩ hvn => by
              rw [hvn] at hvnS
              have hauth : (sEnc (.bytes 32) auth).length ≤ 577 := hvnS.1.2
              rw [aEnc_bytes_length] at hauth
              have hp := (opt_io_le_c (t := spqrParamsT (ℓ := ℓ) (Pt := Pt)) (c := 3) par?
                fun _ _ => le_rfl).trans (by decide : 3 + 1 ≤ 4)
              dsimp only [spqrVnT, Ty.io, B, U32, atomicSig, AtomicSort.io]
              omega).trans (by decide))
            (opt_io_le_c (t := spqrChainT (ℓ := ℓ) (Pt := Pt)) (c := 2 ^ 24) ch?
              fun ch hch => hchIo ch (hchP ch hch))))
        (show ((AtomicPureOp.eval ℓ Pt .spqrStateJoin (v1?, vn?, ch?)).length + 31) / 32 + 1 ≤ 12000 by
          omega)).trans (by norm_num)) hlen
    (Nat.add_le_add_left (by decide : 1600 * (11200 + 26000000) ≤ 2 ^ 37) Ba)

private theorem PureE.spqrAssembleMsg (ctx : CCtx) {Γ : List (Ty sSig)}
    (a : Expr aOps Γ (.prod U64 (.prod U32 (B 64)))) (ρ : Env Γ) {Ba : ℕ}
    (ha : ctx.PE a ρ (fun p => p.2.2.length ≤ 2 ^ 20) Ba) :
    ctx.PE (sessPureOp .spqrAssembleMsg a) ρ (fun bs => bs.length ≤ 96) (Ba + 2 ^ 26) :=
  PureE.pureOp_fits ctx .spqrAssembleMsg a ρ (Bio := 40000) (ctx.fits64 (by norm_num)) ha
    (valFitsW_bytes_of_le ctx 32 _ ((List.length_take_le 96 _).trans (by norm_num)))
    (by
      have hsfx := ha.2.1
      have hlen : (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (a.eval ρ)).length ≤ 96 := List.length_take_le 96 _
      dsimp only [atomicPureOps, Ops.ioW, AtomicPureOp.dom, AtomicPureOp.cod, Ty.io, U64, U32, B,
        atomicSig, AtomicSort.io]
      omega)
    (List.length_take_le 96 _) (Nat.add_le_add_left (by decide : 1600 * (6 + 40000) ≤ 2 ^ 26) Ba)

/-! ### §3C. SPQR Send & `mkPub*AtomicC` -/

private theorem sat_pqShp_of_len_le {pq' : Bytes} (hpq' : pq'.length ≤ 352000) :
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq' := by
  dsimp only [B, Sat, atomicSig, AtomicSort.blocks, outerPrimCap]
  rw [aEnc_bytes_length]
  change (pq'.length + 31) / 32 ≤ _ ∧ 9 * pq'.length + 1 ≤ _
  omega

/-- Shared `wk1Comp`-bind bridge unifying `spqrSendAtomicC_sessOK` and `spqrRecvAtomicC_sessOK`. -/
private theorem lift_wk1Comp_bind_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {a b : Ty sSig}
    {P : Env Γ → Prop} {Ra : a.denote → Prop} {Q0 Q : b.denote → Prop}
    {inpE : Expr aOps Γ a} {body : Comp aOps (withAtomicSmp I) [a] b} {Be Bb : ℕ}
    (he : ctx.OK P (ctx.lE inpE) (fun _ x => Ra x) Be)
    (hbody0 : ctx.OK (fun ρ0 => Ra (envHd ρ0)) (ctx.lC body) (fun _ y => Q0 y) Bb)
    (hQ : ∀ y, Q0 y → Q y) :
    ctx.OK P (ctx.lC (.bind (.ret inpE) (wk1Comp (Γ := Γ) body))) (fun _ y => Q y) (Be + Bb) := by
  dsimp only [CryptoSOKCtx.lC, wk1Comp]
  rw [liftSessReC_bind, renComp_eq_renameM wk1Ren body, liftSessReC_renameM]
  exact (SessOK.bind he (hbody0.renameM (fun ⦃_⦄ v => wk1Ren v)
    (P' := fun ρ1 : Env (a :: Γ) => P (envTl ρ1) ∧ Ra (envHd ρ1)) (Q' := fun _ y => Q y)
    fun ρ1 hp1 hρ1 => by
      rcases ρ1 with _ | ⟨x, _⟩
      exact ⟨.cons x .nil, hp1.2, ⟨hρ1.1, trivial⟩,
        (fun _ v => by
          rcases v with _ | v'
          · rfl
          · nomatch v'),
        fun _ hy => hQ _ hy⟩)) <~ le_rfl

private theorem PureE.effSalt (ctx : CCtx) {Γ : List (Ty sSig)} (s : Expr aOps Γ (.opt BV256))
    (ρ : Env Γ) {Bs : ℕ} (hs : ctx.PE s ρ (fun _ => True) Bs) :
    ctx.PE (effSaltE s) ρ (fun _ => True) (Bs + 2 ^ 19) :=
  PureE.caseOpt (Qa := fun _ => True) (hs.weaken (fun _ _ _ => trivial) le_rfl)
    (fun _ => (PureE.tinyOp ctx (.bv256Lit 0) rfl .unit ρ PureE.noGrowT).triv (by norm_num))
    (fun _ _ _ => (PureE.noGrowT).leB (Nat.zero_le _))

private theorem ret_emptyPq_sessOK (ctx : CCtx) {Γ : List (Ty sSig)}
    {P : Env Γ → Prop} {Bmax : ℕ} (hB : 2 ^ 19 ≤ Bmax) :
    ctx.OK P (ctx.lC (.ret (.some (.pair (sessPureOp (.bytesLit 32 []) .unit) .none) :
      Expr aOps Γ (.opt (.prod (B 32) (.opt BV256))))))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000) Bmax :=
  ctx.retQF rfl fun ρ _ _ =>
    let hnil := PureE.bytesLit ctx 32 [] (by norm_num) (by norm_num) ρ
    ⟨⟨hnil.1, trivial⟩, fun _ hout => Option.some.inj hout ▸ Nat.zero_le _,
      (Nat.add_le_add hnil.2.2 (Nat.zero_le 0)).trans (by omega)⟩

private theorem spqrSendAtomicC_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (inpE : Expr aOps Γ (.prod (B 32) BV512)) {Be : ℕ}
    (he : ctx.OK P (ctx.lE inpE) (fun _ p => p.1.length ≤ 3600000) Be) :
    ctx.OK P (ctx.lC (spqrSendAtomicC (withAtomicSmp I) inpE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧ out.2.2.length ≤ 96)
      (Be + 4 * w + 2 ^ 39) := by
  refine (lift_wk1Comp_bind_sessOK ctx he
    (Q0 := fun y => ∀ out, y = some out → out.1.length ≤ 352000 ∧ out.2.2.length ≤ 96)
    (Bb := 4 * w + 2 ^ 39) ?_
    (fun _ hy out hout =>
      let ⟨h1, h2⟩ := hy out hout
      ⟨h1, sat_pqShp_of_len_le h1, h2⟩)) <~ (by omega)
  let braidOutT : Ty (e2eSig ℓ) := .prod (EB 32) (.prod EU64 (.prod (.opt (.prod EU64 EBV256)) (EB 64)))
  dsimp only [spqrSendComp, spqrBraidSendC]
  simp only [hlcBind, hlcRet, hlcOpt, hleV0, hleNone]
  refine ctx.bindNG (R := fun _ (p : Bytes × BitVec 512) => p.1.length ≤ 3600000) rfl
    (fun ρ0 hp0 => by
      rcases ρ0 with _ | ⟨_, _⟩
      exact hp0) ?_
  refine ctx.caseOptC (Qa := fun _ parts => StatePartsWF ℓ Pt parts) (Be := 2 ^ 30)
    (Bn := 4 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36) rfl
    (fun ρ1 hp1 _ => PureE.spqrStateSplit ctx
      (csLiftE (.fst .v0 : Expr _ (_ :: [.prod (EB 32) EBV512]) (EB 32))) ρ1
      (PureE.noGrow rfl (by lev_use hp1.2))) ctx.noneOK ?_ (by omega)
  refine ctx.caseOptC (Qa := fun _ (v1 : Bytes) => v1.length ≤ 64000) (Be := 0)
    (Bn := 4 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36) rfl
    (fun ρ2 hp2 _ => PureE.noGrow rfl (by lev_use (spqrStateSplit_parts_post' ctx hp2.2).1))
    (ctx.retCQF rfl fun ρ2 _ _ =>
      let hnil := PureE.bytesLit ctx 32 [] (by norm_num) (by norm_num) ρ2
      ⟨⟨hnil.1, trivial, hnil.1⟩, fun _ hout => Option.some.inj hout ▸ ⟨Nat.zero_le _, Nat.zero_le _⟩,
        (Nat.add_le_add hnil.2.2 (Nat.add_le_add (Nat.zero_le 0) hnil.2.2)).trans (by omega)⟩)
    ?_ (by omega)
  refine ctx.bindOptProjNone
    (Ra := fun _ (res : Bool × Option (liftTy (Pt := Pt) braidOutT).denote) =>
      ∀ bo, res.2 = some bo → bo.1.length ≤ 2 ^ 20 ∧ bo.2.2.2.length ≤ 2 ^ 20)
    (Qb := fun _ (bo : (liftTy (Pt := Pt) braidOutT).denote) => bo.1.length ≤ 2 ^ 20 ∧ bo.2.2.2.length ≤ 2 ^ 20)
    (B₁ := w + 2 ^ 35) (B₂ := 3 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 27) rfl ?_ (fun _ _ h => by lev_use h) ?_ (by omega)
  · change ctx.OK _ (ctx.lE (sessSpqrKemOp .spqrBraidSend _)) _ (w + 2 ^ 35)
    refine ctx.spqrOp8M .spqrBraidSend 600000 2000 (2 ^ 35) rfl
      (fun ρ3 hp3 => by
        rcases ρ3 with _ | ⟨v1, _ | ⟨_, _ | ⟨⟨_, coins⟩, _⟩⟩⟩
        have hv1 : v1.length ≤ 64000 := hp3.2
        dsimp only [AtomicSpqrKemOp.dom, B, BV512, sLayPt]
        simp only [liftExpr, Expr.eval, eval_lift_v0, eval_lift_v2, envHd, envTl, layEnc,
          List.length_append, aEnc_bytes_length ℓ Pt 32 v1,
          show (sEnc .bv512 coins).length = 512 from encode_bv_length coins]
        omega)
      (fun _ ⟨_, bo?⟩ _ hlay ⟨v1', _, _, sfx⟩ hbo => by
        subst hbo
        dsimp only [AtomicSpqrKemOp.cod, B, U64, BV256, sLayPt] at hlay
        simp only [layEnc, List.length_append, List.length_cons, List.length_nil,
          aEnc_bytes_length ℓ Pt 32 v1', aEnc_bytes_length ℓ Pt 64 sfx] at hlay
        dsimp only
        exact ⟨len_le_2pow20_of_9_le (by omega), len_le_2pow20_of_9_le (by omega)⟩) (by norm_num)
  · refine ctx.bindOptNone
      (Qa := fun (out : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × BitVec 32 × BitVec 256) =>
        SpqrChainJoinable ℓ Pt out.1)
      (B₁ := 3 * w + 2 ^ 38) (B₂ := 2 ^ 37 + 2 ^ 27) ?_ ?_ (by omega)
    · let Γ5 : List (Ty (e2eSig ℓ)) :=
        [braidOutT, .prod .bool (.opt braidOutT), EB 32, EPartsT,
          .prod (EB 32) EBV512, .prod (EB 32) EBV512]
      refine (lift_spqrChain_sessOK_of_ctx ctx (Γ := Γ5)
        (c := spqrRunSendChainComp (emptyE2EIface (withAtomicSmp I))
          (.fst (.snd .v3)) (.snd (.snd .v3)) (.fst (.snd (.snd .v0))) (.fst (.snd .v0)))
        (B := 0 + 0 + 0 + 0 + 2 * 2 ^ 36 + 2 ^ 35 + 2 ^ 32) ?_ ?_) <~ ?_
      · exact ok_spqrRunSendChainComp (Γ := Γ5) (mkSpqrChainCtx ctx) (emptyE2ECompLift _)
          (.fst (.snd .v3)) (.snd (.snd .v3)) (.fst (.snd (.snd .v0))) (.fst (.snd .v0))
          (Bvn := 0) (Bch := 0) (Bep := 0) (Bm := 0)
          (ok_ret_noGrow _ rfl fun _ hp5 _ => by
            lev_use (spqrStateSplit_parts_post' ctx hp5.1.1.1.1.1.2).2.2.1)
          (ok_ret_noGrow _ rfl fun _ hp5 _ => by
            lev_use (spqrStateSplit_parts_post' ctx hp5.1.1.1.1.1.2).2.2.2)
          (ok_ret_triv _) (ok_ret_triv _)
      · spqr_chain_ops
      · omega
    · exact ctx.retCQF rfl fun ρ7 hp7 _ => by
        let ρ7' := ρ7
        rcases ρ7 with _ | ⟨⟨ch, msgIdx, _⟩, _ | ⟨_, _ | ⟨⟨v1', mep, _, sfx⟩,
          _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, vn?, _⟩, _⟩⟩⟩⟩⟩⟩
        have hv1' : v1'.length ≤ 2 ^ 20 := hp7.1.1.1.2.1
        have hsfx : sfx.length ≤ 2 ^ 20 := hp7.1.1.1.2.2
        have hvn : SatE (.opt spqrVnT) spqrVnWorkShp vn? :=
          (spqrStateSplit_parts_post' ctx hp7.1.1.1.1.1.1.1.1.2).2.2.1
        have hch : SpqrChainJoinable ℓ Pt ch := hp7.2
        have hj := PureE.spqrStateJoin ctx
          (.pair (.some (.fst .v2)) (.pair (.fst (.snd .v5)) (.some (.fst .v0)))) ρ7'
          (PureE.noGrow rfl ⟨fun _ hv => Option.some.inj hv ▸ hv1', hvn,
            fun _ hc => Option.some.inj hc ▸ hch⟩)
        have hm := PureE.spqrAssembleMsg ctx
          (.pair (.fst (.snd .v2)) (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v2))))) ρ7'
          (PureE.noGrow rfl hsfx)
        exact ⟨⟨hj.1, trivial, hm.1⟩, fun _ hout => Option.some.inj hout ▸
            ⟨List.length_take_le (32 * 11000) _, List.length_take_le 96 _⟩,
          (Nat.add_le_add hj.2.2 (Nat.add_le_add (Nat.zero_le 0) hm.2.2)).trans (by norm_num)⟩

private theorem mkPubRawAtomicC_sessOK (ctx : CCtx) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (inpE : Expr aOps Γ (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32)))))) {Be : ℕ}
    (he : ctx.OK P (ctx.lE inpE) (fun _ p => p.1.length ≤ 3600000 ∧
      ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64) Be) :
    ctx.OK P (ctx.lC (mkPubRawAtomicC (withAtomicSmp I) inpE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧ out.2.2.1.length ≤ 96 ∧
        (∀ addr, out.2.2.2.2 = some addr → addr.length ≤ 64) ∧
        SatE lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      (Be + 4 * w + 2 ^ 39 + 2 ^ 20) := by
  dsimp only [mkPubRawAtomicC]
  refine ctx.bindC he (B₂ := 4 * w + 2 ^ 39 + 2 ^ 20)
    (ctx.bindC (spqrSendAtomicC_sessOK ctx (.pair (.fst .v0) (.fst (.snd .v0)))
      (Be := 0) (ctx.noGrow _ rfl fun _ hp1 _ => by ev_use hp1.2.1)) (B₂ := 2 ^ 19)
    (ctx.retCQF rfl fun ρ2 hp2 _ => by
      rcases ρ2 with _ | ⟨r2, _ | ⟨inp1, ρ0⟩⟩
      exact (PureE.caseOpt (Qa := fun (sv : Bytes × Option (BitVec 256) × Bytes) =>
          sv.1.length ≤ 352000 ∧ SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) sv.1 ∧
            sv.2.2.length ≤ 96)
        (PureE.noGrow rfl hp2.2) (fun _ => PureE.noneE fun _ h => nomatch h)
        (fun sv _ ⟨hpq', hpqSat, hmsg⟩ =>
          let hs := PureE.effSalt ctx (.fst (.snd .v0)) (.cons sv (.cons r2 (.cons inp1 ρ0))) PureE.noGrowT
          ⟨⟨trivial, trivial, trivial, hs.1, trivial⟩, fun _ hout => Option.some.inj hout ▸
            ⟨hpq', hpqSat, hmsg, hp2.1.2.2, sat_u32 _, sat_bytes32_of_len_le_mono hmsg (by omega), sat_bv256 _,
              by change SatE (.opt (B 32)) (3, 577) inp1.2.2.2
                 cases haddr' : inp1.2.2.2 with
                 | none => exact trivial
                 | some av => exact sat_bytes32_of_len_le_mono (hp2.1.2.2 av haddr') (by omega)⟩,
            by simpa only [exprWork, Expr.v0, Expr.v2, Nat.zero_add, Nat.add_zero] using hs.2.2⟩)).leB
        (Nat.zero_add _).le) (by omega)) (by omega)

/-! ### §3D. SPQR Recv & `parseRecv*AtomicC` -/

private def PrepPartsWF (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (parts : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  (∀ v1, parts.1 = some v1 → v1.length ≤ 2 ^ 20) ∧
    Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnWorkShp parts.2.1 ∧
    (∀ ch, parts.2.2 = some ch → SpqrChainRaw ℓ Pt ch)

private theorem lift_spqrRecvPrepStateComp_sessOK (ctx : CCtx) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (parts : Expr eOps Γ EPartsT)
    (msgVer curVer : Expr eOps Γ EU8) (stillNeg : Expr eOps Γ .bool)
    (hng : noGrowE (csLiftE (.pair parts (.pair msgVer (.pair curVer stillNeg)))) = true := by rfl)
    (hprt : ∀ ρ, P ρ → StatePartsWF ℓ Pt ((csLiftE parts).eval ρ)) :
    ctx.OK P (ctx.lC (csLiftCE (spqrRecvPrepStateComp (emptyE2EIface (withAtomicSmp I))
      parts msgVer curVer stillNeg)))
      (fun _ y => ∀ parts', y = some parts' → PrepPartsWF ℓ Pt parts')
      (2 * w + 2 ^ 37) := by
  let argsT : Ty (e2eSig ℓ) := .prod EPartsT (.prod EU8 (.prod EU8 .bool))
  dsimp only [spqrRecvPrepStateComp, spqrNegotiateInitC]
  simp only [hlcBind, hlcRet, hlcIte, hlcOpt, hleV0, hleNone]
  refine ctx.bindNG (R := fun _ (p : (liftTy (Pt := Pt) argsT).denote) => StatePartsWF ℓ Pt p.1) hng hprt ?_
  refine ctx.iteC (Bb := 2 ^ 19) (Bt := 2 * w + 2 ^ 36 + 2 ^ 35) rfl
    (fun ρ1 _ _ => PureE.tinyOpNG ctx .u8Eq rfl _ ρ1 rfl)
    (ctx.retCQF rfl fun ρ1 hp1 _ => (PureE.noGrow rfl fun _ hp' => by
      rcases ρ1 with _ | ⟨_, _⟩
      obtain ⟨hv1, _, hvn, hch⟩ := spqrStateSplit_parts_post' ctx hp1.1.2
      exact Option.some.inj hp' ▸ ⟨fun v1 hv => (hv1 v1 hv).trans (by norm_num), hvn, hch⟩).leB
      (Nat.zero_le _))
    ?_ (by omega)
  refine ctx.iteC_none (Bb := 2 ^ 20) (Bt := 2 * w + 2 ^ 36 + 2 ^ 34 + 2 ^ 21) rfl
    (fun ρ1 _ _ => PureE.andNoGrow ctx
      ((PureE.tinyOpT ctx .u8Lt rfl _ ρ1
        (PureE.pair (PureE.tinyOpT ctx (.u8Lit 0#8) rfl .unit ρ1 PureE.noGrowT) PureE.noGrowT)).leB
        (by norm_num)) rfl) ?_ (by omega)
  refine ctx.caseOptNGNone (Qa := fun _ vn => SatE (.opt spqrVnT) spqrVnWorkShp (some vn))
    rfl (fun _ hp1 _ hvn => (by lev_use hvn) ▸ (spqrStateSplit_parts_post' ctx hp1.1.1.2).2.2.1) ?_
  refine ctx.bindOptProjNone
    (Ra := fun _ (res : Bool × Option (Option Bytes)) =>
      ∀ v1?, res.2 = some v1? → ∀ v1, v1? = some v1 → v1.length ≤ 2 ^ 20)
    (Qb := fun _ (v1? : Option Bytes) => ∀ v1, v1? = some v1 → v1.length ≤ 2 ^ 20)
    (B₁ := w + 2 ^ 34) (B₂ := 2 ^ 36 + 2 ^ 20) rfl ?_ (fun _ _ h => by lev_use h) ?_ (by omega)
  · change ctx.OK _ (ctx.lE (sessSpqrKemOp .spqrNegotiateInit _)) _ (w + 2 ^ 34)
    refine ctx.spqrOp8M .spqrNegotiateInit 1024 800 (2 ^ 34) rfl
      (fun ρ2 hp2 => by
        rcases ρ2 with _ | ⟨⟨auth, dirI, _⟩, _ | ⟨⟨_, mv, _⟩, _⟩⟩
        have hauth : (sEnc (.bytes 32) auth).length ≤ 577 := hp2.2.1.2
        dsimp only [AtomicSpqrKemOp.dom, U8, U32, B, sLayPt]
        simp only [liftExpr, Expr.eval, eval_lift_v0, eval_lift_v1, envHd, envTl, layEnc,
          List.length_append, show (sEnc .u8 mv).length = 8 from encode_bv_length mv,
          show (sEnc .u32 dirI).length = 32 from encode_bv_length dirI]
        omega)
      (fun _ ⟨_, out?⟩ _ hlay v1? hv1? v1 hv1 => by
        subst hv1?
        subst hv1
        dsimp only [AtomicSpqrKemOp.cod, B, sLayPt] at hlay
        simp only [layEnc, List.length_append, List.length_cons, List.length_nil] at hlay
        rw [layEnc_opt_some, layEnc_opt_some] at hlay
        simp only [layEnc, List.length_cons, aEnc_bytes_length ℓ Pt 32 v1] at hlay
        exact len_le_2pow20_of_9_le (by omega)) (by norm_num)
  · refine ctx.bindOptNone (Qa := fun ch => SpqrChainRaw ℓ Pt ch) (B₁ := 2 ^ 36 + 2 ^ 20) (B₂ := 0)
      ?_ ?_ (by omega)
    · exact (lift_spqrChain_sessOK_of_ctx ctx
        (ok_spqrResolveChainComp (mkSpqrChainCtx ctx) (emptyE2ECompLift _)
          (.some .v2) (.snd (.snd (.fst .v3)))
          (ok_ret_noGrow _ rfl fun _ hp4 _ => by lev_use hp4.1.1.1.2)
          (ok_ret_noGrow _ rfl fun _ hp4 _ => by
            lev_use (spqrStateSplit_parts_post' ctx hp4.1.1.1.1.1.1.1.2).2.2.2))) <~ (by omega)
    · exact ctx.retCQF rfl fun ρ6 hp6 _ => by
        rcases ρ6 with _ | ⟨ch, _ | ⟨_, _ | ⟨v1?, _⟩⟩⟩
        have hv1? : ∀ v1, v1? = some v1 → v1.length ≤ 2 ^ 20 := hp6.1.1.1.2
        have hch : SpqrChainRaw ℓ Pt ch := hp6.2
        exact PureE.noGrow rfl fun _ hp' =>
          Option.some.inj hp' ▸ ⟨hv1?, trivial, fun _ hc => Option.some.inj hc ▸ hch⟩

private theorem lift_spqrRecvV1BodyComp_sessOK (ctx : CCtx) {bW : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (stateParts : Expr eOps Γ EPartsT)
    (msgEp : Expr eOps Γ EU64) (msgIdx : Expr eOps Γ EU32) (msgRem : Expr eOps Γ (EB 32))
    (hng : noGrowE (csLiftE (.pair stateParts (.pair msgEp (.pair msgIdx msgRem)))) = true := by rfl)
    (hprt : ∀ ρ, P ρ → PrepPartsWF ℓ Pt ((csLiftE stateParts).eval ρ))
    (hmr : ∀ ρ, P ρ → ((csLiftE msgRem).eval ρ).length ≤ bW) :
    ctx.OK P (ctx.lC (csLiftCE (spqrRecvV1BodyComp (emptyE2EIface (withAtomicSmp I))
      stateParts msgEp msgIdx msgRem)))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000)
      (873 * bW + 25004 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35) := by
  let argsT : Ty (e2eSig ℓ) := .prod EPartsT (.prod EU64 (.prod EU32 (EB 32)))
  let braidOutT : Ty (e2eSig ℓ) := .prod (.opt (.prod EU64 EBV256)) (EB 32)
  let braidResT : Ty (e2eSig ℓ) := .prod .bool (.prod .bool (.opt braidOutT))
  dsimp only [spqrRecvV1BodyComp, spqrBraidRecvC]
  simp only [hlcBind, hlcRet, hlcOpt, hleV0, hleNone]
  refine ctx.bindNG (R := fun _ (p : (liftTy (Pt := Pt) argsT).denote) =>
      PrepPartsWF ℓ Pt p.1 ∧ p.2.2.2.length ≤ bW) hng (fun ρ hp => ⟨hprt ρ hp, hmr ρ hp⟩) ?_
  refine ctx.caseOptC (Qa := fun _ (v1 : Bytes) => v1.length ≤ 2 ^ 20) (Be := 0)
    (Bn := 873 * bW + 25004 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35) rfl
    (fun _ hp1 _ => PureE.noGrow rfl (by lev_use hp1.2.1.1))
    (ret_emptyPq_sessOK ctx (by omega)) ?_ (by omega)
  refine ctx.bindOptProjNone
    (Ra := fun _ (res : (liftTy (Pt := Pt) braidResT).denote) =>
      ∀ bo, res.2.2 = some bo → bo.2.length ≤ 2 ^ 20)
    (Qb := fun _ (bo : Option (BitVec 64 × BitVec 256) × Bytes) => bo.2.length ≤ 2 ^ 20)
    (B₁ := w + (873 * bW + 2 ^ 34 + 2 ^ 33))
    (B₂ := 25003 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 20) rfl ?_ (fun _ _ h => by lev_use h) ?_ (by omega)
  · change ctx.OK _ (ctx.lE (sessSpqrKemOp .spqrBraidRecv _)) _ (w + (873 * bW + 2 ^ 34 + 2 ^ 33))
    refine ctx.spqrOp8M .spqrBraidRecv (9500000 + 9 * bW) 2000 (873 * bW + 2 ^ 34 + 2 ^ 33) rfl
      (fun ρ2 hp2 => by
        rcases ρ2 with _ | ⟨v1, _ | ⟨⟨_, mep, _, mrem⟩, _⟩⟩
        have hmrem : mrem.length ≤ bW := hp2.1.1.2.2
        have hv1 : v1.length ≤ 2 ^ 20 := hp2.2
        dsimp only [AtomicSpqrKemOp.dom, B, U64, sLayPt]
        simp only [liftExpr, Expr.eval, eval_lift_v0, eval_lift_v1, envHd, envTl, layEnc,
          List.length_append, aEnc_bytes_length ℓ Pt 32 v1, aEnc_bytes_length ℓ Pt 32 mrem,
          show (sEnc .u64 mep).length = 64 from encode_bv_length mep]
        omega)
      (fun _ ⟨_, _, bo?⟩ _ hlay ⟨_, v1'⟩ hbo => by
        subst hbo
        dsimp only [AtomicSpqrKemOp.cod, U64, BV256, B, sLayPt] at hlay
        simp only [layEnc, List.length_append, List.length_cons, List.length_nil,
          aEnc_bytes_length ℓ Pt 32 v1'] at hlay
        dsimp only
        exact len_le_2pow20_of_9_le (by omega)) (by omega)
  · refine ctx.bindOptNone
      (Qa := fun (out : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256)) =>
        SpqrChainJoinable ℓ Pt out.1)
      (B₁ := 25003 * w + 2 ^ 38 + 2 ^ 36) (B₂ := 2 ^ 37 + 2 ^ 20) ?_ ?_ (by omega)
    · exact (lift_spqrChain_sessOK_of_ctx ctx
        (ok_spqrRunRecvChainComp (mkSpqrChainCtx ctx) (emptyE2ECompLift _)
          (.fst (.snd (.fst .v3))) (.snd (.snd (.fst .v3))) (.fst .v0) (.fst (.snd .v3))
          (.fst (.snd (.snd .v3))) (Bvn := 0) (Bch := 0) (Bep := 0) (Bm := 0) (Bi := 0)
          (ok_ret_noGrow _ rfl fun _ hp4 _ => by lev_use hp4.1.1.1.1.1.2.1.2.1)
          (ok_ret_noGrow _ rfl fun _ hp4 _ => by lev_use hp4.1.1.1.1.1.2.1.2.2)
          (ok_ret_triv _) (ok_ret_triv _) (ok_ret_triv _))) <~ (by omega)
    · exact ctx.retCQF rfl fun ρ6 hp6 _ => by
        let ρ6' := ρ6
        rcases ρ6 with _ | ⟨⟨ch, _⟩, _ | ⟨_, _ | ⟨⟨_, v1'⟩, _⟩⟩⟩
        have hv1' : v1'.length ≤ 2 ^ 20 := hp6.1.1.1.2
        have hch : SpqrChainJoinable ℓ Pt ch := hp6.2
        have hj := PureE.spqrStateJoin ctx
          (.pair (.some (.snd .v2)) (.pair .none (.some (.fst .v0)))) ρ6'
          (PureE.noGrow rfl ⟨fun _ hvx => Option.some.inj hvx ▸ hv1', trivial,
            fun _ hchx => Option.some.inj hchx ▸ hch⟩)
        exact ⟨⟨hj.1, trivial⟩, fun _ hout => Option.some.inj hout ▸ List.length_take_le (32 * 11000) _,
          (Nat.add_le_add hj.2.2 (Nat.zero_le 0)).trans (by norm_num)⟩

private theorem spqrRecvAtomicC_sessOK (ctx : CCtx) {bW : ℕ} (hbW : Fits w (400 * bW + 2 ^ 31))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} (inpE : Expr aOps Γ (.prod (B 32) (B 32))) {Be : ℕ}
    (he : ctx.OK P (ctx.lE inpE) (fun _ p => p.1.length ≤ 3600000 ∧ p.2.length ≤ bW) Be) :
    ctx.OK P (ctx.lC (spqrRecvAtomicC (withAtomicSmp I) inpE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1)
      (Be + 990 * bW + 25006 * w + 2 ^ 39 + 2 ^ 38) := by
  refine (lift_wk1Comp_bind_sessOK ctx he
    (Q0 := fun y => ∀ out, y = some out → out.1.length ≤ 352000)
    (Bb := 990 * bW + 25006 * w + 2 ^ 39 + 2 ^ 38) ?_
    (fun _ hy out hout => ⟨hy out hout, sat_pqShp_of_len_le (hy out hout)⟩)) <~ (by omega)
  let Γ0 : List (Ty (e2eSig ℓ)) := [.prod (EB 32) (EB 32)]
  unfold spqrRecvComp
  simp only [hlcBind, hlcRet, hlcIte, hlcOpt, hleV0, hleNone]
  refine ctx.bindNG (R := fun _ (p : Bytes × Bytes) => p.1.length ≤ 3600000 ∧ p.2.length ≤ bW) rfl
    (fun ρ0 hp0 => by
      rcases ρ0 with _ | ⟨_, _⟩
      exact hp0) ?_
  refine (liftSessReC_caseOpt_sessOK (Qa := fun _ (pre : BitVec 8 × BitVec 64 × BitVec 32 × Bytes) =>
      pre.2.2.2.length ≤ bW) (Bbody := 873 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35)
    ((ctx.ofSpkRet
      (e := csLiftE (e2ePureOp .spqrParsePreamble (.snd .v0) :
        Expr eOps (.prod (EB 32) (EB 32) :: Γ0) spqrPreambleT.opt)) rfl
      (ok_spqrParsePreamble_core (mkSpqrChainCtx ctx) (9 * bW + 1)
        (fits_mono (by omega) hbW)
        (fits_mono (by
          have := Nat.mul_le_mul_right (2 * ((9 * bW + 1) / 288 + 1) + 17) (Nat.mul_le_mul_left 16 ctx.hw192)
          dsimp only [opFitsK]
          omega) hbW)
        (.snd .v0) (Qc := fun _ _ => True) (Ba := 0)
        (ok_ret_noGrow (.snd .v0) rfl fun _ hp1 _ => ⟨by
          show (sEnc (.bytes 32) _).length ≤ 9 * bW + 1
          rw [aEnc_bytes_length, Expr.eval, eval_v0]
          have := hp1.2.2
          omega, trivial⟩))).conseq (Q' := fun _ y => ∀ pre, y = some pre → pre.2.2.2.length ≤ bW)
      (B' := 117 * bW + 2 ^ 18) (fun _ h => h) (fun _ _ _ hy pre hpreEq => by
        have hb : (sEnc (.bytes 32) pre.2.2.2).length ≤ 9 * bW + 1 := (hpreEq ▸ hy.1).2.2.2.2
        rw [aEnc_bytes_length] at hb
        omega) (by omega)) ctx.noneOK ?_) <~ (by omega)
  refine ctx.caseOptC (Qa := fun _ parts => StatePartsWF ℓ Pt parts) (Be := 2 ^ 30)
    (Bn := 873 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 36 + 2 ^ 34) rfl
    (fun ρ2 hp2 _ => PureE.spqrStateSplit ctx
      (csLiftE (.fst .v1 : Expr _ (spqrPreambleT :: .prod (EB 32) (EB 32) :: Γ0) (EB 32))) ρ2
      (PureE.noGrow rfl (by lev_use hp2.1.2.1))) ctx.noneOK ?_ (by omega)
  let Γ3 : List (Ty (e2eSig ℓ)) := EPartsT :: spqrPreambleT :: .prod (EB 32) (EB 32) :: Γ0
  refine ctx.bindC (R := fun _ _ => True) (B₁ := 2 ^ 22)
    (B₂ := 873 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 35 + 2 ^ 34)
    (ctx.retQF rfl fun ρ3 _ _ =>
      (PureE.letE (Bb := 2 ^ 21)
        ((PureE.caseOpt (Qa := fun _ => True) (B := 2 ^ 19) (PureE.noGrow rfl fun _ _ => trivial)
          (fun _ => PureE.tinyOpNG ctx (.u8Lit 0#8) rfl .unit ρ3 rfl)
          (fun v1 _ _ => PureE.tinyOpNG ctx (.u8Lit 1#8) rfl .unit (.cons v1 ρ3) rfl)).leB
          (B' := 2 ^ 19) (by norm_num))
        fun _ => (PureE.pair (Qb := fun _ => True) (Bb := 2 ^ 20) PureE.noGrowT
          (PureE.caseOpt (Qa := fun _ => True) (B := 2 ^ 20) (PureE.noGrow rfl fun _ _ => trivial)
            (fun _ => (PureE.pair PureE.noGrowT (PureE.u8EqZero ctx _ _ rfl)).triv (by norm_num))
            (fun v _ _ => (PureE.pair (PureE.smallOp ctx .u8OfNat _ _
              (PureE.tinyOp ctx .u32ToNat rfl
                (csLiftE (.fst (.snd (.snd .v0)) : Expr _ (EVnT :: EU8 :: Γ3) EU32)) _ PureE.noGrowT)
              (valFitsW_fixed ctx U8 rfl _) (by
                have hb := (bits_mono (Nat.le_pred_of_lt v.2.2.1.isLt)).trans
                  (by decide : bits (2 ^ 32 - 1) ≤ 32)
                change bits ((sessPureOp .u32ToNat _).eval _) / 256 + 1 + 1 ≤ 50
                rw [eval_sessPureOp]
                dsimp only [AtomicPureOp.eval]
                simp only [liftExpr, Expr.eval, eval_lift_v0, envHd]
                omega) (Q := fun _ => True) trivial)
              PureE.noGrowT).triv (by norm_num)))).triv (by norm_num)).leB (by norm_num))
    ?_ (by omega)
  let Γ4 : List (Ty (e2eSig ℓ)) := (.prod EU8 (.prod EU8 .bool)) :: Γ3
  refine ctx.iteC_none (Bb := 2 ^ 19) (Bt := 873 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 35 + 2 ^ 33) rfl
    (fun ρ4 _ _ => PureE.tinyOpNG ctx .u8Lt rfl _ ρ4 rfl) ?_ (by omega)
  refine ctx.iteC_none (Bb := 2 ^ 19) (Bt := 873 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 35 + 2 ^ 32) rfl
    (fun ρ4 _ _ => PureE.andNoGrow ctx (PureE.tinyOpNG ctx .u8Eq rfl _ ρ4 rfl) rfl) ?_ (by omega)
  refine ctx.iteC (Bb := 2 ^ 20) (Bt := 873 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 35 + 2 ^ 30) rfl
    (fun ρ4 _ _ => PureE.u8EqZero ctx _ ρ4 rfl) (ret_emptyPq_sessOK ctx (by omega)) ?_ (by omega)
  refine ctx.iteC (Bb := 2 ^ 19) (Bt := 873 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 35 + 2 ^ 29) rfl
    (fun ρ4 _ _ => PureE.tinyOpNG ctx .u8Lt rfl _ ρ4 rfl)
    ((lift_spqrChain_sessOK_of_ctx ctx
      (ok_spqrRecvGreaterComp (Γ := Γ4) (mkSpqrChainCtx ctx) (emptyE2ECompLift _) .v1
        (.fst (.snd (.snd .v2))) (Bp := 0) (Bm := 0)
        (ok_ret_noGrow _ rfl fun ρ4 hp4 _ => by lev_use (spqrStateSplit_parts_post' ctx hp4.1.1.1.1.1.2).2)
        (ok_ret_triv _))).conseq (fun _ h => h)
      (fun _ _ _ hy out hout => by
        subst hout
        have hb : (sEnc (.bytes 32) out.1).length ≤ 9 * 352000 + 1 := hy.1.2
        rw [aEnc_bytes_length] at hb
        omega) (by omega)) ?_ (by omega)
  exact ctx.bindOptNone (Qa := fun parts' => PrepPartsWF ℓ Pt parts')
    (B₁ := 2 * w + 2 ^ 37) (B₂ := 873 * bW + 25004 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35)
    ((lift_spqrRecvPrepStateComp_sessOK ctx (Γ := Γ4) .v1 (.fst .v2) (.fst .v0) (.snd (.snd .v0))
      rfl fun ρ4 hp4 => by lev_use hp4.1.1.1.1.1.2) <~ (by omega))
    ((lift_spqrRecvV1BodyComp_sessOK ctx (bW := bW) (Γ := EPartsT :: .opt EPartsT :: Γ4)
      .v0 (.fst (.snd .v4)) (.fst (.snd (.snd .v4))) (.snd (.snd (.snd .v4))) rfl
      (fun ρ6 hp6 => eval_lift_v0 ρ6 ▸ hp6.2)
      (fun ρ6 hp6 => by lev_use hp6.1.1.1.1.1.1.1.1.1.1.2))
      <~ (by omega)) (by omega)

private theorem PureE.signalMsgParse (ctx : CCtx) {bW : ℕ}
    (hbW : Fits w (400 * bW + 2 ^ 31)) {Γ : List (Ty sSig)} (a : Expr aOps Γ (B 32)) (ρ : Env Γ)
    {Ba : ℕ} (ha : ctx.PE a ρ (fun bs => bs.length ≤ bW) Ba) :
    ctx.PE (sessPureOp .signalMsgParse a) ρ
      (fun v => ∀ sp, v = some sp → sp.2.1.length ≤ bW ∧ sp.2.2.1.length ≤ bW ∧
        (∀ addr, sp.2.2.2 = some addr → addr.length ≤ bW)) (Ba + 200 * bW + 52000000) := by
  let bs : ℕ × ℕ := ((bW + 31) / 32, 9 * bW + 1)
  have hSat := (outerPureHooks_sound ℓ Pt ctx.hPt768 .signalMsgParse bs (a.eval ρ)
    (sat_bytes32_of_len_le ha.2.1)).1
  have hlenOf : ∀ x : Bytes, SatE (B 32) bs x → x.length ≤ bW := fun x hx => by
    have hb : (sEnc (.bytes 32) x).length ≤ 9 * bW + 1 := hx.2
    rw [aEnc_bytes_length] at hb
    omega
  have hsp : ∀ sp, AtomicPureOp.eval ℓ Pt .signalMsgParse (a.eval ρ) = some sp →
      sp.2.1.length ≤ bW ∧ sp.2.2.1.length ≤ bW ∧
        ∀ addr, sp.2.2.2 = some addr → addr.length ≤ bW := fun sp hp => by
    have hs : SatE (.opt signalParsedT) (((1, 8), ((2, 256), ((1, 32), (1, 32)))), (bs, (bs, bs)))
        (some sp) := hp ▸ hSat
    exact ⟨hlenOf _ hs.2.1, hlenOf _ hs.2.2.1, fun addr had => by
      have h3 := hs.2.2.2
      rw [had] at h3
      exact hlenOf _ h3⟩
  have hbw : Fits w (9 * bW + 1) := fits_mono (by omega) hbW
  have hio : (atomicPureOps ℓ Pt).ioW .signalMsgParse (a.eval ρ) ≤ 4 * (bW / 32) + 35 := by
    have hin : (B (ℓ := ℓ) (Pt := Pt) 32).io (a.eval ρ) ≤ bW / 32 + 2 := by
      have := ha.2.1
      simp only [ty_io_bytes]
      omega
    have hout : (Ty.opt (signalParsedT (ℓ := ℓ) (Pt := Pt))).io
        (AtomicPureOp.eval ℓ Pt .signalMsgParse (a.eval ρ)) ≤ 3 * (bW / 32) + 30 := by
      cases hp : AtomicPureOp.eval ℓ Pt .signalMsgParse (a.eval ρ) with
      | none => exact Nat.succ_le_succ (Nat.zero_le _)
      | some sp =>
          obtain ⟨hct, hpq, had⟩ := hsp sp hp
          have hadIo := (opt_io_le_c (c := bW / 32 + 2) sp.2.2.2 fun av hav => by
            have := had av hav
            simp only [ty_io_bytes]
            omega).trans (by omega : 1 + (bW / 32 + 2) ≤ bW / 32 + 3)
          change 1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((sp.2.1.length + 31) / 32 + 1) +
            (1 + ((sp.2.2.1.length + 31) / 32 + 1) + (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io sp.2.2.2))) ≤ _
          omega
    exact (Nat.add_le_add hin hout).trans (by omega)
  have hCaps : Caps w (.opt (signalParsedT (ℓ := ℓ) (Pt := Pt)))
      (((1, 8), ((2, 256), ((1, 32), (1, 32)))), (bs, (bs, bs))) :=
    ⟨⟨ctx.fits64 (by norm_num), ⟨ctx.fits64 (by norm_num),
      ⟨ctx.fits64 (by norm_num), ctx.fits64 (by norm_num)⟩⟩⟩, ⟨hbw, ⟨hbw, hbw⟩⟩⟩
  exact PureE.pureOp_fits ctx .signalMsgParse a ρ (Bio := 4 * (bW / 32) + 35)
    (bio_fits_of_fits400 hbW (by omega)) ha (valFitsW_of_sat sEnc w _ _ _ hCaps hSat) hio hsp
    (by
      change Ba + 1600 * ((ℓ / 32 + 18) + (4 * (bW / 32) + 35)) ≤ _
      have := ctx.hℓ
      omega)

private theorem PureE.addrCheck (ctx : CCtx) {bW : ℕ} (hbW : Fits w (400 * bW + 2 ^ 31))
    (idA idB : IdentityKey) {Γ : List (Ty sSig)} (qBE : Expr aOps Γ .bool)
    (addrs : Expr aOps Γ (.opt (B 32))) (ρ : Env Γ)
    (hq : ctx.PE qBE ρ (fun _ => True) 0)
    (had : ctx.PE addrs ρ (fun v => ∀ addr, v = some addr → addr.length ≤ bW) 0) :
    ctx.PE (addrCheckE idA idB qBE addrs) ρ (fun _ => True) (50 * bW + 1500000) := by
  dsimp only [addrCheckE, eLet]
  refine (PureE.letE (Bb := 50 * bW + 200000)
    (PureE.pair had (PureE.iteChoice hq
      (PureE.optBytesLit36 ctx (paramsV1 C K_ml idA idB).addrAB (serializedPartyAddresses_len_le_36 .A .B) ρ)
      (PureE.optBytesLit36 ctx (paramsV1 C K_ml idA idB).addrBA (serializedPartyAddresses_len_le_36 .B .A) ρ)))
    (fun ⟨hadP, hexpP⟩ => (PureE.caseOpt (Qa := fun (ad : Bytes) => ad.length ≤ bW) (B := 50 * bW + 200000)
      (PureE.noGrow rfl hadP) (fun _ => (PureE.noGrowT).leB (Nat.zero_le _)) fun ad _ hadL =>
      (PureE.caseOpt (Qa := fun (ex : Bytes) => ex.length ≤ 36) (B := 50 * bW + 200000)
        (PureE.noGrow rfl hexpP) (fun _ => (PureE.noGrowT).leB (Nat.zero_le _)) fun ex _ hexL =>
          PureE.pureOp_fits ctx (.bytesEq 32 32) (.pair .v1 .v0) _ (Bio := bW / 32 + 10)
            (bio_fits_of_fits400 hbW (by omega)) PureE.noGrowT trivial
            (by
              change 1 + ((ad.length + 31) / 32 + 1) + ((ex.length + 31) / 32 + 1) + 1 ≤ _
              omega)
            trivial (by
              change 0 + 1600 * (64 + (bW / 32 + 10)) ≤ _
              omega)).leB
        (Nat.zero_add _).le).leB (Nat.zero_add _).le)).leB (by omega)

private theorem parseBodyE_lct_ok (ctx : CCtx) {bW : ℕ} (hbW : Fits w (400 * bW + 2 ^ 31))
    {Γ : List (Ty sSig)} (rv : Bytes × Option (BitVec 256))
    (rOpt : Option (Bytes × Option (BitVec 256)))
    (sp : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote)
    (qb : Bool) (pq0 w0 : Bytes) (ρ0 : Env Γ) (hw0Len : w0.length ≤ bW) (hw9 : 9 ≤ w0.length) :
    let Γb : List (Ty sSig) := (.prod (B 32) (.opt BV256)) :: (.opt (.prod (B 32) (.opt BV256))) ::
      signalParsedT :: (.prod .bool (.prod (B 32) (B 32))) :: Γ
    let wE : Expr aOps Γb (B 32) := .snd (.snd .v3)
    let n8E : Expr aOps Γb .nat := .sub (sOpPure (.bytesLen 32) wE) (.nat 8)
    let ctrNE : Expr aOps Γb .nat := .add (sOpPure .u32ToNat (.fst (.snd (.snd (.fst .v2))))) (.nat 1)
    let lctPartE : Expr aOps Γb (lctT (ℓ := ℓ) (Pt := Pt)) :=
      .pair ctrNE (.pair (.pair (sOpPure (.bytesTake 32) (.pair n8E wE)) (sOpPure .bytesToU64Le
        (sOpPure (.bytesTakeK 32 8) (sOpPure (.bytesDrop 32) (.pair n8E wE))))) (effSaltE (.snd .v0)))
    let ρ4' : Env Γb := .cons rv (.cons rOpt (.cons sp (.cons (qb, (pq0, w0)) ρ0)))
    exprFitsW w sEnc lctPartE ρ4' ∧ (lctPartE.eval ρ4').1 ≤ 2 ^ 32 ∧
      (lctPartE.eval ρ4').2.1.1.length + 8 ≤ w0.length ∧
      exprWork ctx.WD.f lctPartE ρ4' ≤ 360 * bW + 2000000 := by
  intro Γb wE n8E ctrNE lctPartE ρ4'
  have hbl := PureE.bytesLen32 ctx hbW wE ρ4' (PureE.noGrow rfl hw0Len)
  have hn8Eq : n8E.eval ρ4' = w0.length - 8 := congrArg (· - 8) hbl.2.1
  have hk8Le : w0.length - 8 ≤ bW := (Nat.sub_le _ 8).trans hw0Len
  have hBits := bits_div256_zero_of_fits ctx hbW hk8Le
  have hBio := bio_fits_of_fits400 hbW (Bio := 2 * (bW / 32) + 10) (by omega)
  have hn8 : ctx.PE n8E ρ4' (fun k => k ≤ bW) (50 * bW + 50000) :=
    ⟨⟨hbl.1, ctx.fits64 (by norm_num)⟩, hn8Eq ▸ hk8Le, (Nat.add_le_add_right hbl.2.2 0).trans (by omega)⟩
  have hPair := PureE.pair hn8 (PureE.noGrowT (e := wE))
  have hIo : ∀ bs : Bytes, bs.length ≤ bW →
      1 + (bits (n8E.eval ρ4') / 256 + 1) + ((w0.length + 31) / 32 + 1) +
        ((bs.length + 31) / 32 + 1) ≤ 2 * (bW / 32) + 10 := fun _ hbs => by
    rw [hn8Eq]
    omega
  have htkL : (w0.take (n8E.eval ρ4')).length ≤ bW := (List.length_take_le' _ w0).trans hw0Len
  have hdrL : (w0.drop (n8E.eval ρ4')).length ≤ bW := List.length_drop ▸ (Nat.sub_le _ _).trans hw0Len
  have htk := PureE.pureOp_fits ctx (.bytesTake 32) (.pair n8E wE) ρ4' hBio hPair
    (valFitsW_bytes_of_fits hbW 32 _ (htkL.trans (by omega))) (hIo _ htkL)
    (Q := fun bs => bs.length ≤ bW) htkL (B := 150 * bW + 200000) (by
      change 50 * bW + 50000 + 0 + 1600 * (32 + 1 + (2 * (bW / 32) + 10)) ≤ _
      omega)
  have hdr := PureE.pureOp_fits ctx (.bytesDrop 32) (.pair n8E wE) ρ4' hBio hPair
    (valFitsW_bytes_of_fits hbW 32 _ (hdrL.trans (by omega))) (hIo _ hdrL)
    (Q := fun bs => bs.length ≤ bW) hdrL (B := 150 * bW + 200000) (by
      change 50 * bW + 50000 + 0 + 1600 * (32 + 1 + (2 * (bW / 32) + 10)) ≤ _
      omega)
  have htk8 := PureE.pureOp_fits ctx (.bytesTakeK 32 8) _ ρ4' (Bio := bW / 32 + 10)
    (bio_fits_of_fits400 hbW (by omega)) hdr
    (valFitsW_bytes_of_le ctx 8 _ ((List.length_take_le 8 _).trans (by norm_num))) (by
      have h1 : ((sessPureOp (.bytesDrop 32) (.pair n8E wE)).eval ρ4').length ≤ bW := hdr.2.1
      have h2 : (List.take (8 : ℕ+).val ((sessPureOp (.bytesDrop 32) (.pair n8E wE)).eval ρ4')).length ≤ 8 :=
        List.length_take_le 8 _
      dsimp only [atomicPureOps, Ops.ioW, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
        Ty.io, atomicSig, AtomicSort.io, B]
      omega)
    (Q := fun bs => bs.length ≤ 8) (List.length_take_le 8 _) (B := 200 * bW + 300000) (by
      change 150 * bW + 200000 + 1600 * (32 + 8 + (bW / 32 + 10)) ≤ _
      omega)
  have hu64 := (PureE.smallOp ctx .bytesToU64Le _ ρ4' htk8 (valFitsW_fixed ctx U64 rfl _) (by
    have h1 : ((sessPureOp (.bytesTakeK 32 8) _).eval ρ4').length ≤ 8 := htk8.2.1
    change (_ + 31) / 32 + 1 + 1 ≤ 50
    omega) (Q := fun _ => True) trivial).leB (B' := 200 * bW + 550000) (by omega)
  have hctr := PureE.ctrAdd1 ctx (.fst (.snd (.snd (.fst .v2)))) ρ4' PureE.noGrowT
  have hctrEq : ctrNE.eval ρ4' = sp.1.2.2.1.toNat + 1 := hctr.2.1
  have hsalt := PureE.effSalt ctx (.snd .v0) ρ4' PureE.noGrowT
  refine ⟨⟨hctr.1, ⟨htk.1, hu64.1⟩, hsalt.1⟩,
    show ctrNE.eval ρ4' ≤ 2 ^ 32 from hctrEq.symm ▸ Nat.succ_le_of_lt sp.1.2.2.1.isLt, ?_,
    (Nat.add_le_add hctr.2.2 (Nat.add_le_add (Nat.add_le_add htk.2.2 hu64.2.2) hsalt.2.2)).trans (by omega)⟩
  change (w0.take (n8E.eval ρ4')).length + 8 ≤ w0.length
  rw [hn8Eq, List.length_take, Nat.min_eq_left (Nat.sub_le _ 8)]
  omega

private theorem parseBodyE_some_sessOK (ctx : CCtx) {bW : ℕ} (hbW : Fits w (400 * bW + 2 ^ 31))
    (Bc : ℕ) (hBc : Bc < 2 ^ 64) {Γ : List (Ty sSig)} (Pw : Env Γ → Bytes → Prop) :
    ctx.OK (fun ρ4 : Env ((.prod (B 32) (.opt BV256)) :: (.opt (.prod (B 32) (.opt BV256))) ::
        signalParsedT :: (.prod .bool (.prod (B 32) (B 32))) :: Γ) =>
      let rv := envHd ρ4
      let inp0 := envHd (envTl (envTl (envTl ρ4)))
      let ρ0 := envTl (envTl (envTl (envTl ρ4)))
      (rv.1.length ≤ 352000 ∧ SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) rv.1) ∧
      inp0.2.2.length ≤ bW ∧ 9 ≤ inp0.2.2.length ∧ Pw ρ0 inp0.2.2)
      (ctx.lE (.some (parseBodyE Bc)))
      (fun ρ4 y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧ out.2.1 ≤ Bc ∧
        SatE (.opt PtT) (1, 768) out.2.2.2.1 ∧ out.2.2.2.2.1 ≤ 2 ^ 32 ∧
        (∃ w0, Pw (envTl (envTl (envTl (envTl ρ4)))) w0 ∧
          out.2.2.2.2.2.1.1.length + 8 ≤ w0.length ∧ w0.length ≤ bW))
      (360 * bW + w + 2 ^ 23) := by
  dsimp only [parseBodyE]
  refine (liftSessReE_some_sessOK (liftSessReE_pair_sessOK
    (Qa := fun _ (b : Bytes) => b.length ≤ 352000 ∧ SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) b)
    (Ba := 0) (ctx.noGrow (.fst .v0) rfl fun _ hp4 _ => by ev_use hp4.1)
    (liftSessReE_pair_sessOK (Qa := fun _ (c : ℕ) => c ≤ Bc) (Ba := 2 ^ 20)
      (ctx.retQF rfl fun ρ4 _ _ => by
        have ha := (PureE.ctrAdd1 ctx (.fst (.snd (.snd (.fst .v2)))) ρ4 PureE.noGrowT).triv le_rfl
        have hBcFit : Fits w Bc := ctx.fits64 hBc
        have hlt : ctx.PE (.lt (.add (sOpPure .u32ToNat (.fst (.snd (.snd (.fst .v2))))) (.nat 1)) (.nat Bc))
            ρ4 (fun _ => True) (2 ^ 19) :=
          ⟨⟨ha.1, hBcFit⟩, trivial, (Nat.add_le_add_right ha.2.2 0).trans le_rfl⟩
        exact (PureE.ite (b := .nat Bc) (Bc := 2 ^ 19) (B := 2 ^ 19) (Q := fun c => c ≤ Bc) hlt
          (fun h => ⟨ha.1, Nat.le_of_lt (of_decide_eq_true h)⟩) (fun _ => ⟨hBcFit, le_rfl⟩)
          ha.2.2 (Nat.zero_le _)).leB (B' := 2 ^ 20) (by norm_num))
      (liftSessReE_pair_sessOK (Ba := 0) (ctx.noGrowT (.fst (.snd (.fst .v2))))
        (liftSessReE_pair_sessOK (Qa := fun _ pt? => SatE (.opt PtT) (1, 768) pt?) (Ba := w + 800000)
          ((ctx.ptDecOK (Ba := 0) (ctx.noGrow (.fst (.snd (.fst .v2))) rfl fun _ _ _ => sat_pk _)) <~
            (by omega))
          (Qb := fun ρ4 (lct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
            lct.1 ≤ 2 ^ 32 ∧ ∃ w0, Pw (envTl (envTl (envTl (envTl ρ4)))) w0 ∧
              lct.2.1.1.length + 8 ≤ w0.length ∧ w0.length ≤ bW)
          (ctx.retQF rfl fun ρ4 hp4 _ => by
            rcases ρ4 with _ | ⟨rv, _ | ⟨rOpt, _ | ⟨sp, _ | ⟨⟨qb, pq0, w0⟩, ρ0⟩⟩⟩⟩
            obtain ⟨hf, h1, h2, hw⟩ := parseBodyE_lct_ok ctx hbW rv rOpt sp qb pq0 w0 ρ0 hp4.2.1 hp4.2.2.1
            exact ⟨hf, ⟨h1, w0, hp4.2.2.2, h2, hp4.2.1⟩, hw⟩)))))).conseq
    (fun _ h => h) (fun _ _ _ ⟨_, hEq, h1, h2, _, h4, h5, h6⟩ _ hout =>
      Option.some.inj (hEq.symm.trans hout) ▸ ⟨h1.1, h1.2, h2, h4, h5, h6⟩) (by omega)

private theorem parseRecvRawAtomicC_pw_impl (ctx : CCtx) {bW : ℕ} (hbW : Fits w (400 * bW + 2 ^ 31))
    (idA idB : IdentityKey) (Bc : ℕ) (hBc : Bc < 2 ^ 64) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {Pw : Env Γ → Bytes → Prop} (inpE : Expr aOps Γ (.prod .bool (.prod (B 32) (B 32)))) {Be : ℕ}
    (he : ctx.OK P (ctx.lE inpE)
      (fun ρ p => p.2.1.length ≤ 3600000 ∧ p.2.2.length ≤ bW ∧ Pw ρ p.2.2) Be) :
    ctx.OK P (ctx.lC (parseRecvRawAtomicC (withAtomicSmp I) idA idB Bc inpE))
      (fun ρ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧ out.2.1 ≤ Bc ∧
        SatE (.opt PtT) (1, 768) out.2.2.2.1 ∧ out.2.2.2.2.1 ≤ 2 ^ 32 ∧
        (∃ w0, Pw ρ w0 ∧ out.2.2.2.2.2.1.1.length + 8 ≤ w0.length ∧ w0.length ≤ bW))
      (Be + 1650 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27) := by
  dsimp only [parseRecvRawAtomicC]
  refine ctx.bindC he ?_ (B₂ := 1650 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27) (by omega)
  let t0 : Ty sSig := .prod .bool (.prod (B 32) (B 32))
  let InpOK : Env (t0 :: Γ) → Prop := fun ρ1 => (envHd ρ1).2.1.length ≤ 3600000 ∧
    (envHd ρ1).2.2.length ≤ bW ∧ 9 ≤ (envHd ρ1).2.2.length ∧ Pw (envTl ρ1) (envHd ρ1).2.2
  refine ctx.iteC_none (Bb := 50 * bW + 50000)
    (Bt := 1600 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 26 + 2 ^ 25) rfl
    (fun ρ1 hp1 _ =>
      let hbl := PureE.bytesLen32 ctx hbW (.snd (.snd .v0)) ρ1 (PureE.noGrow rfl (by ev_use hp1.2.2.1))
      ⟨⟨hbl.1, ctx.fits64 (by norm_num)⟩, trivial, (Nat.add_le_add hbl.2.2 (Nat.zero_le 0)).trans (by omega)⟩)
    (SessOK.conseq (P := InpOK) ?_ (fun ρ1 hp1 => by
      rcases ρ1 with _ | ⟨⟨qb, pq0, w0⟩, ρ0⟩
      exact ⟨hp1.1.2.1, hp1.1.2.2.1, Nat.not_lt.mp (of_decide_eq_false (by
        have h2 := hp1.2
        simp only [Expr.eval, sOpPure, eval_sessPureOp, eval_v0, envHd] at h2
        dsimp only [AtomicPureOp.eval] at h2
        exact h2)),
        hp1.1.2.2.2⟩) (fun _ _ _ h => h) le_rfl) (by omega)
  refine ctx.caseOptC
    (Qa := fun _ (sp : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote) =>
      sp.2.1.length ≤ bW ∧ sp.2.2.1.length ≤ bW ∧ ∀ addr, sp.2.2.2 = some addr → addr.length ≤ bW)
    (Be := 200 * bW + 52000000) (Bn := 1400 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 25) rfl
    (fun ρ1 hp1 _ => (PureE.signalMsgParse ctx hbW (.snd (.snd .v0)) ρ1
      (PureE.noGrow rfl (by ev_use hp1.2.1))).weaken id (by omega)) ctx.noneOK ?_ (by omega)
  refine ctx.iteC_none (Bb := 50 * bW + 1500000)
    (Bt := 1350 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 24)
    (by
      dsimp only [addrCheckE, eLet, qFree, optBytesLitE]
      cases (paramsV1 C K_ml idA idB).addrAB
      all_goals cases (paramsV1 C K_ml idA idB).addrBA
      all_goals rfl)
    (fun ρ2 hp2 _ => PureE.addrCheck ctx hbW idA idB (.fst .v1) (.snd (.snd (.snd .v0))) ρ2
      PureE.noGrowT (PureE.noGrow rfl (by ev_use hp2.2.2.2))) ?_ (by omega)
  refine ctx.bindC
    (R := fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1)
    (B₁ := 0 + 990 * bW + 25006 * w + 2 ^ 39 + 2 ^ 38) (B₂ := 360 * bW + w + 2 ^ 23)
    (spqrRecvAtomicC_sessOK ctx hbW (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v0)))) (Be := 0)
      (ctx.noGrow _ rfl fun ρ2 hp2 _ => by ev_use ⟨hp2.1.1.1.1, hp2.1.2.2.1⟩))
    ?_ (by omega)
  exact (liftSessReE_caseOpt_sessOK
    (Qa := fun _ (rv : Bytes × Option (BitVec 256)) =>
      rv.1.length ≤ 352000 ∧ SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) rv.1)
    (Be := 0) (Bbody := 360 * bW + w + 2 ^ 23)
    (ctx.noGrow .v0 rfl fun ρ3 hp3 _ => eval_v0 ρ3 ▸ hp3.2) ctx.noneOK
    ((parseBodyE_some_sessOK ctx hbW Bc hBc Pw).conseq
      (fun _ hp4 => ⟨hp4.2, hp4.1.1.1.1.1.2⟩) (fun _ _ _ h => h) le_rfl)) <~ (by omega)

/-! ### §3E. Snapshot Candidate Scan, Chain-Key Iteration, & `knownSeedDecryptAtomicFastC` -/

private theorem rootCreateChain_caseOpt_sessOK (ctx : CCtx) {Γ : List (Ty sSig)}
    {P : Env Γ → Prop} {Q : Env Γ → Option (candT ℓ Pt).denote → Prop}
    (argE : Expr aOps Γ (.prod BV256 (.prod PK BV256))) (hng : noGrowE argE = true := by rfl)
    {body : Expr aOps (.prod BV256 BV256 :: Γ) (.opt (candT ℓ Pt))} {Bb : ℕ}
    (hNone : ∀ ρ, P ρ → Q ρ none)
    (hbody : ctx.OK (fun ρ' => P (envTl ρ') ∧ True) (ctx.lE body) (fun ρ' y => Q (envTl ρ') y) Bb) :
    ctx.OK P (ctx.lE (.caseOpt (sOpSym .sessionRootCreateChain argE) .none body)) Q
      (w + 2 ^ 20 + Bb) :=
  liftSessReE_caseOpt_sessOK (Qa := fun _ _ => True)
    ((ctx.symOp1024 .sessionRootCreateChain ((1, 256), ((2, 256), (1, 256))) rfl
      (ctx.noGrow argE hng fun _ _ _ => ⟨sat_bv256 _, sat_pk _, sat_bv256 _⟩)
      (by
        change 0 + 97 * (24 + 0 + (256 + (256 + 256))) + w + 680798 ≤ w + 2 ^ 20
        omega)).conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
    (ctx.noneOK' hNone) hbody

private theorem PureE.ckCandNat (ctx : CCtx) {Γ : List (Ty sSig)} (ckKeyE : Expr aOps Γ BV256)
    (ckIdxNatE nNatE lckNatE : Expr aOps Γ .nat) (ρ : Env Γ) {Bk Bi Bn Bl Lck : ℕ}
    (hk : ctx.PE ckKeyE ρ (fun _ => True) Bk) (hi : ctx.PE ckIdxNatE ρ (fun _ => True) Bi)
    (hn : ctx.PE nNatE ρ (fun _ => True) Bn) (hl : ctx.PE lckNatE ρ (fun v => v ≤ Lck) Bl) :
    ctx.PE (ckCandNatE ckKeyE ckIdxNatE nNatE lckNatE) ρ
      (fun v => ∀ k d, v = some (.inr (k, d)) → d ≤ Lck) (Bk + Bi + Bn + Bl) := by
  dsimp only [ckCandNatE, eLet]
  refine (PureE.letE (Bb := 0) (PureE.pair hk (PureE.pair hi (PureE.pair hn hl))) fun h =>
    PureE.noGrow rfl fun k d hev => by
      dsimp only [Expr.v0, Expr.eval, Env.get_cons_zero] at hev
      by_cases h1 : nNatE.eval ρ < ckIdxNatE.eval ρ
      · simp only [h1, decide_true, ↓reduceIte] at hev
        cases hev
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hev
        by_cases h2 : lckNatE.eval ρ < nNatE.eval ρ - ckIdxNatE.eval ρ
        · simp only [h2, decide_true, ↓reduceIte] at hev
          cases hev
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte] at hev
          cases hev
          exact (Nat.not_lt.mp h2).trans h.2.2.2).leB (by omega)

private theorem PureE.ghostStateSplit0 (ctx : CCtx) {Γ : List (Ty sSig)}
    (a : Expr aOps Γ (GhostStT (ℓ := ℓ) (Pt := Pt))) {ρ : Env Γ}
    (hng : noGrowE a = true := by rfl) (hgs : GhostSnapWF (a.eval ρ)) :
    ctx.PE (sOpPure .ghostStateSplit a) ρ (fun _ => True) (2 ^ 33) :=
  PureE.pureOp_fits ctx .ghostStateSplit a ρ (Bio := 2 ^ 22) (ctx.fits64 (by norm_num))
    (PureE.noGrow hng hgs) (ghostSnapWF_valFitsW_parts (ℓ := ℓ) (Pt := Pt) ctx.hw64 hgs)
    (ghostSnapWF_ioW_split (ℓ := ℓ) (Pt := Pt) ctx.hw64 ctx.hw192 hgs).1 trivial
    (by decide : 0 + 1600 * (16 + 2 ^ 22) ≤ 2 ^ 33)

/-- Shared `letE` + `candT` post-weakening + `iteNone` wrapper for `candK1EntryE`/`candK3EntryE`. -/
private theorem PureE.candGuardWrap {ctx : CCtx} {Lck : ℕ} {Γ : List (Ty sSig)} {a : Ty sSig}
    {e : Expr aOps Γ a} {cond : Expr aOps (a :: Γ) .bool}
    {body : Expr aOps (a :: Γ) (.opt (candT ℓ Pt))} {ρ : Env Γ} {Qa : a.denote → Prop}
    (hngE : noGrowE e = true := by rfl) (hngC : noGrowE cond = true := by rfl)
    (ha : Qa (e.eval ρ))
    (hbody : Qa (e.eval ρ) →
      ctx.PE body (.cons (e.eval ρ) ρ) (fun y => ∀ k d, y = some (.inr (k, d)) → d ≤ Lck) (2 ^ 34)) :
    ctx.PE (.letE e (.ite cond body .none)) ρ
      (fun y => ∀ b, y = some b → ∀ k d, b = .inr (k, d) → d ≤ Lck) (2 ^ 34) :=
  (PureE.letE (Bb := 2 ^ 34) (PureE.noGrow hngE ha) fun h =>
    (PureE.iteNone (B := 2 ^ 34) (PureE.noGrowT hngC) (hbody h) fun _ _ hm => nomatch hm).leB
      (by omega)).weaken
    (fun h b hb k d hbk => h k d (hbk ▸ hb)) (by omega)

private theorem PureE.candSenderCase (ctx : CCtx) {Γ : List (Ty sSig)} {α : Ty sSig}
    {scE : Expr aOps Γ (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt)))}
    {pkE : Expr aOps (drSenderChainT (ℓ := ℓ) (Pt := Pt) :: Γ) (.prod PK PK)}
    {body : Expr aOps (drSenderChainT (ℓ := ℓ) (Pt := Pt) :: Γ) (.opt α)} {ρ : Env Γ}
    {Q : Option α.denote → Prop} {Bsc : ℕ} (hsc : ctx.PE scE ρ (fun _ => True) Bsc)
    (hngPk : noGrowE pkE = true := by rfl) (hNone : Q none)
    (hbody : ∀ sc, ctx.PE body (.cons sc ρ) Q (2 ^ 19)) :
    ctx.PE (.caseOpt scE .none (.ite (sOpPure .pkEq pkE) body .none)) ρ Q (Bsc + 2 ^ 20) :=
  PureE.caseOpt (Qa := fun _ => True) (B := 2 ^ 20) (hsc.weaken (fun _ _ _ => trivial) le_rfl)
    (fun _ => PureE.noneE hNone) fun sc _ _ =>
      (PureE.iteNone (Bc := 250000) (B := 2 ^ 19)
        ((PureE.tinyOpT ctx .pkEq rfl _ _ (PureE.noGrowT hngPk)).leB (Nat.zero_add _).le)
        (hbody sc) hNone).leB (B' := 2 ^ 20) (by norm_num)

/-- Shared `letE` + `ite (epochCond d)` + `ghostStateSplit` + `caseOpt gpSenderChain` wrapper
unifying `candK2EntryE` (`d = 1`) and `candK4InnerE` (`d = 2`). -/
private theorem candEpochWrap_sessOK (ctx : CCtx) {Lck : ℕ} {Γ : List (Ty sSig)} {tRest : Ty sSig}
    {P : Env Γ → Prop} (d : ℕ) (hd : d ≤ 2)
    (inpE : Expr aOps Γ (.prod (snapT ℓ Pt) (.prod .bool (.prod .nat tRest))))
    (hng : noGrowE inpE = true := by rfl) (hSnap : ∀ ρ, P ρ → SnapEntryWF (inpE.eval ρ).1)
    {body : Expr aOps (drSenderChainT (ℓ := ℓ) (Pt := Pt) :: ghostPartsT (ℓ := ℓ) (Pt := Pt) ::
      .prod (snapT ℓ Pt) (.prod .bool (.prod .nat tRest)) :: Γ) (.opt (candT ℓ Pt))}
    {Bb : ℕ}
    (hbody : ctx.OK
      (fun ρ3 : Env (drSenderChainT (ℓ := ℓ) (Pt := Pt) :: ghostPartsT (ℓ := ℓ) (Pt := Pt) ::
          .prod (snapT ℓ Pt) (.prod .bool (.prod .nat tRest)) :: Γ) =>
        ((P (envTl (envTl (envTl ρ3))) ∧
        (SnapEntryWF (envHd (envTl (envTl ρ3))).1 ∧
          envHd (envTl (envTl ρ3)) = inpE.eval (envTl (envTl (envTl ρ3))))) ∧ True) ∧ True)
      (ctx.lE body) (fun _ y => ∀ k d, y = some (.inr (k, d)) → d ≤ Lck) Bb) :
    let tB := Ty.prod (snapT ℓ Pt) (.prod .bool (.prod .nat tRest))
    let condE : Expr aOps (tB :: Γ) .bool :=
      .and (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)))
        (.and (sendsInE (.fst (.snd .v0)) (.fst (.snd (.fst .v0))))
          (.eqN (.fst (.snd (.snd .v0))) (.add (.fst (.snd (.fst .v0))) (.nat d))))
    ctx.OK P (ctx.lE (.letE inpE (.ite condE
      (.letE (sOpPure .ghostStateSplit (.snd (.snd (.fst .v0))))
        (.caseOpt (gpSenderChain .v0) .none body)) .none)))
      (fun _ y => ∀ b, y = some b → ∀ k d, b = .inr (k, d) → d ≤ Lck) (2 ^ 33 + Bb) := by
  intro tB condE
  refine (liftSessReE_letE_sessOK
    (ctx.noGrow (Q := fun ρ (p : tB.denote) => SnapEntryWF p.1 ∧ p = inpE.eval ρ) inpE hng
      fun ρ hp _ => ⟨hSnap ρ hp, rfl⟩)
    (Qb := fun _ y => ∀ k d, y = some (.inr (k, d)) → d ≤ Lck) (Bb := 2 ^ 33 + Bb) ?_).conseq
    (fun _ h => h) (fun _ _ _ h b hb k d hbk => h k d (hbk ▸ hb)) (by omega)
  refine (liftSessReE_ite_sessOK (Bc := 0) (Bbody := 2 ^ 33 + Bb)
    (ctx.retQF (e := condE) rfl fun ρ1 hp1 _ => by
      rcases ρ1 with _ | ⟨⟨⟨qb0, (ep : ℕ), gs0⟩, rest0⟩, ρ0⟩
      have hep : ep ≤ 2 ^ 62 := hp1.2.1.1
      refine ⟨⟨exprFitsW_of_noGrowE w sEnc _ rfl _, ⟨⟨trivial, trivial⟩, trivial, ?_⟩,
        trivial, trivial, ctx.fits64 (by omega), ctx.fits64 (by
          dsimp only [Expr.v0, Expr.eval, Env.get_cons_zero]
          omega)⟩, trivial, Nat.le_of_eq (exprWork_of_exprNoOp ctx.WD.f condE rfl _)⟩
      split_ifs
      all_goals exact ⟨⟨ctx.fits64 (by norm_num), trivial⟩, ctx.fits64 (by norm_num)⟩)
    ?_ (ctx.noneOK' fun _ _ _ _ h => nomatch h)) <~ (by omega)
  exact (liftSessReE_letE_sessOK (Qe := fun _ (_ : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote) => True)
    (Qb := fun _ y => ∀ k d, y = some (.inr (k, d)) → d ≤ Lck) (Be := 2 ^ 33) (Bb := Bb)
    (ctx.retQF (e := sOpPure .ghostStateSplit (.snd (.snd (.fst .v0)))) rfl fun ρ1 hp1 _ =>
      PureE.ghostStateSplit0 ctx (.snd (.snd (.fst .v0))) rfl (by
        rcases ρ1 with _ | ⟨_, _⟩
        exact hp1.2.1.2))
    ((liftSessReE_caseOpt_sessOK (Qa := fun _ (_ : (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote) => True)
      (Be := 0) (Bbody := Bb) (ctx.noGrow (gpSenderChain .v0) rfl fun _ _ _ _ _ => trivial)
      (ctx.noneOK' fun _ _ _ _ h => nomatch h)
      (hbody.conseq (fun _ h => ⟨⟨h.1.1, trivial⟩, trivial⟩) (fun _ _ _ h => h) le_rfl)) <~
        (Nat.zero_add Bb).le)) <~ (by omega)

private theorem ckCandNat_zero_ret_sessOK (ctx : CCtx) {Lck : ℕ} {Γ : List (Ty sSig)}
    {P : Env (.prod BV256 BV256 :: Γ) → Prop} (nNatE lckNatE : Expr aOps (.prod BV256 BV256 :: Γ) .nat)
    (hngN : noGrowE nNatE = true := by rfl) (hngL : noGrowE lckNatE = true := by rfl)
    (hlck : ∀ ρ, P ρ → lckNatE.eval ρ ≤ Lck) :
    ctx.OK P (ctx.lE (ckCandNatE (.snd .v0) (.nat 0) nNatE lckNatE))
      (fun _ y => ∀ k d, y = some (.inr (k, d)) → d ≤ Lck) 0 :=
  ctx.retQF (by
      dsimp only [ckCandNatE, eLet, qFree]
      rw [qFree_of_exprNoOp _ nNatE (noOpE_of_noGrowE _ hngN),
        qFree_of_exprNoOp _ lckNatE (noOpE_of_noGrowE _ hngL)]
      rfl)
    fun ρ hp _ => PureE.ckCandNat ctx (.snd .v0) (.nat 0) nNatE lckNatE ρ
      PureE.noGrowT ⟨ctx.fits64 (by norm_num), trivial, le_rfl⟩
      (PureE.noGrowT hngN) (PureE.noGrow hngL (hlck ρ hp))

private theorem PureE.gpRecv {ctx : CCtx} {Γ : List (Ty sSig)}
    {e : Expr aOps Γ (ghostPartsT (ℓ := ℓ) (Pt := Pt))} {ρ : Env Γ} {B : ℕ}
    (he : ctx.PE e ρ (fun _ => True) B) : ctx.PE (gpRecvChains e) ρ (fun _ => True) B := by
  dsimp only [gpRecvChains]
  exact ⟨he.1, trivial, he.2.2⟩

private theorem PureE.gpSender {ctx : CCtx} {Γ : List (Ty sSig)}
    {e : Expr aOps Γ (ghostPartsT (ℓ := ℓ) (Pt := Pt))} {ρ : Env Γ} {B : ℕ}
    (he : ctx.PE e ρ (fun _ => True) B) : ctx.PE (gpSenderChain e) ρ (fun _ => True) B := by
  dsimp only [gpSenderChain]
  exact ⟨he.1, trivial, he.2.2⟩

private theorem PureE.ckCandNatU32 (ctx : CCtx) {Lck : ℕ} {Γ : List (Ty sSig)}
    (ckKeyE : Expr aOps Γ BV256) (ckIdxE : Expr aOps Γ U32) (nNatE lckNatE : Expr aOps Γ .nat)
    (ρ : Env Γ) (hlck : lckNatE.eval ρ ≤ Lck)
    (hngK : noGrowE ckKeyE = true := by rfl) (hngI : noGrowE ckIdxE = true := by rfl)
    (hngN : noGrowE nNatE = true := by rfl) (hngL : noGrowE lckNatE = true := by rfl) :
    ctx.PE (ckCandNatE ckKeyE (sOpPure .u32ToNat ckIdxE) nNatE lckNatE) ρ
      (fun v => ∀ k d, v = some (.inr (k, d)) → d ≤ Lck) (2 ^ 19) :=
  (PureE.ckCandNat ctx ckKeyE (sOpPure .u32ToNat ckIdxE) nNatE lckNatE ρ (PureE.noGrowT hngK)
    (PureE.tinyOpT ctx .u32ToNat rfl _ _ (PureE.noGrowT hngI))
    (PureE.noGrowT hngN) (PureE.noGrow hngL hlck)).leB (by norm_num)

private theorem PureE.candK1Entry (ctx : CCtx) {Lck : ℕ} {Γ : List (Ty sSig)}
    (evE : Expr aOps Γ (snapT ℓ Pt)) (qBE : Expr aOps Γ .bool) (pkE : Expr aOps Γ PK)
    (nU32E : Expr aOps Γ U32) (nNatE lckNatE : Expr aOps Γ .nat) (ρ : Env Γ)
    (hng : noGrowE (.pair evE (.pair qBE (.pair pkE (.pair nU32E (.pair nNatE lckNatE))))) = true)
    (hev : SnapEntryWF (evE.eval ρ)) (hlck : lckNatE.eval ρ ≤ Lck) :
    ctx.PE (candK1EntryE evE qBE pkE nU32E nNatE lckNatE) ρ
      (fun y => ∀ b, y = some b → ∀ k d, b = .inr (k, d) → d ≤ Lck) (2 ^ 34) := by
  dsimp only [candK1EntryE, eLet]
  exact PureE.candGuardWrap hng rfl
    (Qa := fun (p : (snapT ℓ Pt).denote × Bool × PublicKey × BitVec 32 × ℕ × ℕ) =>
      SnapEntryWF p.1 ∧ p.2.2.2.2.2 ≤ Lck) ⟨hev, hlck⟩ fun ⟨hev', hlck'⟩ =>
    (PureE.caseOpt (Qa := fun _ => True) (B := 2 ^ 30)
      ((PureE.findB (ctx.fits64 (by norm_num))
        (PureE.gpRecv (PureE.ghostStateSplit0 ctx (.snd (.snd (.fst .v0)))
          (ρ := .cons ((evE.pair (qBE.pair (pkE.pair (nU32E.pair (nNatE.pair lckNatE))))).eval ρ) ρ) rfl
          (by simpa only [Expr.eval, eval_v0, envHd] using hev'.2)))
        fun _ => (PureE.tinyOpT ctx .pkEq rfl _ _ PureE.noGrowT).leB (Nat.zero_add _).le).weaken
        (fun _ _ _ => trivial) le_rfl)
      (fun _ => PureE.noneE fun _ _ h => nomatch h) fun _ _ _ =>
        (PureE.caseOpt (Qa := fun _ => True) (B := 2 ^ 19)
          ((PureE.findB (ctx.fits64 (by norm_num)) PureE.noGrowT
            fun _ => (PureE.tinyOpT ctx .u32Eq rfl _ _ PureE.noGrowT).leB (Nat.zero_add _).le).weaken
            (fun _ _ _ => trivial) le_rfl)
          (fun _ => (PureE.caseOpt (Qa := fun _ => True) (B := 2 ^ 19)
            (PureE.noGrow rfl fun _ _ => trivial) (fun _ => PureE.noneE fun _ _ h => nomatch h)
            fun _ _ _ => PureE.ckCandNatU32 ctx (.fst .v0) (.snd .v0)
              (.fst (.snd (.snd (.snd (.snd .v2))))) (.snd (.snd (.snd (.snd (.snd .v2))))) _ hlck').leB
            (by omega))
          (fun _ _ _ => (PureE.noGrow rfl fun _ _ h => nomatch (Option.some.inj h)).leB (Nat.zero_le _))).leB
            (B' := 2 ^ 30) (by norm_num)).leB (B' := 2 ^ 34) (by norm_num)

private theorem snapCandFastE_sessOK (ctx : CCtx) {bW Ls Lck : ℕ} (hbW : Fits w (400 * bW + 2 ^ 31))
    (hLs : Ls + 1 < 2 ^ 64) (hLck : Lck < 2 ^ 64) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (snapsE : Expr aOps Γ (.list (snapT ℓ Pt))) (qBE : Expr aOps Γ .bool) (tE : Expr aOps Γ .nat)
    (wE : Expr aOps Γ (B 32)) {Bsn Bq Bt Bw : ℕ}
    (hsn : ctx.OK P (ctx.lE snapsE) (fun _ snaps => ∀ e ∈ snaps.take Ls, SnapEntryWF e) Bsn)
    (hq : ctx.OK P (ctx.lE qBE) (fun _ _ => True) Bq)
    (ht : ctx.OK P (ctx.lE tE) (fun _ _ => True) Bt)
    (hw : ctx.OK P (ctx.lE wE) (fun _ w0 => w0.length ≤ bW) Bw) :
    ctx.OK P (ctx.lE (snapCandFastE Ls Lck snapsE qBE tE wE))
      (fun _ y => ∀ k d, y = some (.inr (k, d)) → d ≤ Lck)
      (Bsn + Bq + Bt + Bw + 200 * bW + Ls * (3 * w + 2 ^ 37) + 2 ^ 27) := by
  have hLckFits := ctx.fits64 hLck
  dsimp only [snapCandFastE, eLet]
  refine (liftSessReE_letE_sessOK
    (liftSessReE_pair_sessOK hsn (liftSessReE_pair_sessOK hq (liftSessReE_pair_sessOK ht hw)))
    (Bb := 200 * bW + Ls * (3 * w + 2 ^ 37) + 2 ^ 27) ?_) <~ (by omega)
  refine (liftSessReE_caseOpt_sessOK (Qa := fun _ (_ : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote) => True)
    (Be := 200 * bW + 52000000)
    (ctx.retQF rfl fun ρ1 hp1 _ =>
      (PureE.signalMsgParse ctx hbW (.snd (.snd (.snd .v0))) ρ1
        (PureE.noGrow rfl (by ev_use hp1.2.2.2.2))).weaken (fun _ _ _ => trivial) (by omega))
    (Bbody := Ls * (3 * w + 2 ^ 37) + 2 ^ 20) (ctx.noneOK' fun _ _ _ _ h => nomatch h) ?_) <~ (by omega)
  let tCtx := Ty.prod (.list (snapT ℓ Pt)) (.prod .bool (.prod .bool (.prod .nat
    (.prod PK (.prod U32 (.prod .nat .nat))))))
  refine (liftSessReE_letE_sessOK
    (Qe := fun _ (c : tCtx.denote) => (∀ e ∈ c.1.take Ls, SnapEntryWF e) ∧ c.2.2.2.2.2.2.2 = Lck)
    (Be := 2 ^ 20) (ctx.retQF rfl fun ρ2 hp2 _ => by
      have hu := PureE.tinyOp ctx .u32ToNat rfl (.fst (.snd (.snd (.fst .v0)))) ρ2 PureE.noGrowT
      exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, hu.1, hLckFits⟩,
        ⟨by ev_use hp2.1.2.1, rfl⟩, by
          have := hu.2.2
          simp only [otherE, sOpPure, Expr.v0, Expr.v1, exprWork, Nat.zero_add, Nat.add_zero] at this ⊢
          omega⟩) (Bb := Ls * (3 * w + 2 ^ 37)) ?_) <~ (by omega)
  let Qcand : (candT ℓ Pt).denote → Prop := fun b => ∀ k d, b = .inr (k, d) → d ≤ Lck
  let Δctx : List (Ty sSig) := tCtx :: signalParsedT ::
    (.prod (.list (snapT ℓ Pt)) (.prod .bool (.prod .nat (B 32)))) :: Γ
  let Pctx : Env Δctx → Prop := fun ρ3 =>
    ((P (envTl (envTl (envTl ρ3))) ∧
        (∀ e ∈ (envHd (envTl (envTl ρ3))).1.take Ls, SnapEntryWF e) ∧
        True ∧ True ∧ (envHd (envTl (envTl ρ3))).2.2.2.length ≤ bW) ∧ True) ∧
      (∀ e ∈ (envHd ρ3).1.take Ls, SnapEntryWF e) ∧ (envHd ρ3).2.2.2.2.2.2.2 = Lck
  have hsn0 : ctx.OK Pctx (ctx.lE (.fst .v0 : Expr aOps Δctx (.list (snapT ℓ Pt))))
      (fun _ l => ∀ e ∈ l.take Ls, SnapEntryWF e) 0 :=
    ctx.noGrow (.fst .v0) rfl fun _ hp3 _ => by ev_use hp3.2.1
  let findCand {Bf : ℕ} {f : Expr aOps (snapT ℓ Pt :: (candT ℓ Pt).opt :: Δctx) (.opt (candT ℓ Pt))} :=
    liftSessReE_findSomeOptB_sessOK ctx (Qβ := fun _ => Qcand) (Bf := Bf) (f := f) Ls hLs hsn0
  refine (orElseOptE_sessOK ctx (orElseOptE_sessOK ctx (orElseOptE_sessOK ctx
    (findCand (ctx.retQF (B := 2 ^ 34) rfl fun ρ' hp' _ =>
      PureE.candK1Entry ctx _ _ _ _ _ _ ρ' rfl (eval_v0 ρ' ▸ hp'.2) (by ev_use hp'.1.2.2.le)))
    (findCand (ctx.retQF (B := 2 ^ 34) rfl fun ρ' hp' _ => by
      dsimp only [candK3EntryE, eLet]
      let pE : Expr aOps (snapT ℓ Pt :: (candT ℓ Pt).opt :: Δctx)
          (.prod (snapT ℓ Pt) (.prod .bool (.prod PK (.prod .nat .nat)))) :=
        .pair .v0 (.pair (.fst (.snd (.snd .v2))) (.pair (.fst (.snd (.snd (.snd (.snd .v2)))))
          (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
            (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))))))
      refine PureE.candGuardWrap (e := pE) rfl rfl
        (Qa := fun (p : (snapT ℓ Pt).denote × Bool × PublicKey × ℕ × ℕ) => SnapEntryWF p.1 ∧ p.2.2.2.2 ≤ Lck)
        ⟨by simpa only [pE, Expr.eval, eval_v0, envHd] using hp'.2,
          by simpa only [pE, Expr.eval, eval_v2, envHd, envTl] using hp'.1.2.2.le⟩
        fun ⟨hev', hlck'⟩ =>
          (PureE.candSenderCase ctx
            (PureE.gpSender (PureE.ghostStateSplit0 ctx (.snd (.snd (.fst .v0)))
              (ρ := .cons (pE.eval ρ') ρ') rfl (by simpa only [Expr.eval, eval_v0, envHd] using hev'.2)))
            rfl (fun _ _ h => nomatch h) fun _ =>
              PureE.ckCandNatU32 ctx (.fst (.snd .v0)) (.snd (.snd .v0))
                (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd .v1)))) _ hlck').leB
            (B' := 2 ^ 34) (by norm_num))))
    (findCand (Bf := w + 2 ^ 34) (by
      dsimp only [candK2EntryE, eLet]
      exact (candEpochWrap_sessOK ctx 1 (by decide) _ rfl (fun _ hp' => by ev_use hp'.2)
        (rootCreateChain_caseOpt_sessOK ctx _ rfl (fun _ _ _ _ h => nomatch h)
          (ckCandNat_zero_ret_sessOK ctx _ _ rfl rfl fun _ hp4 => by
            have hEq := hp4.1.1.1.2.2
            simp only [Expr.eval, eval_v0, eval_v2, eval_v3] at hEq ⊢
            rw [hEq]
            exact hp4.1.1.1.1.1.2.2.le))) <~ (by omega))))
    (liftSessReE_caseOpt_sessOK
      (liftSessReE_findSomeOptB_sessOK ctx (Qβ := fun _ _ => True) Ls hLs hsn0
        (ctx.retQF (B := 2 ^ 34) rfl fun _ hp' _ => by
          dsimp only [candK4CurE, eLet, getLastOptB]
          refine (PureE.letE (Bb := 2 ^ 34) (Qb := fun _ => True)
            (PureE.noGrow (Q := fun (p : (snapT ℓ Pt).denote × Bool × ℕ × PublicKey) => SnapEntryWF p.1)
              rfl (by ev_use hp'.2)) fun hev =>
            (PureE.iteNone (B := 2 ^ 34) PureE.noGrowT
              ((PureE.letE (Qa := fun _ => True) (Ba := 2 ^ 33) (Bb := 2 ^ 20) (Qb := fun _ => True)
                (PureE.ghostStateSplit0 ctx (.snd (.snd (.fst .v0))) rfl
                  (by simpa only [Expr.eval, eval_v0, envHd] using hev.2)) fun _ =>
                (PureE.candSenderCase ctx (Bsc := 0) PureE.noGrowT rfl trivial fun _ =>
                  (PureE.caseOpt (Qa := fun _ => True) (Qb := fun _ => True) (Be := 0) (B := 0)
                    ((PureE.foldrB (X := fun _ => True) (Inv := fun _ => True) (ctx.fits64 (by norm_num))
                      (PureE.noGrow rfl fun _ _ => trivial) PureE.noGrowT
                      fun _ _ _ _ => PureE.noGrowT).weaken (fun _ _ _ => trivial) (by omega))
                    (fun _ => PureE.noGrowT) (fun _ _ _ => PureE.noGrowT)).leB (by norm_num)).leB
                  (by omega)).leB (by norm_num)) trivial).leB (by omega)).weaken (fun _ _ _ => trivial)
            (by omega)))
      ctx.noneOK
      (liftSessReE_findSomeOptB_sessOK ctx (XElem := fun _ e => SnapEntryWF e)
        (Qβ := fun _ => Qcand) Ls hLs
        (ctx.noGrow (.fst .v1) rfl fun _ hp4 _ => by ev_use hp4.1.2.1)
        (Bf := 2 * w + 2 ^ 34) (by
          dsimp only [candK4InnerE, eLet]
          exact (candEpochWrap_sessOK ctx 2 le_rfl _ rfl (fun _ hp' => by ev_use hp'.2)
            (rootCreateChain_caseOpt_sessOK ctx (Bb := w + 2 ^ 20) _ rfl (fun _ _ _ _ h => nomatch h)
              ((rootCreateChain_caseOpt_sessOK ctx (Bb := 0) _ rfl (fun _ _ _ _ h => nomatch h)
                (ckCandNat_zero_ret_sessOK ctx _ _ rfl rfl fun _ hp5 => by
                  have hEq := hp5.1.1.1.1.2.2
                  simp only [Expr.eval, eval_v0, eval_v2, eval_v3, eval_v4] at hEq ⊢
                  rw [hEq]
                  exact hp5.1.1.1.1.1.1.1.2.2.le)) <~ (by omega)))) <~ (by omega))))).conseq
    (fun _ hp => hp) (fun _ _ _ h k d hy => h (.inr (k, d)) hy k d rfl) (by
      simp only [Nat.zero_add]
      calc Ls * 2 ^ 34 + Ls * 2 ^ 34 + Ls * (w + 2 ^ 34) + (Ls * 2 ^ 34 + Ls * (2 * w + 2 ^ 34))
          = Ls * (2 ^ 34 + 2 ^ 34 + (w + 2 ^ 34) + (2 ^ 34 + (2 * w + 2 ^ 34))) := by ring
        _ ≤ Ls * (3 * w + 2 ^ 37) := Nat.mul_le_mul_left Ls (by omega))

private theorem hmacOneE_sessOK (ctx : CCtx) (b : BitVec 8) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (kE : Expr aOps Γ BV256) (hng : noGrowE kE = true := by rfl) :
    ctx.OK P (ctx.lE (hmacOneE b kE)) (fun _ _ => True) (w + 2 ^ 20) :=
  ctx.symOp1024 (.hmacSha256Op 1) ((1, 256), (1, 10)) rfl (Ba := 250000)
    (ctx.retQF (e := .pair kE (sOpPure (.bytesLit 1 [b]) .unit))
      (by
        dsimp only [sOpPure, sessPureOp, qFree]
        rw [qFree_of_exprNoOp _ kE (noOpE_of_noGrowE _ hng)]
        rfl)
      fun ρ _ _ =>
        (PureE.pair (PureE.noGrow hng (sat_bv256 _))
          ((PureE.bytesLit ctx 1 [b] (by norm_num) (by norm_num) ρ).weaken (fun heq => heq.symm ▸ ⟨by
            show ([b].length + 1 - 1) / 1 ≤ 1
            norm_num, by
            change (sEnc (.bytes 1) [b]).length ≤ 10
            rw [aEnc_bytes_length]
            norm_num⟩) le_rfl)).leB (by omega))
    (by
      have hb1 : bits 1 = 1 := by decide
      change 250000 + 97 * (24 + 2 * bits 1 + (256 + 10)) + w + 680798 ≤ w + 2 ^ 20
      rw [hb1]
      omega)

private theorem candFinishIterC_sessOK (ctx : CCtx) {Kc : ℕ} (hKc : Kc < 2 ^ 64)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} (candOptE : Expr aOps Γ (.opt (candT ℓ Pt)))
    {Qc : Env Γ → (candT ℓ Pt).denote → Prop} {Bcand : ℕ}
    (hcand : ctx.OK P (ctx.lE candOptE) (fun ρ y => ∀ c, y = some c → Qc ρ c) Bcand) :
    ctx.OK P (ctx.lC (candFinishIterC (withAtomicSmp I) Kc candOptE))
      (fun _ y => ∀ sd, y = some sd → sd.length = 32)
      (Bcand + (Kc + 1) * (w + 2 ^ 20) + 500000) := by
  have htoBytes : ∀ {Δ} {PΔ : Env (BV256 :: Δ) → Prop},
      ctx.OK PΔ (ctx.lC (.ret (Γ := BV256 :: Δ) (.some (sOpPure .bv256ToBytes32 .v0))))
        (fun _ y => ∀ sd, y = some sd → sd.length = 32) 250000 := fun {Δ PΔ} =>
    ctx.retQF rfl fun ρ' _ _ => by
      rcases ρ' with _ | ⟨kv, ρ0⟩
      have hlen32 : (AtomicPureOp.eval ℓ Pt .bv256ToBytes32 kv).length = 32 := by
        dsimp only [AtomicPureOp.eval]
        simp [CryptoGames.HMAC.keyToBytes32]
      have h := PureE.smallOp ctx .bv256ToBytes32 .v0 (.cons kv ρ0) PureE.noGrowT
        (valFitsW_bytes_of_le ctx 32 _ (hlen32.le.trans (by norm_num)))
        (by
          change 1 + (((AtomicPureOp.eval ℓ Pt .bv256ToBytes32 kv).length + 31) / 32 + 1) ≤ 50
          rw [hlen32]
          norm_num) (Q := fun bs => bs.length = 32) hlen32
      exact ⟨h.1, fun _ hsd => Option.some.inj hsd ▸ hlen32, h.2.2⟩
  dsimp only [candFinishIterC]
  refine (liftSessReC_caseOpt_sessOK hcand (Bbody := (Kc + 1) * (w + 2 ^ 20) + 500000) ctx.noneOK
    ((liftSessReC_caseSum_qFree_sessOK (Qa := fun _ (_ : BitVec 256) => True)
      (Qb := fun _ (_ : BitVec 256 × ℕ) => True) (Be := 0) (Bbody := (Kc + 1) * (w + 2 ^ 20) + 500000)
      rfl (ctx.noGrow .v0 rfl fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩) (htoBytes <~ (by omega))
      (ctx.bindC (R := fun _ (_ : BitVec 256) => True) (B₁ := (Kc + 1) * (w + 2 ^ 20)) (B₂ := 250000)
        (ctx.bindC (R := fun _ (_ : BitVec 256 × ℕ) => True) (B₁ := Kc * (w + 2 ^ 20)) (B₂ := w + 2 ^ 20) ?_
          (hmacOneE_sessOK ctx messageKeySeed (.fst .v0) rfl) (by
            ring_nf
            exact le_rfl)) htoBytes (by omega))) <~ (by omega))) <~ (by omega)
  dsimp only [CryptoSOKCtx.lC]
  rw [liftSessReC_iter_qFree C K_ml Dh encPt encT decT lam I ctx.hw0 Kc .v0 (.ret chainCountStepE) rfl]
  refine (SessOK.iter (enc := sEnc) (W := ctx.WD) (t := .prod BV256 .nat) (Be := 0) (Bb := w + 2 ^ 20)
    Kc .v0 _ (fun _ _ _ => True) (ctx.fits64 hKc) (fun _ _ _ => ⟨trivial, le_rfl, trivial⟩) fun _ _ => by
      let Δstep : List (Ty sSig) := .prod BV256 .nat :: .prod BV256 .nat :: candT ℓ Pt :: Γ
      change ctx.OK _ (ctx.lE (chainCountStepE : Expr _ Δstep _)) _ (w + 2 ^ 20)
      exact (liftSessReE_ite_sessOK (Bc := 0) (Bbody := w + 2 ^ 20)
        (ctx.retQF (e := (.eqN (.snd .v0) (.nat 0) : Expr _ Δstep _)) rfl
          fun _ _ _ => ⟨⟨trivial, ctx.fits64 (by norm_num)⟩, trivial, le_rfl⟩)
        ((ctx.noGrow (.v0 : Expr _ Δstep _) rfl fun _ _ _ => trivial) <~ Nat.zero_le _)
        ((liftSessReE_pair_sessOK (Ba := w + 2 ^ 20)
          (hmacOneE_sessOK ctx chainKeySeed (.fst .v0 : Expr _ Δstep _) rfl)
          (Qb := fun _ (_ : ℕ) => True) (Bb := 0)
          (ctx.retQF (e := (.sub (.snd .v0) (.nat 1) : Expr _ Δstep _)) rfl
            fun _ _ _ => ⟨⟨trivial, ctx.fits64 (by norm_num)⟩, trivial, le_rfl⟩)) <~T (by omega)))
        <~T (by omega)) <~ (by omega)

private theorem PureE.idKeyAtomLit (ctx : CCtx) {Γ : List (Ty sSig)} (ik : IdentityKey) (ρ : Env Γ) :
    ctx.PE (idKeyAtomLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) ik) ρ (fun _ => True) (2 ^ 20) := by
  let bs := toU8 ik.publicKey.bytes.toList
  have hbsLen : bs.length = 32 := by
    rcases ik with ⟨⟨v⟩⟩
    simp [bs, toU8]
  exact (PureE.smallOp ctx .idKeyOfPbytes (sOpPure (.pbytesLit 32 bs) .unit) ρ
    (PureE.smallOp ctx (.pbytesLit 32 bs) .unit ρ PureE.noGrowT
      (by
        show (sEnc (.pbytes 32) bs).length < 2 ^ w
        rw [aEnc_pbytes_length, hbsLen]
        exact ctx.fits64 (by norm_num))
      (by
        change 1 + ((bs.length + 31) / 32 + 1) ≤ 50
        omega) (Q := fun _ => True) trivial (by
          change 32 + bs.length ≤ 100
          omega))
    (valFitsW_fixed ctx IdKey rfl _) (by
      change ((bs.length + 31) / 32 + 1) + 2 ≤ 50
      omega) (Q := fun _ => True) trivial).leB (by norm_num)

private theorem PureE.lPubOpt (ctx : CCtx) {bC : ℕ} (hbC : Fits w (400 * (bC + 8) + 2 ^ 31))
    {Γ : List (Ty sSig)} (cVE : Expr aOps Γ (wireSaltCtT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ)
    (hcV : ctx.PE cVE ρ (fun cv => cv.1.1.length ≤ bC) 0) :
    ctx.PE (.letE cVE (liftFig8Expr (lPubOfExpr ℓ Pt C Dh encPt encT lam .v0))) ρ
      (fun v => ∀ lp, v = some lp → lp.2.1.length ≤ bC + 8 ∧
        (∀ ad, lp.2.2.2 = some ad → ad.length ≤ bC + 8)) (300 * bC + 60000000) := by
  have hbC0 : Fits w (400 * bC + 2 ^ 31) := lt_of_le_of_lt (by omega) hbC
  let z8 := List.replicate 8 (0#8)
  have heDef : Expr.letE cVE (liftFig8Expr (lPubOfExpr ℓ Pt C Dh encPt encT lam .v0)) =
      .letE cVE (.letE .v0 (.caseOpt
        (sessPureOp .signalMsgParse
          (sessPureOp .bytesAppend8 (.pair (.fst (.fst .v0)) (sessPureOp (.bytesLit 8 z8) .unit))))
        .none (.some (.pair (.snd (.snd (.snd (.fst .v0)))) (.pair (.fst (.snd (.snd .v0)))
          (.pair (.snd .v1) (.snd (.snd (.snd .v0))))))))) := rfl
  rw [heDef]
  refine (PureE.letE (Bb := 300 * bC + 60000000) hcV fun hserLen =>
    (PureE.letE (Bb := 300 * bC + 60000000)
      (PureE.noGrow (e := .v0) (ρ := .cons (cVE.eval ρ) ρ)
        (Q := fun (cv : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) => cv.1.1.length ≤ bC)
        rfl (by simpa only [eval_v0, envHd] using hserLen)) fun _ => by
      have happLen : ((cVE.eval ρ).1.1 ++ z8.take 8).length ≤ bC + 8 :=
        List.length_append ▸ Nat.add_le_add hserLen (List.length_take_le 8 z8)
      have happ := PureE.pureOp_fits ctx .bytesAppend8
        (.pair (.fst (.fst .v0)) (sessPureOp (.bytesLit 8 z8) .unit))
        (.cons (cVE.eval ρ) (.cons (cVE.eval ρ) ρ)) (Bio := 2 * (bC / 32) + 15)
        (bio_fits_of_fits400 hbC0 (by omega))
        (PureE.pair PureE.noGrowT (PureE.bytesLit ctx 8 z8 (by norm_num) (by decide) _))
        (valFitsW_bytes_of_fits hbC0 32 _ happLen)
        (by
          have hz8 : z8.length = 8 := List.length_replicate
          change 1 + (((cVE.eval ρ).1.1.length + 31) / 32 + 1) + ((z8.length + 31) / 32 + 1) +
            ((((cVE.eval ρ).1.1 ++ z8.take 8).length + 31) / 32 + 1) ≤ _
          omega)
        (Q := fun bs => bs.length ≤ bC + 8) happLen (B := 100 * bC + 600000) (by
          change 0 + 250000 + 1600 * (2 + (2 * (bC / 32) + 15)) ≤ _
          omega)
      exact (PureE.caseOpt (PureE.signalMsgParse ctx (bW := bC + 8) hbC _ _ happ)
        (fun _ => PureE.noGrow rfl fun _ h => nomatch h)
        fun _ _ hsp => PureE.noGrow rfl fun _ hlp => Option.some.inj hlp ▸ ⟨hsp.2.1, hsp.2.2⟩).leB
        (by omega)).leB (Nat.zero_add _).le).leB (Nat.zero_add _).le

private theorem kDecryptAtomicE_sessOK (ctx : CCtx) {bW bC B_cap : ℕ}
    (hbW : Fits w (400 * bW + 2 ^ 31)) (hbC : Fits w (400 * (bC + 8) + 2 ^ 31))
    (hBcap : B_cap < 2 ^ 64) (idA idB : IdentityKey) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (qBE : Expr aOps Γ .bool) (wE : Expr aOps Γ (B 32))
    (c'E : Expr aOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (sdE : Expr aOps Γ (B 32))
    (hng : noGrowE (.pair qBE (.pair wE (.pair c'E sdE))) = true := by rfl)
    (hinp : ∀ ρ, P ρ → (wE.eval ρ).length ≤ bW ∧ (c'E.eval ρ).2.2.1.1.length ≤ bC ∧
      (sdE.eval ρ).length ≤ 64) :
    ctx.OK P (ctx.lE (kDecryptAtomicE idA idB B_cap qBE wE c'E sdE))
      (fun _ y => ∀ out, y = some out → out.1 ≤ B_cap ∧ out.2.1 ≤ B_cap ∧
        out.2.2.1.2.1.length ≤ bC + 8 ∧ (∀ ad, out.2.2.1.2.2.2 = some ad → ad.length ≤ bC + 8))
      (2000 * bW + 300 * bC + 3 * w + 2 ^ 35) := by
  dsimp only [kDecryptAtomicE, kDecryptAtomicPE, eLet]
  refine (liftSessReE_letE_sessOK
    (ctx.noGrow (Q := fun _ (p : (Ty.prod .bool (.prod (B 32)
        (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (B 32)))).denote) =>
      p.2.1.length ≤ bW ∧ p.2.2.1.2.2.1.1.length ≤ bC ∧ p.2.2.2.length ≤ 64)
      (.pair qBE (.pair wE (.pair c'E sdE))) hng fun ρ hp _ => hinp ρ hp)
    (Bb := 2000 * bW + 300 * bC + 3 * w + 2 ^ 35) ?_) <~ (by omega)
  refine (liftSessReE_letE_sessOK (liftSessReE_pair_sessOK
    (Qa := fun _ (y : Option (lpubT (ℓ := ℓ) (Pt := Pt)).denote) =>
      ∀ lp, y = some lp → lp.2.1.length ≤ bC + 8 ∧ (∀ ad, lp.2.2.2 = some ad → ad.length ≤ bC + 8))
    (Qb := fun _ (_ : Option (Plain ℓ)) => True)
    (Ba := 300 * bC + 60000000) (Bb := 2000 * bW + 3 * w + 2 ^ 34 + 2 ^ 27)
    (ctx.retQF rfl fun ρ1 hp1 _ => PureE.lPubOpt ctx hbC (.snd (.snd (.fst (.snd (.snd .v0))))) ρ1
      (PureE.noGrow rfl (by ev_use hp1.2.2.1))) ?_) (Bb := 0) ?_) <~ (by omega)
  · refine (liftSessReE_caseOpt_sessOK (Q := fun _ (_ : Option (Plain ℓ)) => True)
      (Qa := fun _ (sp : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote) => sp.2.1.length ≤ bW)
      (Be := 200 * bW + 52000000)
      (ctx.retQF rfl fun ρ1 hp1 _ =>
        (PureE.signalMsgParse ctx hbW (.fst (.snd .v0)) ρ1
          (PureE.noGrow rfl (by ev_use hp1.2.1))).weaken (fun h sp hsp => (h sp hsp).1) (by omega))
      (Bbody := 1800 * bW + 3 * w + 2 ^ 34 + 20000000) (ctx.noneOK' fun _ _ => trivial) ?_) <~T (by omega)
    dsimp only [eLet, sOpSym]
    refine (liftSessReE_letE_sessOK (Qe := fun _ _ => True) (Qb := fun _ _ => True) (Be := w + 2 ^ 21)
      (ctx.symOp1024 .deriveMsgKeys ((1, 256), ((1, 32), (1, 256))) rfl (Ba := 2 ^ 20)
        (ctx.retQF rfl fun ρ2 hp2 _ =>
          (PureE.pair (PureE.smallOp ctx .bytesToBv256 (.snd (.snd (.snd .v1))) ρ2 PureE.noGrowT
              (valFitsW_fixed ctx BV256 rfl _) (by
                change ((_ + 31) / 32 + 1) + 1 ≤ 50
                ev_simp
                have := hp2.1.2.2.2
                omega) (Q := fun _ => True) trivial)
            (PureE.pair (PureE.tinyOpT ctx (.u32Lit 0#32) rfl .unit ρ2 PureE.noGrowT)
              PureE.noGrowT)).weaken (fun _ => ⟨sat_bv256 _, sat_u32 _, sat_bv256 _⟩) (by norm_num))
        (by
          change 2 ^ 20 + 97 * (24 + 0 + (256 + (32 + (1 + 256)))) + w + 680798 ≤ w + 2 ^ 21
          omega))
      (Bb := 1800 * bW + 2 * w + 2 ^ 34 + 17000000) ?_) <~T (by omega)
    refine (liftSessReE_ite_sessOK (Bc := 900 * bW + w + 5500000) (Bbody := 900 * bW + w + 2 ^ 34 + 11500000)
      (liftSessReE_not_sessOK (ctx.symOp1024 .signalMsgVerifyMac
        ((bW / 32 + 1, 9 * bW + 1), ((4, 9 * 128 + 1), ((2, 256), ((2, 256), (1, 256))))) rfl (Ba := 2 ^ 22)
        (ctx.retQF (by
            cases (paramsV1 C K_ml idA idB).addrAB
            all_goals cases (paramsV1 C K_ml idA idB).addrBA
            all_goals rfl)
          fun ρ3 hp3 _ =>
            let hidA := (PureE.idKeyAtomLit ctx idA ρ3).weaken (fun _ => sat_idKey _) le_rfl
            let hidB := (PureE.idKeyAtomLit ctx idB ρ3).weaken (fun _ => sat_idKey _) le_rfl
            (PureE.pair (PureE.noGrow rfl (by ev_use sat_bytes32_of_len_le_mono hp3.1.1.2.1 (by omega)))
              (PureE.pair (PureE.iteChoice PureE.noGrowT
                (optBytesLitE_ok ctx.hw64 ctx.hw192 ctx.hPt ctx.qc (paramsV1 C K_ml idA idB).addrAB
                  (fun _ h => (serializedPartyAddresses_len_le_36 .A .B _ h).trans (by decide)) ρ3)
                (optBytesLitE_ok ctx.hw64 ctx.hw192 ctx.hPt ctx.qc (paramsV1 C K_ml idA idB).addrBA
                  (fun _ h => (serializedPartyAddresses_len_le_36 .B .A _ h).trans (by decide)) ρ3))
              (PureE.pair (PureE.iteChoice PureE.noGrowT hidA hidB)
              (PureE.pair (PureE.iteChoice PureE.noGrowT hidB hidA)
                (PureE.noGrow rfl (sat_bv256 _)))))).leB (by norm_num))
        (by
          change 2 ^ 22 + 97 * (24 + 0 + ((9 * bW + 1) + ((9 * 128 + 2) + (256 + (256 + 256))))) +
            w + 680798 ≤ _
          omega)))
      (ctx.noneOK' fun _ _ => trivial)
      (ctx.symOpTrue .aes256CbcDec ((1, 256), ((1, 128), (bW / 32 + 1, 9 * bW + 1))) (Ba := 0)
        (ctx.noGrow _ rfl fun _ hp3 _ => ⟨sat_bv256 _, ⟨le_rfl, (encode_bv_length _).le⟩,
          by ev_use sat_bytes32_of_len_le_mono hp3.1.2 (by omega)⟩)
        (by
          have := ctx.hℓ
          change 0 + (97 * (24 + 0 + (256 + (128 + (9 * bW + 1)))) +
            632 * (18 * ℓ + 2 ^ 14) + w + 33630) ≤ _
          omega))) <~T (by omega)
  · exact ctx.retQF rfl fun ρ2 hp2 _ =>
      ⟨⟨trivial, by
          cases ((.fst .v0 : Expr aOps _ (.opt lpubT)).eval ρ2) with
          | none => exact trivial
          | some lp =>
              refine ⟨trivial, ?_⟩
              cases ((.snd .v1 : Expr aOps _ (.opt PlainT)).eval (.cons lp ρ2)) with
              | none => exact trivial
              | some _ =>
                  exact ⟨⟨⟨trivial, ctx.fits64 hBcap⟩, exprFitsW_of_noGrowE w sEnc _ rfl _⟩,
                    ⟨⟨trivial, ctx.fits64 hBcap⟩, exprFitsW_of_noGrowE w sEnc _ rfl _⟩, trivial, trivial⟩⟩,
       fun out hout => by
         rcases ρ2 with _ | ⟨⟨_ | lp, _ | pt⟩, _ | ⟨_, _⟩⟩
         · cases hout
         · cases hout
         · cases hout
         · have hlpOk := hp2.2.1 lp rfl
           simp only [Expr.v0, Expr.v1, Expr.v3, Expr.eval, Env.get, minN_eval] at hout
           exact Option.some.inj hout ▸ ⟨Nat.min_le_right _ _, Nat.min_le_right _ _, hlpOk.1, hlpOk.2⟩,
       Nat.le_of_eq (exprWork_of_exprNoOp ctx.WD.f _ rfl ρ2)⟩

end CryptoSOKImpl

/-! ## §4. Public Exported `SessOK` Wrappers & Frame-Derived Discharges -/

/-- `SimFig8WireSnap.mkPubAtomicC` is definitionally identical (`rfl`) to `mkPubRawAtomicC`. -/
theorem wireSnapMkPubAtomicC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (inpE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ
      (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32))))))
    {Be : ℕ} (he : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) inpE)
      (fun _ p => p.1.length ≤ 3600000 ∧ ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64) Be) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReC C K_ml Dh encPt encT decT lam I (by omega)
        (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.mkPubAtomicC
          (withAtomicSmp I) inpE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
        out.2.2.1.length ≤ 96 ∧ (∀ addr, out.2.2.2.2 = some addr → addr.length ≤ 64) ∧
        Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      (Be + 4 * w + 2 ^ 39 + 2 ^ 20) :=
  mkPubRawAtomicC_sessOK ⟨hw64, hw192, hPt, hℓ, A, qc, hCrypto⟩ inpE he

/-- Polymorphic `SessOK` for `mkPubAtomicC (withAtomicSmp I) idA idB sBaseE qBE rqE pnE`. -/
theorem mkPubAtomicC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (sBaseE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ (simBaseT ℓ Pt))
    (qBE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ .bool)
    (rqE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ BV512)
    (pnE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ U32) {Bs Bq Br Bp : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) sBaseE)
      (fun _ sb => sb.2.1.1.length ≤ 3600000 ∧ sb.2.1.2.length ≤ 3600000) Bs)
    (hq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) qBE) (fun _ _ => True) Bq)
    (hr : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) rqE) (fun _ _ => True) Br)
    (hp : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) pnE) (fun _ _ => True) Bp) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReC C K_ml Dh encPt encT decT lam I (by omega)
        (mkPubAtomicC (withAtomicSmp I) idA idB sBaseE qBE rqE pnE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
        out.2.2.1.length ≤ 96 ∧ (∀ addr, out.2.2.2.2 = some addr → addr.length ≤ 64) ∧
        Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      (Bs + Bq + Br + Bp + 4 * w + 2 ^ 39 + 2 ^ 21) := by
  let ctx : CryptoSOKCtx ℓ w Pt C K_ml Dh encPt encT decT lam W I :=
    ⟨hw64, hw192, hPt, hℓ, A, qc, hCrypto⟩
  dsimp only [mkPubAtomicC]
  exact (mkPubRawAtomicC_sessOK ctx _ (liftSessReE_letE_sessOK
    ((liftSessReE_pair_sessOK hs (liftSessReE_pair_sessOK hq (liftSessReE_pair_sessOK hr hp))).conseq
      (fun _ h => h) (fun _ _ _ h => h.1) le_rfl)
    (ctx.retQF (B := 2 ^ 19) (by
      dsimp only [pGet, ssPq, ssUnackA, optBytesLitE, sOpPure]
      cases (paramsV1 C K_ml idA idB).addrAB
      all_goals rfl) fun ρ1 hp1 _ =>
      (PureE.pair (PureE.noGrow (Q := fun pq : Bytes => pq.length ≤ 3600000) rfl (by
          rcases ρ1 with _ | ⟨⟨_, _ | _, _, _⟩, _⟩
          · exact hp1.2.1
          · exact hp1.2.2))
        (PureE.pair PureE.noGrowT (PureE.pair PureE.noGrowT
          ((PureE.iteNone (Q := fun (v : Option Bytes) => ∀ addr, v = some addr → addr.length ≤ 64)
            PureE.noGrowT ((PureE.optBytesLit36 ctx (paramsV1 C K_ml idA idB).addrAB
              (serializedPartyAddresses_len_le_36 .A .B) ρ1).weaken
              (fun h addr ha => (h addr ha).trans (by decide)) le_rfl)
            (fun _ h => nomatch h)).leB (Nat.zero_add _).le)))).weaken
        (fun h => ⟨h.1, h.2.2.2⟩) (by omega)))) <~ (by omega)

/-- Environment-parametric `SessOK` for `parseRecvAtomicC (withAtomicSmp I) idA idB Bc qBE pqE wE`
tracking `Pw ρ w0`. -/
theorem parseRecvAtomicC_pw_sessOK {ℓ w bW : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hbW : Fits w (400 * bW + 2 ^ 31)) {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    (idA idB : IdentityKey) (Bc : ℕ) (hBc : Bc < 2 ^ 64) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} {Pw : Env Γ → Bytes → Prop}
    (qBE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ .bool)
    (pqE wE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ (B 32))
    {Bq Bpq Bw : ℕ}
    (hq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) qBE) (fun _ _ => True) Bq)
    (hpq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) pqE)
      (fun _ pq => pq.length ≤ 3600000) Bpq)
    (hw : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) wE)
      (fun ρ w0 => w0.length ≤ bW ∧ Pw ρ w0) Bw) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReC C K_ml Dh encPt encT decT lam I (by omega)
        (parseRecvAtomicC (withAtomicSmp I) idA idB Bc qBE pqE wE))
      (fun ρ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧ out.2.1 ≤ Bc ∧
        Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) out.2.2.2.1 ∧ out.2.2.2.2.1 ≤ 2 ^ 32 ∧
        (∃ w0, Pw ρ w0 ∧ out.2.2.2.2.2.1.1.length + 8 ≤ w0.length ∧ w0.length ≤ bW))
      (Bq + Bpq + Bw + 1650 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27) :=
  (parseRecvRawAtomicC_pw_impl ⟨hw64, hw192, hPt, hℓ, A, qc, hCrypto⟩ hbW idA idB Bc hBc
    (.pair qBE (.pair pqE wE))
    ((liftSessReE_pair_sessOK hq (liftSessReE_pair_sessOK hpq hw)).conseq
      (fun _ hp => hp) (fun _ _ _ h => ⟨h.2.1, h.2.2.1, h.2.2.2⟩) le_rfl)) <~ (by omega)

/-- Polymorphic `SessOK` for
`knownSeedDecryptAtomicFastC idA idB Ls Kc B_cap (withAtomicSmp I) snapsE qBE tE wE c'E`. -/
theorem knownSeedDecryptAtomicFastC_sessOK {ℓ w bW bC Ls Kc B_cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hbW : Fits w (400 * bW + 2 ^ 31)) (hbC : Fits w (400 * (bC + 8) + 2 ^ 31))
    (hLs : Ls + 1 < 2 ^ 64) (hKc : Kc < 2 ^ 64) (hBcap : B_cap < 2 ^ 64)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (snapsE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ (.list (snapT ℓ Pt)))
    (qBE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ .bool)
    (tE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ .nat)
    (wE : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ (B 32))
    (c'E : Expr (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    {Bsn Bq Bt Bw Bc' : ℕ}
    (hsn : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) snapsE)
      (fun _ snaps => ∀ e ∈ snaps.take Ls, SnapEntryWF e) Bsn)
    (hq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) qBE) (fun _ _ => True) Bq)
    (ht : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) tE) (fun _ _ => True) Bt)
    (hw : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) wE)
      (fun _ w0 => w0.length ≤ bW) Bw)
    (hc' : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K_ml Dh encPt encT decT lam I (by omega) c'E)
      (fun _ c' => c'.2.2.1.1.length ≤ bC) Bc') :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReC C K_ml Dh encPt encT decT lam I (by omega)
        (knownSeedDecryptAtomicFastC idA idB Ls Kc B_cap (withAtomicSmp I) snapsE qBE tE wE c'E))
      (fun _ y => ∀ decOpt out, y = some decOpt → decOpt = some out →
        out.1 ≤ B_cap ∧ out.2.1 ≤ B_cap ∧ out.2.2.1.2.1.length ≤ bC + 8 ∧
          (∀ ad, out.2.2.1.2.2.2 = some ad → ad.length ≤ bC + 8))
      (Bsn + Bq + Bt + Bw + Bc' + 2200 * bW + 300 * bC +
        Ls * (3 * w + 2 ^ 37) + (Kc + 1) * (w + 2 ^ 20) + 3 * w + 2 ^ 37) := by
  let ctx : CryptoSOKCtx ℓ w Pt C K_ml Dh encPt encT decT lam W I :=
    ⟨hw64, hw192, hPt, hℓ, A, qc, hCrypto⟩
  dsimp only [knownSeedDecryptAtomicFastC, knownSeedBAtomicFastC]
  refine ctx.bindC (liftSessReE_pair_sessOK hsn (liftSessReE_pair_sessOK hq
      (liftSessReE_pair_sessOK ht (liftSessReE_pair_sessOK hw hc')))) ?_
    (B₂ := 2200 * bW + 300 * bC + Ls * (3 * w + 2 ^ 37) + (Kc + 1) * (w + 2 ^ 20) + 3 * w + 2 ^ 37)
    (by omega)
  refine ctx.bindC
    ((candFinishIterC_sessOK ctx hKc _ (Qc := fun _ _ => True)
      ((snapCandFastE_sessOK ctx hbW hLs hKc
        (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0))))
        (Bsn := 0) (Bq := 0) (Bt := 0) (Bw := 0)
        (ctx.noGrow (.fst .v0) rfl fun ρ1 hp1 _ => by ev_use hp1.2.1)
        (ctx.noGrowT _) (ctx.noGrowT _)
        (ctx.noGrow _ rfl fun ρ1 hp1 _ => by ev_use hp1.2.2.2.2.1)).conseq
        (fun _ hp => hp) (fun _ _ _ _ _ _ => trivial) le_rfl)) <~
      (by omega : _ ≤ 200 * bW + Ls * (3 * w + 2 ^ 37) + (Kc + 1) * (w + 2 ^ 20) + 2 ^ 28))
    (B₂ := 2000 * bW + 300 * bC + 3 * w + 2 ^ 35) ?_ (by omega)
  refine (liftSessReE_caseOpt_sessOK (Qa := fun _ (sd : Bytes) => sd.length ≤ 64) (Be := 0)
    (ctx.noGrow .v0 rfl fun ρ2 hp2 _ sd hsd => (hp2.2 sd (eval_v0 ρ2 ▸ hsd)).le.trans (by decide))
    (Bbody := 2000 * bW + 300 * bC + 3 * w + 2 ^ 35)
    (ctx.noneOK' fun _ _ _ _ h => nomatch h) ?_) <~ (by omega)
  exact (liftSessReE_some_sessOK (kDecryptAtomicE_sessOK ctx hbW hbC hBcap idA idB
    (.fst (.snd .v2)) (.fst (.snd (.snd (.snd .v2)))) (.snd (.snd (.snd (.snd .v2)))) .v0 rfl
    fun ρ3 hp3 => by ev_use ⟨hp3.1.1.2.2.2.2.1, hp3.1.1.2.2.2.2.2, hp3.2⟩)).conseq (fun _ hp => hp)
    (fun _ _ _ ⟨_, hEq, hqx⟩ decOpt out hsome hdec =>
      hqx out (Option.some.inj (hEq.symm.trans hsome) ▸ hdec)) (by omega)

section RegimeBDischargeAndWitness

/-- Frame-bound discharge for `pq.length ≤ 3600000`. -/
theorem pq_len_le_3600000_of_sat_pqShp {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hℓ : ℓ < 10 ^ 6)
    (pq : Bytes) (hpq : Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq) :
    pq.length ≤ 3600000 := by
  have hbits : (aEnc ℓ Pt (.bytes 32) pq).length ≤ outerPrimCap ℓ := hpq.2
  rw [aEnc_bytes_length] at hbits
  dsimp only [outerPrimCap] at hbits
  have h23 : (2 ^ 23 : ℕ) = 8388608 := by norm_num
  omega

/-- Frame-bound discharge for `Fits w (400 * bW + 2 ^ 31)` and `Fits w (400 * (bC + 8) + 2 ^ 31)`. -/
theorem fits_wire_of_ramWidthOK {ℓ w n qep q : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (400 * (L_inj ℓ n + 8) + 2 ^ 31) ∧ Fits w (400 * (L_honest ℓ + 8) + 2 ^ 31) := by
  unfold RAMWidthOK at hW
  have hlt : Nat.log 2 ((2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1)) < w := by omega
  have hRatch : 921600000 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    unfold ratchetCostBudgetN
    rw [show maxForwardJumps = 25000 from rfl]
    have hqSq : 9 ≤ (q + 2 + 1) ^ 2 := by
      have hq3 : 3 ≤ q + 2 + 1 := by omega
      simpa [Nat.pow_two] using Nat.mul_le_mul hq3 hq3
    exact (by norm_num : 921600000 ≤ (4096 * 9) * 25000).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 4096 hqSq) (Nat.le_add_right _ _))
  have hIo : 3072 * (n + 1) ≤ ramQueryIOK * ((q + 2 + 1) * (n + 1)) := by
    dsimp only [ramQueryIOK]
    exact (by omega : 3072 * (n + 1) ≤ 1024 * (3 * (n + 1))).trans
      (Nat.mul_le_mul_left 1024 (Nat.mul_le_mul_right (n + 1) (by omega)))
  have hTimeGe : 65536 * 921600000 + 3072 * (n + 1) ≤ sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramTime0
    have hCostGe : ratchetCostBudgetN (q + 2) (qep + 1) ≤ ratchetCostBudgetN (q + 2) (qep + 1) +
        CryptoVerification.E2E.ratchetFsAdapterBudgetN (q + 2) (qep + 1) +
        CryptoVerification.E2E.fsRatchetCostBudgetN (q + 2) (qep + 1) +
        CryptoVerification.E2E.spkHopBudgetN q qep ℓ +
        CryptoVerification.E2E.spkLeakRedUBudgetN q :=
      (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
        (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    exact (Nat.add_le_add (Nat.mul_le_mul_left 65536 (hRatch.trans hCostGe)) hIo).trans
      (Nat.le_add_right _ _)
  have hBaseLe : 2 * sessionRAMTimeMax ℓ qep q n + n + 1 ≤
      (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have hConstLe : 400 * (L_honest ℓ + 8) + 2 ^ 31 ≤ 2 * (65536 * 921600000) := by
    dsimp only [L_honest]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 400 (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_of_lt hℓ)) (2 ^ 22)) 8))
      (2 ^ 31)).trans (by norm_num)
  have hSlopeLe : 400 * (n / 9) ≤ 2 * (3072 * (n + 1)) + n + 1 := by
    have := Nat.div_le_self n 9
    omega
  have hInjLe : 400 * (L_inj ℓ n + 8) + 2 ^ 31 ≤ 2 * sessionRAMTimeMax ℓ qep q n + n + 1 := by
    rw [show 400 * (L_inj ℓ n + 8) + 2 ^ 31 = 400 * (n / 9) + (400 * (L_honest ℓ + 8) + 2 ^ 31) by
      dsimp only [L_inj]
      ring]
    calc 400 * (n / 9) + (400 * (L_honest ℓ + 8) + 2 ^ 31)
        ≤ (2 * (3072 * (n + 1)) + n + 1) + 2 * (65536 * 921600000) := Nat.add_le_add hSlopeLe hConstLe
      _ = 2 * (65536 * 921600000 + 3072 * (n + 1)) + n + 1 := by ring
      _ ≤ 2 * sessionRAMTimeMax ℓ qep q n + n + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hTimeGe) n) 1
  have hHonLe : 400 * (L_honest ℓ + 8) + 2 ^ 31 ≤ 400 * (L_inj ℓ n + 8) + 2 ^ 31 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 400 (Nat.add_le_add_right
      (Nat.le_add_left (L_honest ℓ) (n / 9)) 8)) (2 ^ 31)
  have hp := Nat.lt_pow_of_log_lt (by decide : 1 < 2) hlt
  exact ⟨lt_of_le_of_lt (hInjLe.trans hBaseLe) hp, lt_of_le_of_lt (hHonLe.trans (hInjLe.trans hBaseLe)) hp⟩

end RegimeBDischargeAndWitness

end Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK
