/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto  -- proof-setup: allow-public-import mkPubAtomicC, parseRecvAtomicC, knownSeedDecryptAtomicFastC, and wire/curve helpers appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap  -- proof-setup: allow-public-import SimFig8WireSnap.{mkPubAtomicC, parseRecvAtomicC} appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import RAMWidthOK and sessionRAMTimeMax appear in exported fits_wire_of_ramWidthOK and regimeB_*
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase  -- proof-setup: allow-public-import sessBaseIface, spqrSiteD1600, liftSessReC, liftSessReE, and sessOpAnsCap appear in exported signatures
import Computational.Proofs.E2E.Dsl.SpqrSimChain
import Computational.Proofs.E2E.Dsl.SpqrSimHist
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.SpqrSimSend
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# Polymorphic `SessOK` Certificates for SPQR Send/Recv, Wire/Curve Helpers, & Snapshot Seed Decryption (`OuterDFSimCryptoSOK`)

**Not trusted.** Shared cryptographic `SessOK` module consumed by both `#51` (`simFig8` on
`Fig8G Pt ℓ`) and `#52` (`simDeliverForge` on `Fig8DFG Pt ℓ`), polymorphic over any target oracle
interface `{ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}`:

* **§1 `CryptoQuerySuite`, `dfCryptoQuerySuite_opCap`, `f8CryptoQuerySuite_opCap`, & Primitive Query Combinators**:
  unified primitive-query certificate `CryptoQuerySuite` giving per-`SessOp` answer caps
  (`sessOpAnsCap ℓ`, including `.spqr .spqrChainNextKey ↦ 1024`) and exact `layEnc`-driven `XQ + 6`
  bounds, instantiated at both `(dfChalAnsA_opCap, dfSessQueryCodeAll_opCap)` and
  `(fig8ChalAnsA_opCap, f8SessQueryCodeAll_opCap)`.
* **§2 Pure Expression Combinators, Direct `foldrB` Engine, & `liftSessReE_findSomeOptB_sessOK`**:
  fast compositional `PureOK` / `exprNoOp` / `foldrB_pure_ok` rules avoiding `Shp.sub`/`loopShp`
  kernel unfolding, plus `liftSessReE_findSomeOptB_sessOK` for query-bearing candidate scans and
  `renComp`/`wk1Comp` renaming bridges.
* **§3 `ChainWF`, `spqrSendAtomicC_sessOK`, & `mkPub*AtomicC_sessOK`**:
  proves `SessOK` within `Be + 2 ^ 37` for `spqrSendAtomicC`, `SimFig8Crypto.mkPubRawAtomicC`,
  `SimFig8WireSnap.mkPubAtomicC`, and `SimFig8Crypto.mkPubAtomicC`.
* **§4 `spqrRecvAtomicC_sessOK` & `parseRecv*AtomicC_sessOK`**:
  proves `SessOK` within `Be + 400 * bW + 2 ^ 37` for `spqrRecvAtomicC`,
  `SimFig8Crypto.parseRecvRawAtomicC`, `SimFig8WireSnap.parseRecvAtomicC`, and
  `SimFig8Crypto.parseRecvAtomicC`.
* **§5 Wire/Curve Helpers & `knownSeedBAtomicFastC_sessOK` / `kDecryptAtomicE_sessOK` / `knownSeedDecryptAtomicFastC_sessOK`**:
  proves `SessOK` for `toWireAtomicE`, `lctSaltEqAtomicE`, `lctSaltEqOfLctAtomicE`,
  `ratchetKeyAdmissibleAtomicE`, `isZeroPtOptAtomicE`, `knownSeedBAtomicFastC` (`= knownSeedBAtomicC`),
  `kDecryptAtomicE`, and `knownSeedDecryptAtomicFastC` (`= knownSeedDecryptAtomicC`).
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey Params PublicKey)
open CryptoGames.Ratchet (chainKeySeed messageKeySeed)
open CryptoGames.SM (boolEq leN minN minN_eval otherE pGet sendsInE)
open CryptoVerification.E2E (Bytes paramsV1 toU8)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK ramQueryIOK ramTime ramTime0 ramTimeK)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPtDecOp AtomicPureOp AtomicSort
  AtomicSpqrKemOp AtomicSymOp B BV128 BV256 BV512 Comp Env Expr GhostStT IdKey Iface Ops PB PK
  PlainT PtT SMTag SMTagDF Sig Ty U32 U64 U8 UniformSamplerTag Var atomicCurveCheckOps
  atomicFig8Ops atomicPtDecOps atomicPureOps atomicSessionOps atomicSig bits drRecvChainT
  drSenderChainT fig8CtT fig8HdrT fig8SmIface fig8SmIfaceDF ghostPartsT ghostSplitEval lctT
  liftRen lpubT signalParsedT spqrChainT spqrDirT spqrEpochLinkT spqrParamsT spqrPrevEntryT
  spqrStatePartsT spqrVnT wireSaltCtT)
open SessionPrim (SessOp curveOpList grpOpList sessPrimSpec spqrOpList symOpList)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK

open Computational.Proofs.E2E.Dsl.SpqrSimChain (clearLinkSendNext clearLinkSendNextExpr
  clearSendPrefixV linksClearSendPrefixExpr listDropExpr listGetExpr listSetExpr
  spqrAddEpochOptComp spqrBraidRecvC spqrBraidSendC spqrChainAddEpochC spqrChainFromVnC
  spqrChainNextKeyC spqrChainSendKeyComp spqrEpochIdxExpr spqrNegotiateInitC spqrResolveChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimHist (spqrCatchAccT spqrChainRecvKeyComp spqrDirKeyComp
  spqrDirKeyFwdComp spqrKeyAdvanceComp spqrKeyAdvanceFuelComp spqrKeyAdvanceStep spqrListRevExpr
  spqrPrevGcExpr spqrPrevGcFuelExpr spqrPrevGetExpr spqrPrevGetFuelExpr)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrPreambleT spqrRecvComp spqrRecvGreaterComp
  spqrRecvPrepStateComp spqrRecvV1BodyComp spqrRunRecvChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimSend (spqrRunSendChainComp spqrSendComp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (emptyE2EIface
  eval_sessPureOp liftCompEmpty liftCtx liftExpr liftOpExpr liftPureOpExpr liftSort liftTy
  liftVar renComp renExpr sessCurveOp sessGroupOp sessPtDecOp sessPureOp sessSpqrKemOp sessSymOp
  spqrRecvAtomicC spqrSendAtomicC wk1Comp wk1Ren zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (addrCheckE candFinishIterC
  candK1EntryE candK2EntryE candK3EntryE candK4CurE candK4CurT candK4InnerE candT chainCountStepE
  chainSeedIterC ckCandNatE effSaltE findSomeOptB getLastOptB gpRecvChains gpRootKey gpSenderChain
  hmacOneE injOKAtomicE isZeroPtOptAtomicE kDecOutT kDecryptAtomicE kDecryptAtomicPE
  knownSeedBAtomicC knownSeedBAtomicFastC knownSeedDecryptAtomicC knownSeedDecryptAtomicFastC
  lctSaltEqAtomicE lctSaltEqOfLctAtomicE mkPubAtomicC mkPubInpE mkPubRawAtomicC optBytesLitE
  orElseOptE parseBodyE parseOutT parseRecvAtomicC parseRecvRawAtomicC
  ratchetKeyAdmissibleAtomicE serializedPartyAddresses_len_le_36 snapCandFastE toWireAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simBaseT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet idKeyAtomLitE liftFig8Expr
  sOpCurve sOpGrp sOpPtDec sOpPure sOpSym ssPq ssUnackA)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX foldrX_le_length_mul
  loopX loopX_le_mul)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (E2EPureOp e2eOps
  e2eSig)
open Computational.Proofs.ReductionDsl.Fig8Atomic (lPubOfExpr opPure)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl TEmbed guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (curveTbl fig8Tbl fsTbl grpTbl ptDecTbl
  ptEncTbl sessTbl sessTblL spqrTbl symTbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat Shp sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.Layout (layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm grpCod_layEnc
  spqrCod_adm spqrCod_layEnc symCod_adm symCod_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer curveOpDomSer_bits grpOpDomSer
  grpOpDomSer_bits prefixedFlatSer_bits ptDecDomSer ptDecDomSer_bits ptEncDomSer ptEncDomSer_bits
  regQ_ge13 sessDomSer sessDomTy sessDom_tyFlat sessOpFlat sessOpTagBits sessOpTagBits_eq
  spqrFlatOpDomSer spqrFlatOpDomSer_bits spqrOpFlat symOpDomSer symOpDomSer_bits tyFlat_noTbl)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC dropSamplePtSamp isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessBaseWireBij sessPtIface sessReSampFn
  withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (spqrChainAddEpochDomSer
  spqrChainAddEpochDomSer_bits)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (dropSamplePtC_eq_poly
  dropSamplePtC_renameM_poly noSamp_renameM_poly pure_mem_gsupp_poly reSampC_renameM_poly)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (caps_primAnsShp
  dom_noTbl_of_primTag_poly primHmacTagExtraPoly prim_cod_adm_and_noNat_poly toQ_prim_encode_len_le_poly
  layEnc_len_le_tyDomBits mkSessQueryCodeAll_cap_prim_XQ_le_exact outerPrimCap primAnsShp
  sat_primAnsShp_of_layEnc spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (isFixedShpTy liftSessReE_caseOpt_sessOK
  liftSessReE_fst_sessOK liftSessReE_ite_sessOK liftSessReE_letE_sessOK liftSessReE_pair_sessOK
  liftSessReE_snd_sessOK liftSessReE_some_sessOK optBytesLitE_ok optBytesLitE_sessOK
  pureOp_siteD1600_le sat_primAnsShp_of_isFixedShpTy sessOpAnsCapLocal)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseOpt_qFree liftSessReC_caseSum_qFree liftSessReC_ite_qFree
  liftSessReC_iter_qFree liftSessReC_renameM liftSessReE liftSessReE_of_qFree liftSessReE_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (GhostSnapWF caps_ghostSnapPartsShp
  ghostSnapPartsShp ghostSnapWF_ioW_split ghostSnapWF_sat_parts ghostSnapWF_valFitsW_parts
  outerPureHooks outerPureHooks_sound spqrStatePartsConstShp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  natLeavesLt_of_layNoNatTag)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap dfSessQueryCodeAll_opCap
  f8SessQueryCodeAll_opCap fig8ChalAnsA_opCap sessAnsPred_opCap sessOpAnsCap
  sessOpAnsCap_le_primCap sessOpOfBaseTag)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


/-! ## §1. `CryptoQuerySuite`, `dfCryptoQuerySuite_opCap`, `f8CryptoQuerySuite_opCap`, & Primitive Combinators -/

section CryptoSuite

/-- Extra wire-tag bit allowance for parametric `.hmacSha256Op m` on a primitive `sessTblL` tag. -/
abbrev primHmacTagExtra := @primHmacTagExtraPoly

/-- Query-serialization slope (`4097` for `.spqrChainAddEpoch`, `97` for all flat primitive ops). -/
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
  rcases g₁ with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩
  · exact nomatch h
  · cases o; rfl
  · exact symCod_adm o
  · exact grpCod_adm o
  · cases o; rfl
  · cases o <;> rfl
  · exact spqrCod_adm o

/-- Target-polymorphic primitive-query certificate on `sessBaseIface … I` giving per-`SessOp`
encoded answer bounds (`sessOpAnsCap ℓ`) and exact `layEnc`-driven `XQ + 6` bounds. -/
structure CryptoQuerySuite {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {ιW : Type} {W : OracleSpec ιW} (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w)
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
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt codTy (adm_noTbl codTy (cod_adm_of_primTag g₁))) y).length ≤ cap ∧
        NatLeavesLt 1 codTy y
  xq_prim :
    ∀ (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true }) (qbits : ℕ) x,
      let domTy := (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁)
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt domTy (dom_noTbl_of_primTag g₁)) x).length ≤ qbits →
      let codTy := (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod (.inl g₁)
      let cap := match sessOpOfBaseTag (I := I) (.inl g₁) with
        | some o => sessOpAnsCap ℓ o
        | none => outerPrimCap ℓ
      let K_cod := sLayPtK codTy
      qc.XQ (.inl g₁) x + 6 ≤
        primQuerySlope g₁ * (24 + primHmacTagExtra g₁ + qbits) + (K_cod + 2) * cap + K_cod + w + 33000

/-- Concrete `CryptoQuerySuite` instance for `#52` (`simDeliverForge`) at
`(dfChalAnsA_opCap, dfSessQueryCodeAll_opCap)`. -/
theorem dfCryptoQuerySuite_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (capTag : SMTagDF → ℕ) : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) capTag fig8CapNat)
      (dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag fig8CapNat) where
  ans_prim g₁ x y hy := by
    obtain ⟨_, hlenEq, hnl⟩ := prim_cod_adm_and_noNat_poly (fig8SmDFWireBij ℓ Pt) g₁ x y
    dsimp only [dfChalAnsA_opCap, sessAnsPred_opCap] at hy
    refine ⟨hlenEq.trans_le ?_, hnl⟩
    cases hs : sessOpOfBaseTag (I := fig8SmIfaceDF ℓ Pt) (.inl g₁) with
    | none => rw [hs] at hy; exact hy.trans (Nat.zero_le _)
    | some o => rw [hs] at hy; exact hy
  xq_prim g₁ qbits x hx := by
    have hqlen := toQ_prim_encode_len_le_poly (fig8SmDFWireBij ℓ Pt) g₁ qbits x hx
    let capAt : ℕ := match sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) (.inl g₁) with
      | some o => sessOpAnsCap ℓ o
      | none => 0
    have hex := mkSessQueryCodeAll_cap_prim_XQ_le_exact
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (cap := capAt) (fig8SmDFWireBij ℓ Pt) hw0
      (Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift.dfChalQC_tight w hw0 capTag fig8CapNat)
      (.inl g₁) (fun _ h => nomatch h) x
    have hcapEq : capAt ≤ (match sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) (.inl g₁) with
         | some o => sessOpAnsCap ℓ o | none => outerPrimCap ℓ) := by
      dsimp only [capAt]
      cases sessOpOfBaseTag (I := fig8SmIfaceDF ℓ Pt) (.inl g₁) with
      | none => exact Nat.zero_le _
      | some _ => exact le_rfl
    have hslopeEq : Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase.tagQuerySlope
          (I := fig8SmIfaceDF ℓ Pt) (.inl g₁) = primQuerySlope g₁ := by
      rcases g₁ with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩
      · exact nomatch h
      all_goals (try cases o) <;> rfl
    change (Computational.Proofs.WordRAM.Session.Fig8TightCodecs.mkSessQueryCodeAll_cap
      (fig8SmDFWireBij ℓ Pt) w hw0 capAt
      (Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift.dfChalQC_tight
        w hw0 capTag fig8CapNat)).XQ (.inl g₁) x + 6 ≤ _
    refine hex.trans ?_
    rw [hslopeEq]
    exact Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add (Nat.mul_le_mul_left _ hqlen) (Nat.mul_le_mul_left _ hcapEq)) _) _) _

/-- Concrete `CryptoQuerySuite` instance for `#51` (`simFig8`) at
`(fig8ChalAnsA_opCap, f8SessQueryCodeAll_opCap)`. -/
theorem f8CryptoQuerySuite_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (capTag : SMTag → ℕ) : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) capTag fig8CapNat)
      (f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag fig8CapNat) where
  ans_prim g₁ x y hy := by
    obtain ⟨_, hlenEq, hnl⟩ := prim_cod_adm_and_noNat_poly (fig8SmWireBij ℓ Pt) g₁ x y
    dsimp only [fig8ChalAnsA_opCap, sessAnsPred_opCap] at hy
    refine ⟨hlenEq.trans_le ?_, hnl⟩
    cases hs : sessOpOfBaseTag (I := fig8SmIface ℓ Pt) (.inl g₁) with
    | none => rw [hs] at hy; exact hy.trans (Nat.zero_le _)
    | some o => rw [hs] at hy; exact hy
  xq_prim g₁ qbits x hx := by
    have hqlen := toQ_prim_encode_len_le_poly (fig8SmWireBij ℓ Pt) g₁ qbits x hx
    let capAt : ℕ := match sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt) (.inl g₁) with
      | some o => sessOpAnsCap ℓ o
      | none => 0
    have hex := mkSessQueryCodeAll_cap_prim_XQ_le_exact
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (cap := capAt) (fig8SmWireBij ℓ Pt) hw0
      (SessOpAnsCap.f8ChalQC_tight35 w hw0 capTag fig8CapNat)
      (.inl g₁) (fun _ h => nomatch h) x
    have hcapEq : capAt ≤ (match sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt) (.inl g₁) with
         | some o => sessOpAnsCap ℓ o | none => outerPrimCap ℓ) := by
      dsimp only [capAt]
      cases sessOpOfBaseTag (I := fig8SmIface ℓ Pt) (.inl g₁) with
      | none => exact Nat.zero_le _
      | some _ => exact le_rfl
    have hslopeEq : Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase.tagQuerySlope
          (I := fig8SmIface ℓ Pt) (.inl g₁) = primQuerySlope g₁ := by
      rcases g₁ with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩
      · exact nomatch h
      all_goals (try cases o) <;> rfl
    change (Computational.Proofs.WordRAM.Session.Fig8TightCodecs.mkSessQueryCodeAll_cap
      (fig8SmWireBij ℓ Pt) w hw0 capAt
      (SessOpAnsCap.f8ChalQC_tight35 w hw0 capTag fig8CapNat)).XQ (.inl g₁) x + 6 ≤ _
    refine hex.trans ?_
    rw [hslopeEq]
    exact Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add (Nat.mul_le_mul_left _ hqlen) (Nat.mul_le_mul_left _ hcapEq)) _) _) _

/-- Polymorphic `SessOK.query` core for any primitive tag `.inl g₁` given a direct `layEnc` bound
`qbits` on the query argument. -/
private theorem primCryptoQuery_lay_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
    (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true }) (qbits : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {ca : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (reSampI
        (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))
      Γ ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁))}
    {Ba Bq : ℕ} (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P ca
      (fun _ va =>
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt _ (dom_noTbl_of_primTag (I := I) g₁)) va).length ≤ qbits)
      Ba)
    (hBq :
      let codTy := (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod (.inl g₁)
      let cap := match sessOpOfBaseTag (I := I) (.inl g₁) with
        | some o => sessOpAnsCap ℓ o
        | none => outerPrimCap ℓ
      let K_cod := sLayPtK codTy
      primQuerySlope g₁ * (24 + primHmacTagExtra g₁ + qbits) +
        (K_cod + 2) * cap + K_cod + w + 33000 ≤ Bq) :
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
    let codTy := (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod (.inl g₁)
    let cap := match sessOpOfBaseTag (I := I) (.inl g₁) with
      | some o => sessOpAnsCap ℓ o
      | none => outerPrimCap ℓ
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (.bind ca (.bind (Comp.query (I := J_re) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))))
      (fun _ y =>
        Sat (aEnc ℓ Pt) codTy (primAnsShp ℓ cap 0 codTy) y ∧
          (layEnc (aEnc ℓ Pt)
            (sLayPt ℓ Pt codTy (adm_noTbl codTy (cod_adm_of_primTag (I := I) g₁))) y).length ≤ cap ∧
          (isFixedShpTy codTy = true → Sat (aEnc ℓ Pt) codTy (primAnsShp ℓ 0 0 codTy) y))
      (Ba + Bq) := by
  intro J_re codTy cap
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hcapLe : cap ≤ outerPrimCap ℓ := by
    dsimp only [cap]
    cases sessOpOfBaseTag (I := I) (.inl g₁) with
    | none => exact le_rfl
    | some o => exact sessOpAnsCap_le_primCap ℓ o
  have hcapFits : Fits w cap :=
    lt_of_lt_of_le
      (lt_of_le_of_lt hcapLe (lt_trans (by dsimp only [outerPrimCap]; omega : outerPrimCap ℓ < 2 ^ 30)
          (by norm_num : 2 ^ 30 < 2 ^ 64)))
      h2pow
  have hcaps : Caps w codTy (primAnsShp ℓ cap 0 codTy) :=
    caps_primAnsShp hw64 hℓ hcapFits (Nat.two_pow_pos w) codTy
  have hq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ' =>
        P (envTl ρ') ∧
          (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt _ (dom_noTbl_of_primTag (I := I) g₁)) (envHd ρ')).length ≤ qbits)
      (Comp.query (I := J_re) (Sum.inl g₁) (.var .zero))
      (fun _ y =>
        Sat (aEnc ℓ Pt) codTy (primAnsShp ℓ cap 0 codTy) y ∧
          (layEnc (aEnc ℓ Pt)
            (sLayPt ℓ Pt codTy (adm_noTbl codTy (cod_adm_of_primTag (I := I) g₁))) y).length ≤ cap ∧
          (isFixedShpTy codTy = true → Sat (aEnc ℓ Pt) codTy (primAnsShp ℓ 0 0 codTy) y))
      Bq :=
    (SessOK.query (I := J_re) (W := spqrSiteD1600 (w := w) (by omega) qc)
      (Sum.inl g₁) (.var .zero) (Be := 0) (Bq := Bq)
      (fun ρ' hp' _ => by
        rcases ρ' with (_ | ⟨va, _⟩)
        exact ⟨trivial, le_rfl, (hCrypto.xq_prim g₁ qbits va hp'.2).trans hBq⟩)
      (fun ρ' _ _ y hy => by
        rcases ρ' with (_ | ⟨va, _⟩)
        obtain ⟨hlay, hnl⟩ := hCrypto.ans_prim g₁ va y hy
        have hsat : Sat (aEnc ℓ Pt) codTy (primAnsShp ℓ cap 0 codTy) y :=
          sat_primAnsShp_of_layEnc hPt768 codTy (cod_adm_of_primTag (I := I) g₁) y hlay hnl
        exact ⟨valFitsW_of_sat (aEnc ℓ Pt) w codTy _ y hcaps hsat,
          hsat, hlay, fun hf => sat_primAnsShp_of_isFixedShpTy hPt768 codTy hf y⟩)) <~ (by omega)
  exact (SessOK.bind ha (SessOK.bind hq
      (SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc) (e := .var .zero) (B := 0) (fun _ _ _ => trivial)
        (fun ρ'' hp'' _ => by rcases ρ'' with (_ | ⟨y, _⟩); exact hp''.2)
        (fun _ _ _ => le_rfl)))).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

private theorem arith_sym_bq (A K C w : ℕ) (hK : K ≤ 630) :
    A + (K + 2) * C + K + w + 33000 ≤ A + 632 * C + w + 33630 := by
  have hm : (K + 2) * C ≤ 632 * C := Nat.mul_le_mul_right C (by omega)
  omega


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lReE" => liftSessReE C K Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sTblL" => sessTblL ℓ Pt W C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- Polymorphic `SessOK` combinator for `sessSpqrKemOp o a` parameterized by a direct `layEnc`
bit-length cap `qbits` on the query argument (avoids nested-list `tyDomBits` blowup on
`spqrChainAddEpoch`, and tightens `.spqrChainNextKey` answers to `1024` bits!). -/
theorem liftSessReE_spqrOp_lay_crypto_sessOK
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (o : AtomicSpqrKemOp) (qbits : ℕ)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ (o.dom ℓ Pt)}
 {Ba : ℕ}
 (ha : SOKw A (WD16 (by omega) qc) P (lReE (by omega) a)
 (fun _ va =>
 (layEnc (sEnc) (sLayPt ℓ Pt (o.dom ℓ Pt) (noTbl_of_check _ (by cases o <;> rfl))) va).length ≤ qbits)
 Ba) :
    let cap := sessOpAnsCap ℓ (.spqr o)
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (sessSpqrKemOp o a))
      (fun _ y =>
        SatE (o.cod ℓ Pt) (primAnsShp ℓ cap 0 (o.cod ℓ Pt)) y ∧
          (layEnc (sEnc) (sLayPt ℓ Pt (o.cod ℓ Pt) (adm_noTbl _ (spqrCod_adm o))) y).length ≤ cap ∧
          (isFixedShpTy (o.cod ℓ Pt) = true → SatE (o.cod ℓ Pt) (primAnsShp ℓ 0 0 (o.cod ℓ Pt)) y))
      (Ba + (if o == .spqrChainAddEpoch then 4097 else 97) * (24 + qbits) +
        (sLayPtK (o.cod ℓ Pt) + 2) * sessOpAnsCap ℓ (.spqr o) +
        sLayPtK (o.cod ℓ Pt) + w + 33000) := by
  intro cap
  let g₁ : { op // (sTblL op).isSome = true } := ⟨.inr o, rfl⟩
  let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
  let J_re := reSampI (sBaseI) (sReFn (by omega))
  have heq : lReE (by omega) (sessSpqrKemOp o a) = .bind (lReE (by omega) a)
        (.bind (Comp.query (I := J_re) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))) :=
    congrArg (reSampC _)
      (dropSamplePtC_eq_poly (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) (c₂ := .bind
          (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret a))
          (.bind (Comp.query (I := J0) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))))
        rfl _
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret a), rfl⟩))
  rw [heq]
  have htagEq : sessOpOfBaseTag (I := I) (.inl g₁) = some (.spqr o) := by
    cases o <;> rfl
  have hBq : primQuerySlope g₁ * (24 + primHmacTagExtra g₁ + qbits) + (sLayPtK ((sBaseI).cod (.inl g₁)) + 2) *
          (match sessOpOfBaseTag (I := I) (.inl g₁) with
           | some op => sessOpAnsCap ℓ op
           | none => outerPrimCap ℓ) +
        sLayPtK ((sBaseI).cod (.inl g₁)) + w + 33000 ≤
      (if o == .spqrChainAddEpoch then 4097 else 97) * (24 + qbits) +
        (sLayPtK (o.cod ℓ Pt) + 2) * sessOpAnsCap ℓ (.spqr o) +
        sLayPtK (o.cod ℓ Pt) + w + 33000 := by
    rw [htagEq]
    cases o <;> (
      dsimp only [g₁, primQuerySlope, primHmacTagExtra, sessBaseIface, withBaseSmp, sessPtIface,
        withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, spqrTbl,
        atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps,
        ReductionDsl.atomicSpqrKemOps, Ops.sum]
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.add_zero]
      exact le_rfl)
  have ha' : SOKw A (WD16 (by omega) qc) P (lReE (by omega) a)
      (fun _ va =>
        (layEnc (sEnc) (sLayPt ℓ Pt _ (dom_noTbl_of_primTag (I := I) g₁)) va).length ≤ qbits)
      Ba :=
    ha.conseq (fun _ hp => hp)
      (fun _ va _ h => by cases o <;> exact h) le_rfl
  exact (primCryptoQuery_lay_sessOK hw64 hPt hℓ A qc hCrypto g₁ qbits ha' hBq).conseq (fun _ hp => hp)
    (fun _ y _ hy => by rw [htagEq] at hy; cases o <;> exact hy) (by simp only [Nat.add_assoc]; exact le_rfl)

/-- Polymorphic `SessOK` combinator for `sessSymOp o a` (`o : AtomicSymOp`). -/
theorem liftSessReE_symOp_crypto_sessOK
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (o : AtomicSymOp) (sh : Shp (o.dom ℓ Pt))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ (o.dom ℓ Pt)}
 {Ba : ℕ}
 (ha : SOKw A (WD16 (by omega) qc) P (lReE (by omega) a) (fun _ va => SatE (o.dom ℓ Pt) sh va) Ba) :
    let cap := sessOpAnsCap ℓ (.sym o)
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (sessSymOp o a))
      (fun _ y =>
        SatE (o.cod ℓ Pt) (primAnsShp ℓ cap 0 (o.cod ℓ Pt)) y ∧
          (isFixedShpTy (o.cod ℓ Pt) = true → SatE (o.cod ℓ Pt) (primAnsShp ℓ 0 0 (o.cod ℓ Pt)) y))
      (Ba + 97 * (24 + (match o with | .hmacSha256Op k => 2 * bits k.1 | _ => 0) +
        tyDomBits (o.dom ℓ Pt) sh) + 632 * sessOpAnsCap ℓ (.sym o) + w + 33630) := by
  intro cap
  let g₁ : { op // (sTblL op).isSome = true } := ⟨.inl (.inl (.inl (.inr (.inr o)))), rfl⟩
  let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
  let J_re := reSampI (sBaseI) (sReFn (by omega))
  have heq : lReE (by omega) (sessSymOp o a) = .bind (lReE (by omega) a)
        (.bind (Comp.query (I := J_re) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))) :=
    congrArg (reSampC _)
      (dropSamplePtC_eq_poly (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) (c₂ := .bind
          (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret a))
          (.bind (Comp.query (I := J0) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))))
        rfl _
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret a), rfl⟩))
  rw [heq]
  have htagEq : sessOpOfBaseTag (I := I) (.inl g₁) = some (.sym o) := by
    cases o <;> rfl
  have hK : sLayPtK ((sBaseI).cod (.inl g₁)) ≤ 630 := by
    cases o <;> (
      dsimp only [g₁, sessBaseIface, withBaseSmp, sessPtIface, withOpQ, Sum.elim, Option.get,
        Option.map, sessTblL, sessTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, symTbl,
        atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps,
        ReductionDsl.atomicSymOps, Ops.sum, sLayPtK, AtomicSymOp.cod, B, BV128, BV256, PK,
        PlainT, U32]
      decide)
  have hBq : primQuerySlope g₁ * (24 + primHmacTagExtra g₁ + tyDomBits (o.dom ℓ Pt) sh) +
        (sLayPtK ((sBaseI).cod (.inl g₁)) + 2) *
          (match sessOpOfBaseTag (I := I) (.inl g₁) with
           | some op => sessOpAnsCap ℓ op
           | none => outerPrimCap ℓ) +
        sLayPtK ((sBaseI).cod (.inl g₁)) + w + 33000 ≤
      97 * (24 + (match o with | .hmacSha256Op k => 2 * bits k.1 | _ => 0) +
        tyDomBits (o.dom ℓ Pt) sh) + 632 * sessOpAnsCap ℓ (.sym o) + w + 33630 := by
    rw [htagEq]
    dsimp only
    have hslope : primQuerySlope g₁ = 97 := rfl
    have hhmac : primHmacTagExtra g₁ = (match o with | .hmacSha256Op k => 2 * bits k.1 | _ => 0) := by
      cases o <;> rfl
    rw [hslope, hhmac]
    exact arith_sym_bq _ _ _ w hK
  have ha' : SOKw A (WD16 (by omega) qc) P (lReE (by omega) a)
      (fun _ va =>
        (layEnc (sEnc) (sLayPt ℓ Pt _ (dom_noTbl_of_primTag (I := I) g₁)) va).length ≤
          tyDomBits (o.dom ℓ Pt) sh)
      Ba :=
    ha.conseq (fun _ hp => hp)
      (fun _ va _ hva => by
        cases o <;> exact layEnc_len_le_tyDomBits _ (noTbl_of_check _ rfl) sh va hva) le_rfl
  exact (primCryptoQuery_lay_sessOK hw64 hPt hℓ A qc hCrypto g₁ (tyDomBits (o.dom ℓ Pt) sh) ha' hBq).conseq
    (fun _ hp => hp) (fun _ y _ hy => by
      rw [htagEq] at hy
      cases o <;> exact ⟨hy.1, hy.2.2⟩)
    (by simp only [Nat.add_assoc]; exact le_rfl)

/-- Polymorphic `SessOK` combinator for `sessPtDecOp .ptDecPk a`. -/
theorem liftSessReE_ptDec_crypto_sessOK
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ PK}
 {Ba : ℕ}
 (ha : SOKw A (WD16 (by omega) qc) P (lReE (by omega) a) (fun _ va => SatE PK (2, 256) va) Ba) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (sessPtDecOp .ptDecPk a))
      (fun _ y => SatE (.opt PtT) (1, 768) y)
      (Ba + w + 800000) := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  let g₁ : { op // (sTblL op).isSome = true } := ⟨.inl (.inr (.inl .ptDecPk)), rfl⟩
  let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
  let J_re := reSampI (sBaseI) (sReFn (by omega))
  have heq : lReE (by omega) (sessPtDecOp .ptDecPk a) = .bind (lReE (by omega) a)
        (.bind (Comp.query (I := J_re) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))) :=
    congrArg (reSampC _)
      (dropSamplePtC_eq_poly (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) (c₂ := .bind
          (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret a))
          (.bind (Comp.query (I := J0) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))))
        rfl _
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret a), rfl⟩))
  rw [heq]
  have htagEq : sessOpOfBaseTag (I := I) (.inl g₁) = some .ptDec := rfl
  let K0 := sLayPtK ((sBaseI).cod (.inl g₁))
  have hK : K0 ≤ 600 := by
    dsimp only [K0, g₁, sessBaseIface, withBaseSmp, sessPtIface, withOpQ, Sum.elim, Option.get,
      Option.map, sessTblL, sessTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, ptDecTbl,
      atomicSessionOps, ReductionDsl.atomicFig8Ops, atomicPtDecOps, Ops.sum, sLayPtK, PtT]
    decide
  have hBq : primQuerySlope g₁ * (24 + primHmacTagExtra g₁ + tyDomBits (PK (ℓ := ℓ) (Pt := Pt)) (2, 256)) +
        (K0 + 2) *
          (match sessOpOfBaseTag (I := I) (.inl g₁) with
           | some op => sessOpAnsCap ℓ op
           | none => outerPrimCap ℓ) +
        K0 + w + 33000 ≤
      w + 800000 := by
    rw [htagEq]
    have hslope : primQuerySlope g₁ = 97 := rfl
    have hhmac : primHmacTagExtra g₁ = 0 := rfl
    have hcap : sessOpAnsCap ℓ .ptDec = 1024 := rfl
    have hdom : tyDomBits (PK (ℓ := ℓ) (Pt := Pt)) (2, 256) ≤ 1000 := by dsimp only [tyDomBits, PK, B]; decide
    have hsl : primQuerySlope g₁ * (24 + primHmacTagExtra g₁ + tyDomBits (PK (ℓ := ℓ) (Pt := Pt)) (2, 256)) ≤
          97 * (24 + 0 + 1000) := by
      rw [hslope, hhmac]
      exact Nat.mul_le_mul_left 97 (Nat.add_le_add_left hdom 24)
    have hm : (K0 + 2) *
        (match some SessOp.ptDec with
         | some op => sessOpAnsCap ℓ op
         | none => outerPrimCap ℓ) ≤ 602 * 1024 := by
      dsimp only; rw [hcap]
      exact Nat.mul_le_mul_right 1024 (by omega)
    omega
  have ha' : SOKw A (WD16 (by omega) qc) P (lReE (by omega) a)
      (fun _ va =>
        (layEnc (sEnc) (sLayPt ℓ Pt _ (dom_noTbl_of_primTag (I := I) g₁)) va).length ≤
          tyDomBits (PK (ℓ := ℓ) (Pt := Pt)) (2, 256))
      Ba :=
    ha.conseq (fun _ hp => hp)
      (fun _ va _ hva =>
        layEnc_len_le_tyDomBits (PK (ℓ := ℓ) (Pt := Pt)) (noTbl_of_check _ rfl) (2, 256) va hva)
      le_rfl
  exact (primCryptoQuery_lay_sessOK hw64 hPt hℓ A qc hCrypto g₁
    (tyDomBits (PK (ℓ := ℓ) (Pt := Pt)) (2, 256)) ha' hBq).conseq
    (fun _ hp => hp) (fun _ y _ _ => sat_primAnsShp_of_isFixedShpTy hPt768 (.opt PtT) rfl y)
    (by simp only [Nat.add_assoc]; exact le_rfl)

end AutoVars

end CryptoSuite

/-! ## §2. Pure Expression Combinators, Direct `foldrB` Engine, & `liftSessReE_findSomeOptB_sessOK` -/

section PureAndFoldrCombinators

abbrev renExpr_eq_renameM := @AutoSessOuterdfSimPolyBase.renExpr_eq_renameM
abbrev renComp_eq_renameM := @AutoSessOuterdfSimPolyBase.renComp_eq_renameM
abbrev exprNoOp := @AutoSessOuterdfSimPolyBase.exprNoOp
abbrev qFree_of_exprNoOp := @AutoSessOuterdfSimPolyBase.qFree_of_exprNoOp
abbrev exprWork_of_exprNoOp := @AutoSessOuterdfSimPolyBase.exprWork_of_exprNoOp

/-- Direct step-indexed `exprFitsW ∧ Inv ∧ exprWork` lemma for any pure `.foldrB K l z fb`
without unfolding `Shp.sub` or `loopShp`. -/
theorem foldrB_pure_ok {S : Sig} {O : Ops S} {w : ℕ} (enc : (b : S.Base) → S.den b → List Bool)
    (wf : (o : O.Op) → (O.dom o).denote → ℕ) {Γ : List (Ty S)} {t u : Ty S}
    (K : ℕ) (l : Expr O Γ (.list t)) (z : Expr O Γ u) (fb : Expr O (t :: u :: Γ) u) (ρ : Env Γ)
    (XElem : t.denote → Prop) (AccInv : ℕ → u.denote → Prop) (Bl Bz Bf : ℕ) (hK : Fits w K)
    (hl : exprFitsW w enc l ρ ∧ (∀ x ∈ (l.eval ρ).take K, XElem x) ∧ exprWork wf l ρ ≤ Bl)
    (hz : exprFitsW w enc z ρ ∧ AccInv 0 (z.eval ρ) ∧ exprWork wf z ρ ≤ Bz)
    (hfb : ∀ j x acc, j < ((l.eval ρ).take K).length → XElem x → AccInv j acc →
      exprFitsW w enc fb (.cons x (.cons acc ρ)) ∧ AccInv (j + 1) (fb.eval (.cons x (.cons acc ρ))) ∧
        exprWork wf fb (.cons x (.cons acc ρ)) ≤ Bf) :
    exprFitsW w enc (.foldrB K l z fb) ρ ∧ AccInv ((l.eval ρ).take K).length ((Expr.foldrB K l z fb).eval ρ) ∧
      exprWork wf (.foldrB K l z fb) ρ ≤ Bl + Bz + K * Bf := by
  have hlenK : ((l.eval ρ).take K).length ≤ K := List.length_take_le K (l.eval ρ)
  have hdrop : ∀ m : ℕ, m ≤ ((l.eval ρ).take K).length →
        AccInv m ((((l.eval ρ).take K).drop (((l.eval ρ).take K).length - m)).foldr
          (fun y acc => fb.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ∧
        foldrX (fun y acc => fb.eval (.cons y (.cons acc ρ))) (fun y acc => exprWork wf fb (.cons y (.cons acc ρ)))
          (((l.eval ρ).take K).drop (((l.eval ρ).take K).length - m)) (z.eval ρ) ≤ m * Bf := by
    intro m
    induction m with
    | zero =>
        intro _
        rw [Nat.sub_zero, List.drop_length]
        exact ⟨hz.2.1, Nat.zero_le _⟩
    | succ m ih =>
        intro hm
        have hlt : ((l.eval ρ).take K).length - (m + 1) < ((l.eval ρ).take K).length := by omega
        have heqDrop : ((l.eval ρ).take K).drop (((l.eval ρ).take K).length - (m + 1)) =
            ((l.eval ρ).take K)[((l.eval ρ).take K).length - (m + 1)] ::
              ((l.eval ρ).take K).drop (((l.eval ρ).take K).length - m) := by
          have hsub : ((l.eval ρ).take K).length - (m + 1) + 1 = ((l.eval ρ).take K).length - m := by omega
          rw [List.drop_eq_getElem_cons hlt, hsub]
        obtain ⟨hinv, hwk⟩ := ih (Nat.le_of_succ_le hm)
        have hmem : ((l.eval ρ).take K)[((l.eval ρ).take K).length - (m + 1)] ∈
            (l.eval ρ).take K := List.getElem_mem hlt
        have hstep := hfb m ((l.eval ρ).take K)[((l.eval ρ).take K).length - (m + 1)] _
          (by omega) (hl.2.1 _ hmem) hinv
        rw [heqDrop, List.foldr_cons]
        refine ⟨hstep.2.1, ?_⟩
        dsimp only [foldrX]
        have hmul : (m + 1) * Bf = Bf + m * Bf := by rw [Nat.succ_mul, Nat.add_comm]
        rw [hmul]
        exact Nat.add_le_add hstep.2.2 hwk
  refine ⟨⟨hK, hl.1, hz.1, ?_⟩, ?_, ?_⟩
  · intro j x hjx
    obtain ⟨hjlt, rfl⟩ := List.getElem?_eq_some_iff.mp hjx
    have hm : ((l.eval ρ).take K).length - (j + 1) ≤ ((l.eval ρ).take K).length := Nat.sub_le _ _
    have hacc := (hdrop (((l.eval ρ).take K).length - (j + 1)) hm).1
    have hidx : ((l.eval ρ).take K).length - (((l.eval ρ).take K).length - (j + 1)) = j + 1 := by omega
    rw [hidx] at hacc
    exact (hfb (((l.eval ρ).take K).length - (j + 1)) ((l.eval ρ).take K)[j] _
      (by omega) (hl.2.1 _ (List.getElem_mem hjlt)) hacc).1
  · have hfull := (hdrop ((l.eval ρ).take K).length le_rfl).1
    rw [Nat.sub_self, List.drop_zero] at hfull
    exact hfull
  · have hfx := (hdrop ((l.eval ρ).take K).length le_rfl).2
    rw [Nat.sub_self, List.drop_zero] at hfx
    have hfxK := hfx.trans (Nat.mul_le_mul_right Bf hlenK)
    dsimp only [exprWork]
    exact (Nat.add_le_add (Nat.add_le_add hl.2.2 hz.2.2) hfxK).trans (by omega)

abbrev liftSessReE_caseSum_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_caseSum_sessOK
abbrev liftSessReC_caseOpt_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReC_caseOpt_sessOK


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {S : Sig} {O : Ops S}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lReE" => liftSessReE C K Dh encPt encT decT lam I
local notation "lReC" => liftSessReC C K Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sTblL" => sessTblL ℓ Pt W C K Dh encPt encT decT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- Compositional `SessOK` rule for `liftSessReE … (findSomeOptB Ls xs f)` (handles both pure and
oracle-query-bearing `f` such as `candK2EntryE` and `candK4InnerE`!). -/
theorem liftSessReE_findSomeOptB_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 {Γ : List (Ty (sSig))} {α β : Ty (sSig)}
 {P : Env Γ → Prop}
 (Ls : ℕ) (hLsFits : Fits w (Ls + 1))
 {xs : Expr (aSessOps) Γ (.list α)}
 {f : Expr (aSessOps) (α :: .opt β :: Γ) (.opt β)}
 {XElem : Env Γ → α.denote → Prop}
 {Qβ : Env Γ → β.denote → Prop}
 {Bxs Bf : ℕ}
 (hxs : SOKw A WD P (lReE hw0 xs) (fun ρ l => ∀ x ∈ l.take Ls, XElem ρ x) Bxs)
 (hf : SOKw A WD (fun ρ' => P (envTl (envTl ρ')) ∧ XElem (envTl (envTl ρ')) (envHd ρ')) (lReE hw0 f)
 (fun ρ' y => ∀ b, y = some b → Qβ (envTl (envTl ρ')) b) Bf) :
    SOKw A WD P (lReE hw0 (findSomeOptB Ls xs f))
      (fun ρ y => ∀ b, y = some b → Qβ ρ b) (Bxs + Ls * Bf) := by
  have hLs : Fits w Ls := Nat.lt_of_le_of_lt (Nat.le_succ Ls) hLsFits
  let stepE : Expr (aSessOps) (α :: .opt β :: Γ) (.opt β) := .caseOpt f .v1 (.some .v0)
  have hstep : SOKw A WD
      (fun ρ' : Env (α :: .opt β :: Γ) =>
        P (envTl (envTl ρ')) ∧ XElem (envTl (envTl ρ')) (envHd ρ') ∧
          (∀ b, envHd (envTl ρ') = some b → Qβ (envTl (envTl ρ')) b))
      (lReE hw0 stepE)
      (fun ρ' y => ∀ b, y = some b → Qβ (envTl (envTl ρ')) b) Bf := by
    have hf' : SOKw A WD
        (fun ρ' : Env (α :: .opt β :: Γ) =>
          P (envTl (envTl ρ')) ∧ XElem (envTl (envTl ρ')) (envHd ρ') ∧
            (∀ b, envHd (envTl ρ') = some b → Qβ (envTl (envTl ρ')) b))
        (lReE hw0 f)
        (fun ρ' y => ∀ b, y = some b → Qβ (envTl (envTl ρ')) b) Bf :=
      hf.conseq (fun _ hp => ⟨hp.1, hp.2.1⟩) (fun _ _ _ h => h) le_rfl
    have hn : SOKw A WD
        (fun ρ' : Env (α :: .opt β :: Γ) =>
          P (envTl (envTl ρ')) ∧ XElem (envTl (envTl ρ')) (envHd ρ') ∧
            (∀ b, envHd (envTl ρ') = some b → Qβ (envTl (envTl ρ')) b))
        (lReE hw0 (.v1 : Expr _ _ (.opt β)))
        (fun ρ' y => ∀ b, y = some b → Qβ (envTl (envTl ρ')) b) 0 := by
      rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 .v1 rfl]
      exact SessOK.ret A WD (fun _ _ _ => trivial)
        (fun ρ' hp' _ => by
          rcases ρ' with (_ | ⟨_, _ | ⟨acc, _⟩⟩)
          exact hp'.2.2)
        (fun _ _ _ => le_rfl)
    have hs : SOKw A WD
        (fun ρ'' : Env (β :: α :: .opt β :: Γ) =>
          (P (envTl (envTl (envTl ρ''))) ∧ XElem (envTl (envTl (envTl ρ''))) (envHd (envTl ρ'')) ∧
            (∀ b, envHd (envTl (envTl ρ'')) = some b → Qβ (envTl (envTl (envTl ρ''))) b)) ∧
            Qβ (envTl (envTl (envTl ρ''))) (envHd ρ''))
        (lReE hw0 (.some .v0 : Expr _ _ (.opt β)))
        (fun ρ'' y => ∀ b, y = some b → Qβ (envTl (envTl (envTl ρ''))) b) 0 := by
      rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 (.some .v0) rfl]
      exact SessOK.ret A WD (fun _ _ _ => trivial)
        (fun ρ'' hp'' _ b hb => by
          rcases ρ'' with (_ | ⟨vb, _⟩)
          injection hb with hb'
          subst hb'
          exact hp''.2)
        (fun _ _ _ => le_rfl)
    exact (liftSessReE_caseOpt_sessOK hf' hn hs).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
  by_cases hq : qFree (sTblL) (findSomeOptB Ls xs f) = true
  · have hqxs : qFree (sTblL) xs = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hq).1).1
    have hqst : qFree (sTblL) stepE = true := (Bool.and_eq_true_iff.mp hq).2
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 (findSomeOptB Ls xs f) hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 xs hqxs] at hxs
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 stepE hqst] at hstep
    refine SessOK.ret A WD (fun ρ hp hρ => ?_) (fun ρ hp hρ => ?_) (fun ρ hp hρ => ?_)
    · have hfxs := hxs.fits ρ hp hρ
      have hvxs := exprFitsW_val w (sEnc) xs ρ hρ hfxs
      have hpxs := hxs.post ρ hp hρ (xs.eval ρ) (pure_mem_gsupp_poly _)
      have hfold := foldrB_pure_ok (sEnc) WD.f Ls xs .none stepE ρ (fun x => ValFitsW w (sEnc) α x ∧ XElem ρ x)
        (fun _ acc => ValFitsW w (sEnc) (.opt β) acc ∧ (∀ b, acc = some b → Qβ ρ b))
        Bxs 0 Bf hLs
        ⟨hfxs, fun x hx => ⟨hvxs.2 x (List.mem_of_mem_take hx), hpxs x hx⟩, hxs.dyn ρ hp hρ⟩
        ⟨trivial, ⟨trivial, fun _ h => nomatch h⟩, le_rfl⟩
        (fun _ x acc _ hx hacc => by
          have hρ' : EnvFitsW w (sEnc) (.cons x (.cons acc ρ)) := ⟨hx.1, hacc.1, hρ⟩
          have hp' : P ρ ∧ XElem ρ x ∧ (∀ b, acc = some b → Qβ ρ b) := ⟨hp, hx.2, hacc.2⟩
          have hfs := hstep.fits (.cons x (.cons acc ρ)) hp' hρ'
          exact ⟨hfs, ⟨exprFitsW_val w (sEnc) stepE (.cons x (.cons acc ρ)) hρ' hfs,
             hstep.post (.cons x (.cons acc ρ)) hp' hρ' _ (pure_mem_gsupp_poly _)⟩,
            hstep.dyn (.cons x (.cons acc ρ)) hp' hρ'⟩)
      exact hfold.1
    · have hfxs := hxs.fits ρ hp hρ
      have hvxs := exprFitsW_val w (sEnc) xs ρ hρ hfxs
      have hpxs := hxs.post ρ hp hρ (xs.eval ρ) (pure_mem_gsupp_poly _)
      have hfold := foldrB_pure_ok (sEnc) WD.f Ls xs .none stepE ρ (fun x => ValFitsW w (sEnc) α x ∧ XElem ρ x)
        (fun _ acc => ValFitsW w (sEnc) (.opt β) acc ∧ (∀ b, acc = some b → Qβ ρ b))
        Bxs 0 Bf hLs
        ⟨hfxs, fun x hx => ⟨hvxs.2 x (List.mem_of_mem_take hx), hpxs x hx⟩, hxs.dyn ρ hp hρ⟩
        ⟨trivial, ⟨trivial, fun _ h => nomatch h⟩, le_rfl⟩
        (fun _ x acc _ hx hacc => by
          have hρ' : EnvFitsW w (sEnc) (.cons x (.cons acc ρ)) := ⟨hx.1, hacc.1, hρ⟩
          have hp' : P ρ ∧ XElem ρ x ∧ (∀ b, acc = some b → Qβ ρ b) := ⟨hp, hx.2, hacc.2⟩
          have hfs := hstep.fits (.cons x (.cons acc ρ)) hp' hρ'
          exact ⟨hfs, ⟨exprFitsW_val w (sEnc) stepE (.cons x (.cons acc ρ)) hρ' hfs,
             hstep.post (.cons x (.cons acc ρ)) hp' hρ' _ (pure_mem_gsupp_poly _)⟩,
            hstep.dyn (.cons x (.cons acc ρ)) hp' hρ'⟩)
      exact hfold.2.1.2
    · have hfxs := hxs.fits ρ hp hρ
      have hvxs := exprFitsW_val w (sEnc) xs ρ hρ hfxs
      have hpxs := hxs.post ρ hp hρ (xs.eval ρ) (pure_mem_gsupp_poly _)
      have hfold := foldrB_pure_ok (sEnc) WD.f Ls xs .none stepE ρ (fun x => ValFitsW w (sEnc) α x ∧ XElem ρ x)
        (fun _ acc => ValFitsW w (sEnc) (.opt β) acc ∧ (∀ b, acc = some b → Qβ ρ b))
        Bxs 0 Bf hLs
        ⟨hfxs, fun x hx => ⟨hvxs.2 x (List.mem_of_mem_take hx), hpxs x hx⟩, hxs.dyn ρ hp hρ⟩
        ⟨trivial, ⟨trivial, fun _ h => nomatch h⟩, le_rfl⟩
        (fun _ x acc _ hx hacc => by
          have hρ' : EnvFitsW w (sEnc) (.cons x (.cons acc ρ)) := ⟨hx.1, hacc.1, hρ⟩
          have hp' : P ρ ∧ XElem ρ x ∧ (∀ b, acc = some b → Qβ ρ b) := ⟨hp, hx.2, hacc.2⟩
          have hfs := hstep.fits (.cons x (.cons acc ρ)) hp' hρ'
          exact ⟨hfs, ⟨exprFitsW_val w (sEnc) stepE (.cons x (.cons acc ρ)) hρ' hfs,
             hstep.post (.cons x (.cons acc ρ)) hp' hρ' _ (pure_mem_gsupp_poly _)⟩,
            hstep.dyn (.cons x (.cons acc ρ)) hp' hρ'⟩)
      exact hfold.2.2.trans (by omega)
  · have hqf : qFree (sTblL)
        (.foldrB Ls xs .none stepE) = false :=
      Bool.eq_false_iff.mpr hq
    let ξ₃ : ∀ ⦃u⦄, Var Γ u → Var (.opt β :: .list α :: .list α :: Γ) u :=
      fun ⦃_⦄ v => .succ (.succ (.succ v))
    let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    let lst : Comp _ J0 (α :: .opt β :: Γ) (.opt β) :=
      liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret stepE)
    have hnsst : noSamp (J := J0) isSamplePt (lst.renameM (liftRen (liftRen ξ₃))) = true :=
      (noSamp_renameM_poly (J := J0) isSamplePt (liftRen (liftRen ξ₃)) lst).trans
        (noSamplePt_liftC W I (sTblL) (.ret stepE))
    have heq : lReE hw0 (findSomeOptB Ls xs f) = .bind (lReE hw0 xs)
          (.bind (.foldM Ls (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero))))) (.bind (.ret .none)
              (.foldM Ls (.var (.succ .zero)) (.var .zero) ((lReE hw0 stepE).renameM
                  (liftRen (liftRen ξ₃)))))) := by
      dsimp only [liftSessReE, liftSessReC]
      have h1 := dropSamplePtC_eq_poly (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (c₁ := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I)
          (.ret (findSomeOptB Ls xs f)))
        (c₂ := .bind (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sTblL) (ptStbl ℓ Pt W I) (.ret xs))
          (.bind (.foldM Ls (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero))))) (.bind (.ret .none)
              (.foldM Ls (.var (.succ .zero)) (.var .zero) (lst.renameM (liftRen (liftRen ξ₃)))))))
        (by
          dsimp only [findSomeOptB, liftC, liftE, guardQ, Comp.wk2, Comp.wk1, Comp.renameM, Expr.renameM]
          change (if qFree (sTblL) (.foldrB Ls xs .none stepE) = true then _ else _) = _
          rw [hqf]; rfl)
        (noSamplePt_liftC W I (sTblL) (.ret (findSomeOptB Ls xs f)))
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret xs),
           Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨rfl, hnsst⟩⟩⟩)
      rw [h1]
      dsimp only [dropSamplePtC, reSampC]
      congr 1; congr 1; congr 1; congr 1
      rw [dropSamplePtC_renameM_poly (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
            (liftRen (liftRen ξ₃)) lst
            (noSamplePt_liftC W I (sTblL) (.ret stepE)) hnsst,
          reSampC_renameM_poly]
    rw [heq]
    have hrev : SOKw A WD
        (fun ρ₁ : Env (.list α :: Γ) =>
          P (envTl ρ₁) ∧ ∀ x ∈ (envHd ρ₁).take Ls, XElem (envTl ρ₁) x)
        (.foldM Ls (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
        (fun ρ₁ rev => rev.length ≤ Ls ∧ ∀ x ∈ rev, XElem (envTl ρ₁) x) 0 :=
      (SessOK.foldM (enc := sEnc) (W := WD) (u := .list α) Ls (.var .zero) .nil
        (.ret (.cons (.var .zero) (.var (.succ .zero))))
        (fun ρ₁ x => XElem (envTl ρ₁) x)
        (fun ρ₁ j rev => rev.length = j ∧ ∀ x ∈ rev, XElem (envTl ρ₁) x)
        (Bl := 0) (Bz := 0) (Bf := 0) hLs
        (fun ρ₁ hp₁ _ => by
          rcases ρ₁ with (_ | ⟨l, ρ₀⟩)
          exact ⟨trivial, le_rfl, hp₁.2⟩)
        (fun _ _ _ => ⟨trivial, le_rfl, rfl, fun _ h => by cases h⟩)
        (fun j hjLs =>
          SessOK.ret A WD
            (fun ρf hpf _ => by
              rcases ρf with (_ | ⟨x, _ | ⟨rev, _ | ⟨l, ρ₀⟩⟩⟩)
              dsimp only [exprFitsW, Expr.eval, envHd, envTl] at hpf ⊢
              simp only [Env.get_cons_zero, Env.get_cons_succ] at hpf ⊢
              obtain ⟨_, _, hlenj, _⟩ := hpf
              exact ⟨trivial, trivial, lt_of_le_of_lt (by rw [hlenj]; exact Nat.succ_le_of_lt hjLs) hLs⟩)
            (fun ρf hpf _ => by
              rcases ρf with (_ | ⟨x, _ | ⟨rev, _ | ⟨l, ρ₀⟩⟩⟩)
              dsimp only [Expr.eval, envHd, envTl] at hpf ⊢
              simp only [Env.get_cons_zero, Env.get_cons_succ] at hpf ⊢
              obtain ⟨_, hxok, hlenj, hmem⟩ := hpf
              refine ⟨by rw [List.length_cons, hlenj], fun y hy => ?_⟩
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hxok
              · exact hmem y hy')
            (fun _ _ _ => le_rfl))).conseq
        (fun _ hp => hp)
        (fun ρ₁ rev _ ⟨hlen, hm⟩ => by
          rcases ρ₁ with (_ | ⟨l, _⟩)
          exact ⟨by rw [hlen]; exact Nat.min_le_left Ls _, hm⟩)
        (by omega)
    let P₂ : Env (.list α :: .list α :: Γ) → Prop := fun ρ₂ =>
      (P (envTl (envTl ρ₂)) ∧ ∀ x ∈ (envHd (envTl ρ₂)).take Ls, XElem (envTl (envTl ρ₂)) x) ∧
        ((envHd ρ₂).length ≤ Ls ∧ ∀ x ∈ envHd ρ₂, XElem (envTl (envTl ρ₂)) x)
    let P₃ : Env (.opt β :: .list α :: .list α :: Γ) → Prop := fun ρ₃ => P₂ (envTl ρ₃) ∧ envHd ρ₃ = none
    have hnone : SOKw A WD P₂ (.ret .none) (fun _ (z : Option β.denote) => z = none) 0 :=
      SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)
    have hstepRen : ∀ j < Ls, SOKw A WD
        (fun ρf : Env (α :: .opt β :: .opt β :: .list α :: .list α :: Γ) =>
          P₃ (envTl (envTl ρf)) ∧ XElem (envTl (envTl (envTl (envTl (envTl ρf))))) (envHd ρf) ∧
            (∀ b, envHd (envTl ρf) = some b → Qβ (envTl (envTl (envTl (envTl (envTl ρf))))) b))
        ((lReE hw0 stepE).renameM (liftRen (liftRen ξ₃)))
        (fun ρf y => ∀ b, y = some b → Qβ (envTl (envTl (envTl (envTl (envTl ρf))))) b) Bf := by
      intro _ _
      refine hstep.renameM (liftRen (liftRen ξ₃)) fun ρf hpf hρf => ?_
      rcases ρf with (_ | ⟨x, _ | ⟨acc, _ | ⟨z0, _ | ⟨rev, _ | ⟨l, ρ₀⟩⟩⟩⟩⟩)
      exact ⟨.cons x (.cons acc ρ₀), ⟨hpf.1.1.1.1, hpf.2.1, hpf.2.2⟩, ⟨hρf.1, hρf.2.1, hρf.2.2.2.2.2⟩,
        fun _ v => by rcases v with _ | (_ | _) <;> rfl,
        fun _ hy => hy⟩
    have hrun : SOKw A WD P₃ (.foldM Ls (.var (.succ .zero)) (.var .zero)
          ((lReE hw0 stepE).renameM (liftRen (liftRen ξ₃))))
        (fun ρ₃ y => ∀ b, y = some b → Qβ (envTl (envTl (envTl ρ₃))) b) (Ls * Bf) :=
      (SessOK.foldM (enc := sEnc) (W := WD) (u := .opt β) Ls (.var (.succ .zero)) (.var .zero)
        ((lReE hw0 stepE).renameM (liftRen (liftRen ξ₃)))
        (fun ρ₃ x => XElem (envTl (envTl (envTl ρ₃))) x)
        (fun ρ₃ _ acc => ∀ b, acc = some b → Qβ (envTl (envTl (envTl ρ₃))) b)
        (Bl := 0) (Bz := 0) (Bf := Bf) hLs
        (fun ρ₃ hp₃ _ => by
          rcases ρ₃ with (_ | ⟨z0, _ | ⟨rev, _ | ⟨l, ρ₀⟩⟩⟩)
          exact ⟨trivial, le_rfl, fun x hx => hp₃.1.2.2 x (List.mem_of_mem_take hx)⟩)
        (fun ρ₃ hp₃ _ => by
          rcases ρ₃ with (_ | ⟨z0, _ | ⟨rev, _ | ⟨l, ρ₀⟩⟩⟩)
          dsimp only [P₃, Expr.eval, envHd, envTl] at hp₃ ⊢
          simp only [Env.get_cons_zero] at hp₃ ⊢
          exact ⟨trivial, le_rfl, fun _ hb => by rw [hp₃.2] at hb; cases hb⟩)
        hstepRen) <~ (by omega)
    exact (SessOK.bind hxs (SessOK.bind hrev (SessOK.bind hnone hrun))).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

theorem exprFitsW_ite
 {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)} {t : Ty S}
 {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ}
 (hc : exprFitsW w enc c ρ)
 (ha : c.eval ρ = true → exprFitsW w enc a ρ)
 (hb : c.eval ρ = false → exprFitsW w enc b ρ) :
    exprFitsW w enc (.ite c a b) ρ := by
  refine ⟨hc, ?_⟩
  cases hce : c.eval ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hb hce
  · simp only [↓reduceIte]; exact ha hce

theorem exprWork_ite_le
 {wf : (o : O.Op) → (O.dom o).denote → ℕ} {Γ : List (Ty S)} {t : Ty S}
 {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} {Bc B : ℕ}
 (hc : exprWork wf c ρ ≤ Bc)
 (ha : exprWork wf a ρ ≤ B)
 (hb : exprWork wf b ρ ≤ B) :
    exprWork wf (.ite c a b) ρ ≤ Bc + B :=
  Nat.add_le_add hc (Nat.max_le.mpr ⟨ha, hb⟩)

theorem expr_ite_eval_cases {Γ : List (Ty S)} {t : Ty S}
 (c : Expr O Γ .bool) (a b : Expr O Γ t) (ρ : Env Γ) (P : t.denote → Prop)
 (ha : c.eval ρ = true → P (a.eval ρ))
 (hb : c.eval ρ = false → P (b.eval ρ)) :
    P ((Expr.ite c a b).eval ρ) := by
  simp only [Expr.eval]
  cases hce : c.eval ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hb hce
  · simp only [↓reduceIte]; exact ha hce

theorem exprFitsW_caseOpt
 {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)} {a b : Ty S}
 {e : Expr O Γ (.opt a)} {n : Expr O Γ b} {s : Expr O (a :: Γ) b} {ρ : Env Γ}
 (he : exprFitsW w enc e ρ)
 (hn : e.eval ρ = none → exprFitsW w enc n ρ)
 (hs : ∀ v, e.eval ρ = some v → exprFitsW w enc s (.cons v ρ)) :
    exprFitsW w enc (.caseOpt e n s) ρ := by
  refine ⟨he, ?_⟩
  cases h : e.eval ρ with
  | none => exact hn h
  | some v => exact hs v h

theorem exprWork_caseOpt_le
 {wf : (o : O.Op) → (O.dom o).denote → ℕ} {Γ : List (Ty S)} {a b : Ty S}
 {e : Expr O Γ (.opt a)} {n : Expr O Γ b} {s : Expr O (a :: Γ) b} {ρ : Env Γ} {Be B : ℕ}
 (he : exprWork wf e ρ ≤ Be)
 (hn : e.eval ρ = none → exprWork wf n ρ ≤ B)
 (hs : ∀ v, e.eval ρ = some v → exprWork wf s (.cons v ρ) ≤ B) :
    exprWork wf (.caseOpt e n s) ρ ≤ Be + B := by
  dsimp only [exprWork]
  cases h : e.eval ρ with
  | none => exact Nat.add_le_add he (hn h)
  | some v => exact Nat.add_le_add he (hs v h)

theorem expr_caseOpt_eval_cases {Γ : List (Ty S)} {a b : Ty S}
 (e : Expr O Γ (.opt a)) (n : Expr O Γ b) (s : Expr O (a :: Γ) b) (ρ : Env Γ)
 (P : b.denote → Prop)
 (hn : e.eval ρ = none → P (n.eval ρ))
 (hs : ∀ v, e.eval ρ = some v → P (s.eval (.cons v ρ))) :
    P ((Expr.caseOpt e n s).eval ρ) := by
  simp only [Expr.eval]
  cases h : e.eval ρ with
  | none => exact hn h
  | some v => exact hs v h

/-- Direct `exprFitsW ∧ eval ∧ exprWork` lemma for `pGet m p`
(`= .letE (.pair m p) (.ite (.snd .v0) (.snd (.fst .v0)) (.fst (.fst .v0)))`). -/
theorem pGet_pure_ok
 (enc : (b : S.Base) → S.den b → List Bool)
 (wf : (o : O.Op) → (O.dom o).denote → ℕ)
 {Γ : List (Ty S)} {t : Ty S}
 (m : Expr O Γ (.prod t t)) (p : Expr O Γ .bool)
 (ρ : Env Γ) {Bm Bp : ℕ}
 (hm : exprFitsW w enc m ρ ∧ exprWork wf m ρ ≤ Bm)
 (hp : exprFitsW w enc p ρ ∧ exprWork wf p ρ ≤ Bp) :
    exprFitsW w enc (pGet m p) ρ ∧ (pGet m p).eval ρ = (if p.eval ρ = true then (m.eval ρ).2 else (m.eval ρ).1) ∧
      exprWork wf (pGet m p) ρ ≤ Bm + Bp := by
  refine ⟨⟨⟨hm.1, hp.1⟩, exprFitsW_ite trivial (fun _ => trivial) (fun _ => trivial)⟩, ?_, ?_⟩
  · dsimp only [pGet, Expr.v0, Expr.eval]
    simp only [Env.get_cons_zero]
    rfl
  · dsimp only [pGet, Expr.v0, Expr.eval, exprWork]
    have hm2 := hm.2
    have hp2 := hp.2
    omega

theorem liftSessReC_bind_sessOK
 (hw : 0 < w)
 {A : AnsPred (reSampI (sBaseI) (sReFn hw))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw))}
 {Γ : List (Ty (sSig))} {a b : Ty (sSig)}
 {P : Env Γ → Prop} {R : Env Γ → a.denote → Prop} {Q : Env Γ → b.denote → Prop}
 {c : Comp (aSessOps) (withAtomicSmp I) Γ a}
 {k : Comp (aSessOps) (withAtomicSmp I) (a :: Γ) b}
 {B₁ B₂ B : ℕ}
 (hc : SOKw A WD P (lReC hw c) R B₁)
 (hk : SOKw A WD (fun ρ' => P (envTl ρ') ∧ R (envTl ρ') (envHd ρ')) (lReC hw k) (fun ρ' y => Q (envTl ρ') y) B₂)
 (hB : B₁ + B₂ ≤ B) :
    SOKw A WD P
      (lReC hw (.bind c k)) Q B := by
  rw [liftSessReC_bind]
  exact SessOK.conseq (SessOK.bind hc hk) (fun _ hp => hp) (fun _ _ _ h => h) hB

theorem liftSessReC_ite_qFree_sessOK
 (hw : 0 < w)
 {A : AnsPred (reSampI (sBaseI) (sReFn hw))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw))}
 {Γ : List (Ty (sSig))} {t : Ty (sSig)}
 {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
 {b : Expr (aSessOps) Γ .bool}
 {c d : Comp (aSessOps) (withAtomicSmp I) Γ t}
 {Bb Bt B : ℕ}
 (hq : qFree (sTblL) b = true)
 (hb : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc) b ρ ∧ exprWork WD.f b ρ ≤ Bb)
 (ht : SOKw A WD (fun ρ => P ρ ∧ b.eval ρ = true) (lReC hw c) Q Bt)
 (hf : SOKw A WD (fun ρ => P ρ ∧ b.eval ρ = false) (lReC hw d) Q Bt)
 (hB : Bb + Bt ≤ B) :
    SOKw A WD P
      (lReC hw (.ite b c d)) Q B := by
  rw [liftSessReC_ite_qFree C K Dh encPt encT decT lam I hw b c d hq]
  exact SessOK.conseq (SessOK.ite hb ht hf) (fun _ hp => hp) (fun _ _ _ h => h) hB

theorem liftSessReC_caseOpt_qFree_sessOK
 (hw : 0 < w)
 {A : AnsPred (reSampI (sBaseI) (sReFn hw))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw))}
 {Γ : List (Ty (sSig))} {a b : Ty (sSig)}
 {P : Env Γ → Prop} {Q : Env Γ → b.denote → Prop}
 (Qa : Env Γ → a.denote → Prop)
 {e : Expr (aSessOps) Γ (.opt a)}
 {n : Comp (aSessOps) (withAtomicSmp I) Γ b}
 {s : Comp (aSessOps) (withAtomicSmp I) (a :: Γ) b}
 {Be Bn B : ℕ}
 (hq : qFree (sTblL) e = true)
 (he : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc) e ρ ∧ exprWork WD.f e ρ ≤ Be ∧
 ∀ x, e.eval ρ = some x → Qa ρ x)
 (hn : SOKw A WD (fun ρ => P ρ ∧ e.eval ρ = none) (lReC hw n) Q Bn)
 (hs : SOKw A WD (fun ρ' => (P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ')) ∧ Qa (envTl ρ') (envHd ρ'))
 (lReC hw s)
 (fun ρ' y => Q (envTl ρ') y) Bn)
 (hB : Be + Bn ≤ B) :
    SOKw A WD P
      (lReC hw (.caseOpt e n s)) Q B := by
  rw [liftSessReC_caseOpt_qFree C K Dh encPt encT decT lam I hw e n s hq]
  refine SessOK.conseq
    (SessOK.caseOpt (Qa := fun ρ x => e.eval ρ = some x ∧ Qa ρ x)
      (fun ρ hp hρ => by
        obtain ⟨hf, hw, hqa⟩ := he ρ hp hρ
        exact ⟨hf, hw, fun x hx => ⟨hx, hqa x hx⟩⟩)
      hn
      (SessOK.conseq hs (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) (fun _ _ _ h => h) le_rfl))
    (fun _ hp => hp) (fun _ _ _ h => h) hB

theorem liftSessReC_caseSum_qFree_sessOK
 (hw : 0 < w)
 {A : AnsPred (reSampI (sBaseI) (sReFn hw))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw))}
 {Γ : List (Ty (sSig))} {a b t : Ty (sSig)}
 {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
 (Qa : Env Γ → a.denote → Prop)
 (Qb : Env Γ → b.denote → Prop)
 {e : Expr (aSessOps) Γ (.sum a b)}
 {l : Comp (aSessOps) (withAtomicSmp I) (a :: Γ) t}
 {r : Comp (aSessOps) (withAtomicSmp I) (b :: Γ) t}
 {Be Bbody B : ℕ}
 (hq : qFree (sTblL) e = true)
 (he : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc) e ρ ∧ exprWork WD.f e ρ ≤ Be ∧
 (∀ x, e.eval ρ = .inl x → Qa ρ x) ∧ (∀ y, e.eval ρ = .inr y → Qb ρ y))
 (hl : SOKw A WD (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (lReC hw l)
 (fun ρ' y => Q (envTl ρ') y) Bbody)
 (hr : SOKw A WD (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) (lReC hw r)
 (fun ρ' y => Q (envTl ρ') y) Bbody)
 (hB : Be + Bbody ≤ B) :
    SOKw A WD P
      (lReC hw (.caseSum e l r)) Q B := by
  rw [Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift.liftSessReC_caseSum_qFree
        C K Dh encPt encT decT lam I hw e l r hq]
  exact SessOK.conseq (SessOK.caseSum (Qa := Qa) (Qb := Qb) he hl hr) (fun _ hp => hp) (fun _ _ _ h => h) hB

theorem liftSessReC_ret_qFree_sessOK
 (hw : 0 < w)
 (A : AnsPred (reSampI (sBaseI) (sReFn hw)))
 (WD : SiteD (aSessOps) (reSampI (sBaseI) (sReFn hw)))
 {Γ : List (Ty (sSig))} {t : Ty (sSig)}
 {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
 {e : Expr (aSessOps) Γ t} {B : ℕ}
 (hq : qFree (sTblL) e = true)
 (hfits : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc) e ρ)
 (hpost : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → Q ρ (e.eval ρ))
 (hwk : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → exprWork WD.f e ρ ≤ B) :
    SOKw A WD P
      (lReC hw (.ret e)) Q B := by
  change SOKw A WD P (lReE hw e) Q B
  rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw e hq]
  exact SessOK.ret A WD hfits hpost hwk

theorem liftSessReC_iter_qFree_sessOK
 (hw : 0 < w)
 {A : AnsPred (reSampI (sBaseI) (sReFn hw))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw))}
 {Γ : List (Ty (sSig))} {a : Ty (sSig)}
 {P : Env Γ → Prop}
 (Inv : Env Γ → ℕ → a.denote → Prop)
 {n : ℕ}
 {init : Expr (aSessOps) Γ a}
 {body : Comp (aSessOps) (withAtomicSmp I) (a :: Γ) a}
 {Bi Bb B : ℕ}
 (hn : Fits w n)
 (hq : qFree (sTblL) init = true)
 (hinit : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 exprFitsW w (sEnc) init ρ ∧ Inv ρ 0 (init.eval ρ) ∧ exprWork WD.f init ρ ≤ Bi)
 (hstep : ∀ i, i < n → SOKw A WD (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') i (envHd ρ')) (lReC hw body)
 (fun ρ' y => Inv (envTl ρ') (i + 1) y) Bb)
 (hB : Bi + n * Bb ≤ B) :
    SOKw A WD P (lReC hw (.iter n init body))
      (fun ρ y => Inv ρ n y) B := by
  rw [liftSessReC_iter_qFree C K Dh encPt encT decT lam I hw n init body hq]
  exact SessOK.conseq
    (SessOK.iter n init _ Inv hn (fun ρ hp hρ =>
        let h0 := hinit ρ hp hρ
        ⟨h0.1, h0.2.2, h0.2.1⟩)
      hstep)
    (fun _ hp => hp) (fun _ _ _ h => h) hB

end AutoVars

end PureAndFoldrCombinators

/-! ## §3. `ChainWF`, `spqrSendAtomicC_sessOK`, & `mkPub*AtomicC_sessOK` -/

abbrev EU8 {ℓ : ℕ} : Ty (e2eSig ℓ) := Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.U8
abbrev EU32 {ℓ : ℕ} : Ty (e2eSig ℓ) := Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.U32
abbrev EU64 {ℓ : ℕ} : Ty (e2eSig ℓ) := Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.U64
abbrev EBV256 {ℓ : ℕ} : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV256
abbrev EBV512 {ℓ : ℕ} : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV512
abbrev EB {ℓ : ℕ} (bw : ℕ+) : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.B bw
abbrev EVnT {ℓ : ℕ} : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrVnT
abbrev EPrevEntryT {ℓ : ℕ} : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrPrevEntryT
abbrev EDirT {ℓ : ℕ} : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrDirT
abbrev ELinkT {ℓ : ℕ} : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrEpochLinkT
abbrev EChainT {ℓ : ℕ} : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrChainT
abbrev EPartsT {ℓ : ℕ} : Ty (e2eSig ℓ) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrStatePartsT


local macro "scalar_io" : tactic =>
  `(tactic| (simp only [atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
    Ops.ioW, U8, U32, U64, BV256, B, PB, PK, Ty.io, atomicSig, AtomicSort.io]; norm_num))

local macro "scalar_cost" : tactic =>
  `(tactic| (simp only [atomicPureOps, AtomicPureOp.cost]; norm_num))


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto}
  {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "csE2eOps" => e2eOps ℓ zeroPqxdhPrims C K_ml decT encT
local notation "sSig" => atomicSig ℓ Pt

private theorem hlcBind
 {Δ a b} (c : Comp (csE2eOps) (emptyE2EIface (withAtomicSmp I)) Δ a)
 (k : Comp _ _ (a :: Δ) b) :
    liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.bind c k) = .bind (liftCompEmpty c) (liftCompEmpty k) := rfl

private theorem hlcRet
 {Δ a} (x : Expr (csE2eOps) Δ a) :
    liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I' := withAtomicSmp I) (.ret x) = .ret (liftExpr x) := rfl

private theorem hlcIte
 {Δ a} (b : Expr (csE2eOps) Δ .bool)
 (t f : Comp _ (emptyE2EIface (withAtomicSmp I)) Δ a) :
    liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.ite b t f) =
      .ite (liftExpr b) (liftCompEmpty t) (liftCompEmpty f) := rfl

private theorem hlcOpt
 {Δ a b} (x : Expr (csE2eOps) Δ (.opt a))
 (n : Comp _ (emptyE2EIface (withAtomicSmp I)) Δ b) (s : Comp _ _ (a :: Δ) b) :
    liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.caseOpt x n s) =
      .caseOpt (liftExpr x) (liftCompEmpty n) (liftCompEmpty s) := rfl

end AutoVars

section SpqrSendAndMkPub


/-- Concrete shape of `spqrVnT`: `(authKey ≤ 64B, (dir, (minVer, opt (maxJump, maxOoo))))`. -/
@[expose] def spqrVnConstShp {ℓ : ℕ} {Pt : Type} : Shp (spqrVnT (ℓ := ℓ) (Pt := Pt)) :=
  ((2, 577), ((1, 32), ((1, 32), ((1, 32), (1, 32)))))

/-- Pre-resolution SPQR chain invariant (`ch` from `spqrStateSplit` or `.spqrChainFromVn`):
`ValFitsW w`, serialized `layEnc` bit-length `≤ 2 ^ 23`, and `ch.io ≤ 34000000`. -/
@[expose] def PreChainWF (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (spqrChainT (ℓ := ℓ) (Pt := Pt)) ch ∧
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (spqrChainT (ℓ := ℓ) (Pt := Pt)) (noTbl_of_check _ rfl)) ch).length ≤ 2 ^ 23 ∧
    (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch ≤ 34000000

/-- Post-`addEpoch` / post-`sendKey` / post-`recvKey` SPQR chain invariant:
`ValFitsW w` and `ch.io ≤ 70000000` (giving `opFitsK * w * (ioW .spqrStateJoin + 1) < 2 ^ 64`). -/
@[expose] def PostChainWF (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (spqrChainT (ℓ := ℓ) (Pt := Pt)) ch ∧
    (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch ≤ 70000000


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {S : Sig}

local notation "sBaseIM" => sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOpsM" => atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam
local notation "csLiftE" => liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "csE2eOps" => e2eOps ℓ zeroPqxdhPrims C K_ml decT encT
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem layEnc_sLayPt_opt_none
 {t : Ty (sSig)} (h : (Ty.opt t).NoTbl) :
    layEnc (sEnc) (sLayPt ℓ Pt (.opt t) h) none = [false] := by
  dsimp only [sLayPt]; simp only [layEnc]

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem layEnc_sLayPt_opt_some
 {t : Ty (sSig)} (h : (Ty.opt t).NoTbl) (ht : t.NoTbl) (x : t.denote) :
    layEnc (sEnc) (sLayPt ℓ Pt (.opt t) h) (some x) =
      true :: layEnc (sEnc) (sLayPt ℓ Pt t ht) x := by
  dsimp only [sLayPt]; simp only [layEnc]

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem layEnc_sLayPt_prod
 {t u : Ty (sSig)} (h : (Ty.prod t u).NoTbl) (ht : t.NoTbl) (hu : u.NoTbl)
 (x : t.denote) (y : u.denote) :
    layEnc (sEnc) (sLayPt ℓ Pt (.prod t u) h) (x, y) =
      layEnc (sEnc) (sLayPt ℓ Pt t ht) x ++
        layEnc (sEnc) (sLayPt ℓ Pt u hu) y := by
  dsimp only [sLayPt]; simp only [layEnc]

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem layEnc_sLayPt_list_cons
 {t : Ty (sSig)} (h : (Ty.list t).NoTbl) (ht : t.NoTbl)
 (x : t.denote) (xs : List t.denote) :
    layEnc (sEnc) (sLayPt ℓ Pt (.list t) h) (x :: xs) =
      true :: (layEnc (sEnc) (sLayPt ℓ Pt t ht) x ++
        layEnc (sEnc) (sLayPt ℓ Pt (.list t) h) xs) := by
  dsimp only [sLayPt]; simp only [layEnc, layEncList]

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem layEnc_sLayPt_base
 {b : AtomicSort} (h : (Ty.base (S := sSig) b).NoTbl) (x : (sSig).den b) :
    layEnc (sEnc) (sLayPt ℓ Pt (.base b) h) x = sEnc b x := by
  dsimp only [sLayPt]; simp only [layEnc]

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem layEnc_sLayPt_bool
 (h : (Ty.bool (S := sSig)).NoTbl) (b : Bool) :
    layEnc (sEnc) (sLayPt ℓ Pt .bool h) b = [b] := by
  dsimp only [sLayPt]; simp only [layEnc]

private theorem ty_io_opt_none (t : Ty S) : (Ty.opt t).io none = 1 := by simp only [Ty.io]

private theorem ty_io_opt_some (t : Ty S) (x : t.denote) : (Ty.opt t).io (some x) = 1 + t.io x := by
  simp only [Ty.io]

private theorem ty_io_prod (t u : Ty S) (x : t.denote) (y : u.denote) :
    (Ty.prod t u).io (x, y) = 1 + t.io x + u.io y := by
  simp only [Ty.io]

private theorem ty_io_list (t : Ty S) (xs : List t.denote) : (Ty.list t).io xs = 1 + (xs.map t.io).sum := by
  simp only [Ty.io]

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem ty_io_bytes (bw : ℕ+) (bs : Bytes) :
    (B (ℓ := ℓ) (Pt := Pt) bw).io bs = (bs.length + 31) / 32 + 1 := by
  simp only [B, Ty.io, atomicSig, AtomicSort.io]

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem ty_io_u32 (x : BitVec 32) : (U32 (ℓ := ℓ) (Pt := Pt)).io x = 1 := by
  simp only [U32, Ty.io, atomicSig, AtomicSort.io]

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem ty_io_u64 (x : BitVec 64) : (U64 (ℓ := ℓ) (Pt := Pt)).io x = 1 := by
  simp only [U64, Ty.io, atomicSig, AtomicSort.io]

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem ty_io_bv256 (x : BitVec 256) : (BV256 (ℓ := ℓ) (Pt := Pt)).io x = 1 := by
  simp only [BV256, Ty.io, atomicSig, AtomicSort.io]

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem list_sum_io_le_layEnc_prev : ∀ es : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote,
      (es.map (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io).sum ≤
        (layEnc (sEnc) (sLayPt ℓ Pt (.list spqrPrevEntryT) (noTbl_of_check _ rfl)) es).length
  | [] => Nat.zero_le _
  | (idx, kv) :: tl => by
      have ih := list_sum_io_le_layEnc_prev tl
      have hidx : (sEnc .u32 idx).length = 32 := encode_bv_length idx
      have hkv : (sEnc .bv256 kv).length = 256 := encode_bv_length kv
      have hio : (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io (idx, kv) = 3 := by
        change (Ty.prod U32 BV256).io (idx, kv) = 3
        rw [ty_io_prod, ty_io_u32, ty_io_bv256]
      rw [layEnc_sLayPt_list_cons _ (noTbl_of_check _ rfl),
        layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
        layEnc_sLayPt_base, layEnc_sLayPt_base, List.map_cons, List.sum_cons, hio]
      simp only [List.length_cons, List.length_append, hidx, hkv]
      omega

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem dir_io_le_layEnc
 (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d ≤
      2 * (layEnc (sEnc) (sLayPt ℓ Pt spqrDirT (noTbl_of_check _ rfl)) d).length + 8 := by
  rcases d with ⟨ctr, next, entries, tail⟩
  have hent := list_sum_io_le_layEnc_prev (ℓ := ℓ) (Pt := Pt) entries
  have hn : (sEnc (.bytes 32) next).length = 9 * next.length + 1 := aEnc_bytes_length ℓ Pt 32 next
  have ht : (sEnc (.bytes 35) tail).length = 9 * tail.length + 1 := aEnc_bytes_length ℓ Pt 35 tail
  have hctr : (sEnc .u32 ctr).length = 32 := encode_bv_length ctr
  change (Ty.prod U32 (.prod (B 32) (.prod (.list spqrPrevEntryT) (B 35)))).io (ctr, next, entries, tail) ≤ _
  rw [ty_io_prod, ty_io_u32, ty_io_prod, ty_io_bytes, ty_io_prod, ty_io_list, ty_io_bytes]
  rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
    layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
    layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
    layEnc_sLayPt_base, layEnc_sLayPt_base, layEnc_sLayPt_base]
  simp only [List.length_append, hctr, hn, ht]
  omega

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem opt_dir_io_le_layEnc
 (d? : Option (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io d? ≤
      2 * (layEnc (sEnc) (sLayPt ℓ Pt (.opt spqrDirT) (noTbl_of_check _ rfl)) d?).length + 8 := by
  cases d? with
  | none =>
      rw [ty_io_opt_none, layEnc_sLayPt_opt_none]
      simp
  | some d =>
      have hd := dir_io_le_layEnc (ℓ := ℓ) (Pt := Pt) d
      rw [ty_io_opt_some, layEnc_sLayPt_opt_some _ (noTbl_of_check _ rfl), List.length_cons]
      omega

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem link_io_le_layEnc
 (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) :
    (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io lk ≤
      4 * (layEnc (sEnc) (sLayPt ℓ Pt spqrEpochLinkT (noTbl_of_check _ rfl)) lk).length := by
  rcases lk with ⟨s?, r?⟩
  have hs := opt_dir_io_le_layEnc (ℓ := ℓ) (Pt := Pt) s?
  have hr := opt_dir_io_le_layEnc (ℓ := ℓ) (Pt := Pt) r?
  have hs35 : ∀ d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote,
      35 ≤ (layEnc (sEnc) (sLayPt ℓ Pt (.opt spqrDirT) (noTbl_of_check _ rfl)) (some d)).length := by
    rintro ⟨ctr, next, entries, tail⟩
    have hctr : (sEnc .u32 ctr).length = 32 := encode_bv_length ctr
    have hn : (sEnc (.bytes 32) next).length = 9 * next.length + 1 := aEnc_bytes_length ℓ Pt 32 next
    have ht : (sEnc (.bytes 35) tail).length = 9 * tail.length + 1 := aEnc_bytes_length ℓ Pt 35 tail
    rw [layEnc_sLayPt_opt_some _ (noTbl_of_check _ rfl),
      layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
      layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
      layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
      layEnc_sLayPt_base, layEnc_sLayPt_base, layEnc_sLayPt_base]
    simp only [List.length_cons, List.length_append, hctr, hn, ht]
    omega
  change (Ty.prod (.opt spqrDirT) (.opt spqrDirT)).io (s?, r?) ≤ _
  rw [ty_io_prod, layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl), List.length_append]
  cases s? with
  | none =>
      rw [ty_io_opt_none, layEnc_sLayPt_opt_none, List.length_singleton]
      cases r? with
      | none =>
          rw [ty_io_opt_none, layEnc_sLayPt_opt_none, List.length_singleton]
          omega
      | some dr =>
          have h35 := hs35 dr
          omega
  | some ds =>
      cases r? with
      | none =>
          rw [ty_io_opt_none, layEnc_sLayPt_opt_none, List.length_singleton]
          have h35 := hs35 ds
          omega
      | some dr =>
          have h1 := hs35 ds
          have h2 := hs35 dr
          omega

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem links_sum_io_le_layEnc : ∀ lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote,
      (lks.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum ≤
        4 * (layEnc (sEnc) (sLayPt ℓ Pt (.list spqrEpochLinkT) (noTbl_of_check _ rfl)) lks).length
  | [] => Nat.zero_le _
  | lk :: tl => by
      have hlk := link_io_le_layEnc (ℓ := ℓ) (Pt := Pt) lk
      have ih := links_sum_io_le_layEnc tl
      rw [layEnc_sLayPt_list_cons _ (noTbl_of_check _ rfl),
        List.map_cons, List.sum_cons, List.length_cons, List.length_append]
      omega

omit [DecidableEq Pt] [SampleableType Pt] in
theorem chain_io_le_of_layEnc
 (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote)
 (hlay : (layEnc (sEnc) (sLayPt ℓ Pt spqrChainT (noTbl_of_check _ rfl)) ch).length ≤ 2 ^ 23) :
    (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch ≤ 34000000 := by
  rcases ch with ⟨dir, curEp, lks, nextRoot, sendEp, params?⟩
  have hlks := links_sum_io_le_layEnc (ℓ := ℓ) (Pt := Pt) lks
  have hnr : (sEnc (.bytes 32) nextRoot).length = 9 * nextRoot.length + 1 := aEnc_bytes_length ℓ Pt 32 nextRoot
  have hd32 : (sEnc .u32 dir).length = 32 := encode_bv_length dir
  have hc64 : (sEnc .u64 curEp).length = 64 := encode_bv_length curEp
  have hs64 : (sEnc .u64 sendEp).length = 64 := encode_bv_length sendEp
  have hparams : (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io params? ≤ 4 := by
    cases params? with
    | none => rw [ty_io_opt_none]; omega
    | some p =>
        rcases p with ⟨mj, mo⟩
        change (Ty.opt (.prod U32 U32)).io (some (mj, mo)) ≤ 4
        rw [ty_io_opt_some, ty_io_prod, ty_io_u32, ty_io_u32]
  rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
    layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
    layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
    layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
    layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
    layEnc_sLayPt_base, layEnc_sLayPt_base, layEnc_sLayPt_base, layEnc_sLayPt_base] at hlay
  simp only [List.length_append, hd32, hc64, hs64, hnr] at hlay
  change (Ty.prod U32 (.prod U64 (.prod (.list spqrEpochLinkT) (.prod (B 32) (.prod U64 (.opt spqrParamsT)))))).io
      (dir, curEp, lks, nextRoot, sendEp, params?) ≤ 34000000
  rw [ty_io_prod, ty_io_u32, ty_io_prod, ty_io_u64, ty_io_prod, ty_io_list,
    ty_io_prod, ty_io_bytes, ty_io_prod, ty_io_u64]
  have h8388608 : 4 * (2 ^ 23 : ℕ) + 200 ≤ 34000000 := by norm_num
  omega

omit [DecidableEq Pt] [SampleableType Pt] in
theorem preChainWF_of_layEnc
 (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote)
 (hlay : (layEnc (sEnc) (sLayPt ℓ Pt spqrChainT (noTbl_of_check _ rfl)) ch).length ≤ 2 ^ 23) :
    PreChainWF ℓ w Pt ch := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hcap : Fits w (2 ^ 23) := lt_of_lt_of_le (by norm_num : 2 ^ 23 < 2 ^ 64) h2pow
  have hcaps := caps_primAnsShp hw64 hℓ hcap (Nat.two_pow_pos w) (spqrChainT (ℓ := ℓ) (Pt := Pt))
  have hnl : NatLeavesLt 1 (spqrChainT (ℓ := ℓ) (Pt := Pt)) ch :=
    natLeavesLt_of_layNoNatTag 1 (sLay ℓ Pt spqrChainT (noTbl_of_check _ rfl)) rfl ch
  have hsat := sat_primAnsShp_of_layEnc hPt768 spqrChainT rfl ch hlay hnl
  exact ⟨valFitsW_of_sat (sEnc) w spqrChainT _ ch hcaps hsat, hlay, chain_io_le_of_layEnc ch hlay⟩

omit [DecidableEq Pt] [SampleableType Pt] in
theorem preChainWF_of_splitShp
 (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote)
 (hsat : Sat (sEnc) (spqrChainT (ℓ := ℓ) (Pt := Pt)) (spqrStatePartsConstShp (ℓ := ℓ) (Pt := Pt)).2.2 ch) :
    PreChainWF ℓ w Pt ch := by
  have hlay := layEnc_len_le_tyDomBits spqrChainT (noTbl_of_check _ rfl)
    (spqrStatePartsConstShp (ℓ := ℓ) (Pt := Pt)).2.2 ch hsat
  have htb : tyDomBits (spqrChainT (ℓ := ℓ) (Pt := Pt))
      (spqrStatePartsConstShp (ℓ := ℓ) (Pt := Pt)).2.2 ≤ 2 ^ 23 := by
    dsimp only [spqrStatePartsConstShp, spqrChainT, spqrEpochLinkT, spqrDirT, spqrPrevEntryT,
      spqrParamsT, U32, U64, BV256, B, tyDomBits]
    norm_num
  exact preChainWF_of_layEnc hw64 hℓ hPt ch (hlay.trans htb)

private theorem list_sum_drop_le {α : Type} (g : α → ℕ) :
    ∀ (n : ℕ) (xs : List α), ((xs.drop n).map g).sum ≤ (xs.map g).sum
  | 0, _ => le_rfl
  | _ + 1, [] => le_rfl
  | n + 1, x :: xs =>
      (list_sum_drop_le g n xs).trans (Nat.le_add_left _ (g x))

private theorem list_sum_set_le {α : Type} (g : α → ℕ) : ∀ (xs : List α) (i : ℕ) (v : α),
      ((xs.set i v).map g).sum ≤ (xs.map g).sum + g v
  | [], _, _ => Nat.zero_le _
  | x :: xs, 0, v => by
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
  | x :: xs, i + 1, v => by
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      have ih := list_sum_set_le g xs i v
      omega

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem clearLinkSendNext_io_le
 (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) :
    (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (clearLinkSendNext (ℓ := ℓ) lk) ≤
      (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io lk := by
  rcases lk with ⟨s?, r?⟩
  cases s? with
  | none => exact le_rfl
  | some d =>
      rcases d with ⟨ctr, next, entries, tail⟩
      dsimp only [clearLinkSendNext, Option.map, spqrEpochLinkT, spqrDirT, U32, B]
      simp only [Ty.io, atomicSig, AtomicSort.io, List.length_nil]
      omega

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem clearSendPrefixV_sum_io_le : ∀ (n : ℕ) (lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote),
      ((clearSendPrefixV (ℓ := ℓ) n lks).map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum ≤
        (lks.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum
  | 0, _ => le_rfl
  | _ + 1, [] => le_rfl
  | n + 1, lk :: lks =>
      Nat.add_le_add (clearLinkSendNext_io_le lk) (clearSendPrefixV_sum_io_le n lks)

/-- Direct `exprFitsW ∧ eval ∧ exprWork = 0` for `liftExpr (listDropExpr K n l)` (`K < 2 ^ 64`). -/
theorem lift_listDropExpr_ok
 (hw64 : 64 ≤ w)
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (e2eSig ℓ))}
 {t : Ty (e2eSig ℓ)}
 (K : ℕ) (hK64 : K < 2 ^ 64)
 (n : Expr ((csE2eOps)) Γ .nat)
 (l : Expr ((csE2eOps)) Γ (.list t))
 (ρ : Env (liftCtx (Pt := Pt) Γ)) (hρ : EnvFitsW w (sEnc) ρ)
 {Bn Bl : ℕ}
 (hn : exprFitsW w (sEnc) ((csLiftE) n) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) n) ρ ≤ Bn)
 (hl : exprFitsW w (sEnc) ((csLiftE) l) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) l) ρ ≤ Bl) :
    let e := (csLiftE) (listDropExpr K n l)
    let lA := (csLiftE) l
    let nA := (csLiftE) n
    exprFitsW w (sEnc) e ρ ∧ (∀ x ∈ e.eval ρ, x ∈ (lA.eval ρ).take K) ∧
      (e.eval ρ).length ≤ ((lA.eval ρ).take K).length ∧
      ((lA.eval ρ).length ≤ K → e.eval ρ = (lA.eval ρ).drop (nA.eval ρ)) ∧
      exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bn + Bl := by
  intro e lA nA
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have hK : Fits w K := lt_of_lt_of_le hK64 h2pow
  have h1 : Fits w 1 := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64) h2pow
  have hvn := exprFitsW_val w (sEnc) nA ρ hρ hn.1
  have hvl := exprFitsW_val w (sEnc) lA ρ hρ hl.1
  let ρ1 : Env (.prod .nat (.list (liftTy t)) :: liftCtx Γ) := .cons (nA.eval ρ, lA.eval ρ) ρ
  let fb : Expr ((aSessOpsM))
      (liftTy t :: .prod .nat (.list (liftTy t)) :: .prod .nat (.list (liftTy t)) :: liftCtx Γ)
      (.prod .nat (.list (liftTy t))) :=
    .letE (.sub (.fst (.var (.succ .zero))) (.nat 1))
      (.pair (.var .zero) (.ite (.not (.lt (.var .zero) (.fst (.var (.succ (.succ (.succ .zero)))))))
          (.cons (.var (.succ .zero)) (.snd (.var (.succ (.succ .zero)))))
          (.snd (.var (.succ (.succ .zero))))))
  have hfold := foldrB_pure_ok (sEnc) ((WD16 (by omega) qc)).f
    K (.snd (.var .zero)) (.pair (.len (.take (.nat K) (.snd (.var .zero)))) .nil) fb ρ1
    (fun x => x ∈ (lA.eval ρ).take K) (fun j acc => acc.2.length ≤ j ∧ ∀ y ∈ acc.2, y ∈ (lA.eval ρ).take K)
    0 0 0 hK
    ⟨trivial, fun x hx => hx, le_rfl⟩
    ⟨⟨⟨hK, trivial⟩, trivial⟩, ⟨Nat.zero_le _, fun _ h => nomatch h⟩, le_rfl⟩
    (fun j x acc hj hx hacc => by
      have hjK : j < K := lt_of_lt_of_le hj (List.length_take_le K (lA.eval ρ))
      have hclen : Fits w (acc.2.length + 1) :=
        lt_of_le_of_lt (Nat.succ_le_succ hacc.1) (lt_of_le_of_lt (Nat.succ_le_of_lt hjK) hK)
      refine ⟨⟨⟨trivial, h1⟩, trivial, ?_⟩, ?_, le_rfl⟩
      · exact exprFitsW_ite ⟨trivial, trivial⟩
          (fun _ => ⟨trivial, trivial, hclen⟩)
          (fun _ => trivial)
      · by_cases hcond : acc.1 - 1 < nA.eval ρ
        · simp only [fb, ρ1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hcond,
            decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hacc.1.trans (Nat.le_succ j), hacc.2⟩
        · simp only [fb, ρ1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hcond,
            decide_false, Bool.not_false, ↓reduceIte]
          refine ⟨Nat.succ_le_succ hacc.1, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hx
          · exact hacc.2 y hy')
  refine ⟨⟨⟨hn.1, hl.1⟩, hfold.1⟩, hfold.2.1.2, hfold.2.1.1, ?_, ?_⟩
  · intro hlenK
    let nv : ℕ := nA.eval ρ
    dsimp only [e, listDropExpr, liftExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar]
    simp only [Env.get_cons_zero, Env.get_cons_succ]
    change (((lA.eval ρ).take K).foldr
      (fun x (acc : ℕ × List (liftTy (Pt := Pt) t).denote) =>
        (acc.1 - 1, if (!decide (acc.1 - 1 < nv)) = true then x :: acc.2 else acc.2))
      (((lA.eval ρ).take K).length, [])).2 = (lA.eval ρ).drop nv
    rw [List.take_of_length_le hlenK]
    have haux : ∀ (ys : List (liftTy (Pt := Pt) t).denote) (off : ℕ),
        ys.foldr (fun x (acc : ℕ × List (liftTy (Pt := Pt) t).denote) =>
          (acc.1 - 1, if (!decide (acc.1 - 1 < nv)) = true then x :: acc.2 else acc.2))
          (off + ys.length, []) =
          (off, ys.drop (nv - off)) := by
      intro ys; induction ys with
      | nil => intro off; simp
      | cons y rest ih =>
          intro off
          have hlen : off + (y :: rest).length = (off + 1) + rest.length := by simp only [List.length_cons]; omega
          rw [List.foldr_cons, hlen, ih (off + 1)]
          simp only [Nat.add_sub_cancel]
          by_cases hle : nv ≤ off
          · have h0 : nv - off = 0 := Nat.sub_eq_zero_of_le hle
            have h0' : nv - (off + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
            have hltf : decide (off < nv) = false := decide_eq_false (by omega)
            simp [hltf, h0, h0']
          · have hgt : nv - off = (nv - (off + 1)) + 1 := by omega
            have hltt : decide (off < nv) = true := decide_eq_true (by omega)
            simp [hltt, hgt]
    have h0 := haux (lA.eval ρ) 0
    rw [Nat.zero_add, Nat.sub_zero] at h0
    exact congrArg Prod.snd h0
  · change (exprWork ((WD16 (by omega) qc)).f nA ρ + exprWork ((WD16 (by omega) qc)).f lA ρ) +
      exprWork ((WD16 (by omega) qc)).f
        (.foldrB K (.snd (.var .zero)) (.pair (.len (.take (.nat K) (.snd (.var .zero)))) .nil) fb)
        ρ1 ≤ Bn + Bl
    have hw0 := hfold.2.2
    have hn2 := hn.2
    have hl2 := hl.2
    dsimp only [nA, lA]
    omega

/-- Direct `exprFitsW ∧ mem ∧ exprWork` for `liftExpr (listGetExpr K idx l)` (`K < 2 ^ 64`). -/
theorem lift_listGetExpr_ok
 (hw64 : 64 ≤ w)
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (e2eSig ℓ))}
 {t : Ty (e2eSig ℓ)}
 (K : ℕ) (hK64 : K < 2 ^ 64)
 (idx : Expr ((csE2eOps)) Γ .nat)
 (l : Expr ((csE2eOps)) Γ (.list t))
 (ρ : Env (liftCtx (Pt := Pt) Γ))
 {Bi Bl : ℕ}
 (hi : exprFitsW w (sEnc) ((csLiftE) idx) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) idx) ρ ≤ Bi)
 (hl : exprFitsW w (sEnc) ((csLiftE) l) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) l) ρ ≤ Bl) :
    let e := (csLiftE) (listGetExpr K idx l)
    let lA := (csLiftE) l
    exprFitsW w (sEnc) e ρ ∧ (∀ v, e.eval ρ = some v → v ∈ (lA.eval ρ).take K) ∧
      exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bi + Bl := by
  intro e lA
  let idxA := (csLiftE) idx
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have hK : Fits w K := lt_of_lt_of_le hK64 h2pow
  have h1 : Fits w 1 := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64) h2pow
  let ρ1 : Env (.prod .nat (.list (liftTy t)) :: liftCtx Γ) := .cons (idxA.eval ρ, lA.eval ρ) ρ
  let fb : Expr ((aSessOpsM))
      (liftTy t :: .prod .nat (.opt (liftTy t)) :: .prod .nat (.list (liftTy t)) :: liftCtx Γ)
      (.prod .nat (.opt (liftTy t))) :=
    .letE (.sub (.fst (.var (.succ .zero))) (.nat 1))
      (.pair (.var .zero) (.ite (.eqN (.var .zero) (.fst (.var (.succ (.succ (.succ .zero))))))
          (.some (.var (.succ .zero)))
          (.snd (.var (.succ (.succ .zero))))))
  have hfold := foldrB_pure_ok (sEnc) ((WD16 (by omega) qc)).f
    K (.snd (.var .zero)) (.pair (.len (.take (.nat K) (.snd (.var .zero)))) .none) fb ρ1
    (fun x => x ∈ (lA.eval ρ).take K) (fun _ acc => ∀ v, acc.2 = some v → v ∈ (lA.eval ρ).take K) 0 0 0 hK
    ⟨trivial, fun x hx => hx, le_rfl⟩
    (And.intro ⟨⟨hK, trivial⟩, trivial⟩ (And.intro (fun _ h => nomatch h) le_rfl)) (fun _ x acc _ hx hacc => by
      refine ⟨⟨⟨trivial, h1⟩, trivial, ?_⟩, ?_, le_rfl⟩
      · exact exprFitsW_ite ⟨trivial, trivial⟩ (fun _ => trivial) (fun _ => trivial)
      · by_cases hcond : acc.1 - 1 = idxA.eval ρ
        · simp only [fb, ρ1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hcond,
            decide_true, ↓reduceIte]
          intro v hv; injection hv with hv'; subst hv'; exact hx
        · simp only [fb, ρ1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hcond,
            decide_false, Bool.false_eq_true, ↓reduceIte]
          exact hacc)
  refine ⟨⟨⟨hi.1, hl.1⟩, hfold.1⟩, hfold.2.1, ?_⟩
  change (exprWork ((WD16 (by omega) qc)).f idxA ρ + exprWork ((WD16 (by omega) qc)).f lA ρ) +
    exprWork ((WD16 (by omega) qc)).f
      (.foldrB K (.snd (.var .zero)) (.pair (.len (.take (.nat K) (.snd (.var .zero)))) .none) fb)
      ρ1 ≤ Bi + Bl
  have hw0 := hfold.2.2
  have hi2 := hi.2
  have hl2 := hl.2
  dsimp only [idxA, lA]
  omega

/-- Direct `exprFitsW ∧ mem ∧ exprWork` for `liftExpr (listSetExpr K idx val l)` (`K < 2 ^ 64`). -/
theorem lift_listSetExpr_ok
 (hw64 : 64 ≤ w)
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (e2eSig ℓ))}
 {t : Ty (e2eSig ℓ)}
 (K : ℕ) (hK64 : K < 2 ^ 64)
 (idx : Expr ((csE2eOps)) Γ .nat)
 (val : Expr ((csE2eOps)) Γ t)
 (l : Expr ((csE2eOps)) Γ (.list t))
 (ρ : Env (liftCtx (Pt := Pt) Γ))
 {Bi Bv Bl : ℕ}
 (hi : exprFitsW w (sEnc) ((csLiftE) idx) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) idx) ρ ≤ Bi)
 (hv : exprFitsW w (sEnc) ((csLiftE) val) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) val) ρ ≤ Bv)
 (hl : exprFitsW w (sEnc) ((csLiftE) l) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) l) ρ ≤ Bl) :
    let e := (csLiftE) (listSetExpr K idx val l)
    let valA := (csLiftE) val
    let lA := (csLiftE) l
    exprFitsW w (sEnc) e ρ ∧ (e.eval ρ).length = ((lA.eval ρ).take K).length ∧
      (∀ y ∈ e.eval ρ, y = valA.eval ρ ∨ y ∈ (lA.eval ρ).take K) ∧
      ((e.eval ρ).map (liftTy (Pt := Pt) t).io).sum ≤
        (((lA.eval ρ).take K).map (liftTy (Pt := Pt) t).io).sum + (liftTy (Pt := Pt) t).io (valA.eval ρ) ∧
      exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bi + Bv + Bl := by
  intro e valA lA
  let idxA := (csLiftE) idx
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have hK : Fits w K := lt_of_lt_of_le hK64 h2pow
  have h1 : Fits w 1 := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64) h2pow
  let ρ1 : Env (.prod .nat (.prod (liftTy t) (.list (liftTy t))) :: liftCtx Γ) :=
    .cons (idxA.eval ρ, (valA.eval ρ, lA.eval ρ)) ρ
  let fb : Expr ((aSessOpsM)) (liftTy t :: .prod .nat (.list (liftTy t)) ::
        .prod .nat (.prod (liftTy t) (.list (liftTy t))) :: liftCtx Γ)
      (.prod .nat (.list (liftTy t))) :=
    .letE (.sub (.fst (.var (.succ .zero))) (.nat 1))
      (.pair (.var .zero) (.cons (.ite (.eqN (.var .zero) (.fst (.var (.succ (.succ (.succ .zero))))))
            (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
            (.var (.succ .zero)))
          (.snd (.var (.succ (.succ .zero))))))
  have hevalSet : e.eval ρ = ((lA.eval ρ).take K).set (idxA.eval ρ) (valA.eval ρ) := by
    let xs := (lA.eval ρ).take K
    let iv : ℕ := idxA.eval ρ
    have haux : ∀ (ys : List (liftTy (Pt := Pt) t).denote) (off : ℕ),
        ys.foldr (fun y (p : ℕ × List (liftTy (Pt := Pt) t).denote) =>
          (p.1 - 1, (if decide (p.1 - 1 = iv) = true then valA.eval ρ else y) :: p.2))
          (off + ys.length, []) =
          (off, if off ≤ iv then ys.set (iv - off) (valA.eval ρ) else ys) := by
      intro ys; induction ys with
      | nil => intro off; simp
      | cons y rest ih =>
          intro off
          have hlen : off + (y :: rest).length = (off + 1) + rest.length := by simp only [List.length_cons]; omega
          rw [List.foldr_cons, hlen, ih (off + 1)]
          simp only [Nat.add_sub_cancel]
          by_cases heq : off = iv
          · rw [← heq]
            simp
          · by_cases hle : off ≤ iv
            · have hle' : off + 1 ≤ iv := by omega
              have hidx : iv - off = (iv - (off + 1)) + 1 := by omega
              simp [heq, hle, hle', hidx]
            · have hle' : ¬ (off + 1 ≤ iv) := by omega
              simp [heq, hle, hle']
    have h0 := haux xs 0
    simp only [Nat.zero_add, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h0
    dsimp only [e, listSetExpr, liftExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar]
    simp only [Env.get_cons_zero, Env.get_cons_succ]
    change (xs.foldr
      (fun y (p : ℕ × List (liftTy (Pt := Pt) t).denote) =>
        (p.1 - 1, (if decide (p.1 - 1 = iv) = true then valA.eval ρ else y) :: p.2))
      (((lA.eval ρ).take K).length, [])).2 = xs.set iv (valA.eval ρ)
    exact congrArg Prod.snd h0
  have hfold' := foldrB_pure_ok (sEnc) ((WD16 (by omega) qc)).f K (.snd (.snd (.var .zero)))
    (.pair (.len (.take (.nat K) (.snd (.snd (.var .zero))))) .nil) fb ρ1 (fun x => x ∈ (lA.eval ρ).take K)
    (fun j acc => acc.2.length = j) 0 0 0 hK ⟨trivial, fun x hx => hx, le_rfl⟩
    (And.intro ⟨⟨hK, trivial⟩, trivial⟩ (And.intro rfl le_rfl)) (fun j _ acc hj _ hacc => by
      have hjK : j < K := lt_of_lt_of_le hj (List.length_take_le K (lA.eval ρ))
      have hclen : Fits w (acc.2.length + 1) := by rw [hacc]; exact lt_of_le_of_lt (Nat.succ_le_of_lt hjK) hK
      refine ⟨⟨⟨trivial, h1⟩, trivial, ?_, trivial, hclen⟩,
        by
          dsimp only [fb]
          simp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ, List.length_cons]
          exact congrArg Nat.succ hacc, le_rfl⟩
      exact exprFitsW_ite ⟨trivial, trivial⟩ (fun _ => trivial) (fun _ => trivial))
  refine ⟨⟨⟨hi.1, hv.1, hl.1⟩, hfold'.1⟩, by rw [hevalSet, List.length_set],
    fun y hy => by
      rw [hevalSet] at hy
      exact List.mem_or_eq_of_mem_set hy |>.symm,
    by
      rw [hevalSet]
      exact list_sum_set_le (liftTy (Pt := Pt) t).io ((lA.eval ρ).take K) (idxA.eval ρ) (valA.eval ρ),
    by
      change (exprWork ((WD16 (by omega) qc)).f idxA ρ + (exprWork ((WD16 (by omega) qc)).f valA ρ +
            exprWork ((WD16 (by omega) qc)).f lA ρ)) +
        exprWork ((WD16 (by omega) qc)).f
          (.foldrB K (.snd (.snd (.var .zero))) (.pair (.len (.take (.nat K) (.snd (.snd (.var .zero))))) .nil) fb)
          ρ1 ≤ Bi + Bv + Bl
      have hw0 := hfold'.2.2
      have hi2 := hi.2
      have hv2 := hv.2
      have hl2 := hl.2
      dsimp only [idxA, valA, lA]
      omega⟩

private theorem list_sum_take_le {α : Type} (g : α → ℕ) :
    ∀ (k : ℕ) (xs : List α), ((xs.take k).map g).sum ≤ (xs.map g).sum
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => le_rfl
  | k + 1, x :: xs => Nat.add_le_add_left (list_sum_take_le g k xs) (g x)

/-- Direct `exprFitsW ∧ exprWork` helper for any `sessPureOp p a` whose input+output `ioW` and
output `ValFitsW` are bounded directly. -/
private theorem sessPureOp_direct_ok
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (sSig))}
 (p : AtomicPureOp)
 (a : Expr ((aSessOpsM)) Γ (p.dom ℓ Pt))
 (ρ : Env Γ) {Ba Bio : ℕ}
 (hBio : Bio ≤ 80000000)
 (ha : exprFitsW w (sEnc) a ρ ∧ exprWork ((WD16 (by omega) qc)).f a ρ ≤ Ba)
 (hvf : ValFitsW w (sEnc) (p.cod ℓ Pt) (AtomicPureOp.eval ℓ Pt p (a.eval ρ)))
 (hio : (atomicPureOps ℓ Pt).ioW p (a.eval ρ) ≤ Bio) :
    exprFitsW w (sEnc) (sessPureOp p a) ρ ∧
      exprWork ((WD16 (by omega) qc)).f (sessPureOp p a) ρ ≤
        Ba + 1600 * ((atomicPureOps ℓ Pt).cost p + Bio) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have hfits : Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW p (a.eval ρ) + 1)) := by
    have hm1 : opFitsK * w ≤ 16 * 192 := by dsimp only [opFitsK]; omega
    have hm2 : (atomicPureOps ℓ Pt).ioW p (a.eval ρ) + 1 ≤ 80000001 := by omega
    have hm3 := Nat.mul_le_mul hm1 hm2
    exact lt_of_lt_of_le (lt_of_le_of_lt hm3 (by norm_num : (16 * 192) * 80000001 < 2 ^ 64)) h2pow
  have hpure := pureOp_siteD1600_le (C := C) (K_ml := K_ml) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw64 qc p (a.eval ρ)
  have hwk : exprWork ((WD16 (by omega) qc)).f (sessPureOp p a) ρ ≤
      Ba + 1600 * ((atomicPureOps ℓ Pt).cost p + Bio) := by
    change exprWork ((WD16 (by omega) qc)).f a ρ +
        ((WD16 (by omega) qc)).f (.inl (.inl (.inl (.inl p)))) (a.eval ρ) ≤ _
    have h1 := ha.2
    have hm : 1600 * ((atomicPureOps ℓ Pt).cost p + (atomicPureOps ℓ Pt).ioW p (a.eval ρ)) ≤
        1600 * ((atomicPureOps ℓ Pt).cost p + Bio) :=
      Nat.mul_le_mul_left 1600 (Nat.add_le_add_left hio _)
    omega
  exact ⟨⟨ha.1, hvf, hfits⟩, hwk⟩

/-- `exprFitsW ∧ exprWork` for scalar pure ops whose inputs/outputs have bounded constant `.io`. -/
private theorem sessPureScalar_ok
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (sSig))}
 (p : AtomicPureOp)
 (a : Expr ((aSessOpsM)) Γ (p.dom ℓ Pt))
 (ρ : Env Γ) {Ba : ℕ}
 (ha : exprFitsW w (sEnc) a ρ ∧ exprWork ((WD16 (by omega) qc)).f a ρ ≤ Ba)
 (hvf : ValFitsW w (sEnc) (p.cod ℓ Pt) (AtomicPureOp.eval ℓ Pt p (a.eval ρ)))
 (hio : (atomicPureOps ℓ Pt).ioW p (a.eval ρ) ≤ 50 := by scalar_io)
 (hcost : (atomicPureOps ℓ Pt).cost p ≤ 100 := by scalar_cost) :
    exprFitsW w (sEnc) (sessPureOp p a) ρ ∧
      exprWork ((WD16 (by omega) qc)).f (sessPureOp p a) ρ ≤ Ba + 250000 := by
  have hd := sessPureOp_direct_ok hw64 hw192 qc p a ρ (Bio := 50) (by norm_num) ha hvf hio
  exact ⟨hd.1, hd.2.trans (by omega)⟩

private theorem fits_of_lt_2pow64 {n : ℕ} (hw64 : 64 ≤ w) (hn : n < 2 ^ 64) : Fits w n :=
  lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hw64)

private theorem fits_of_lt_2pow32 {n : ℕ} (hw64 : 64 ≤ w) (hn : n < 2 ^ 32) : Fits w n :=
  fits_of_lt_2pow64 hw64 (lt_trans hn (by norm_num : 2 ^ 32 < 2 ^ 64))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem valFitsW_bv8 (hw64 : 64 ≤ w) (x : BitVec 8) : ValFitsW w (sEnc) U8 x := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  change (BitCodec.encode x).length < 2 ^ w
  rw [encode_bv_length]; exact lt_of_lt_of_le (by norm_num : 8 < 2 ^ 64) h2pow

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem valFitsW_bv32 (hw64 : 64 ≤ w) (x : BitVec 32) : ValFitsW w (sEnc) U32 x := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  change (BitCodec.encode x).length < 2 ^ w
  rw [encode_bv_length]; exact lt_of_lt_of_le (by norm_num : 32 < 2 ^ 64) h2pow

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem valFitsW_bv64 (hw64 : 64 ≤ w) (x : BitVec 64) : ValFitsW w (sEnc) U64 x := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  change (BitCodec.encode x).length < 2 ^ w
  rw [encode_bv_length]; exact lt_of_lt_of_le (by norm_num : 64 < 2 ^ 64) h2pow

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem valFitsW_bv256 (hw64 : 64 ≤ w)
 (x : BitVec 256) : ValFitsW w (sEnc) BV256 x := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  change (BitCodec.encode x).length < 2 ^ w
  rw [encode_bv_length]; exact lt_of_lt_of_le (by norm_num : 256 < 2 ^ 64) h2pow

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem valFitsW_bytes_of_le (hw64 : 64 ≤ w)
 (bw : ℕ+) (bs : Bytes) (hlen : bs.length ≤ 2 ^ 28) :
    ValFitsW w (sEnc) (B bw) bs := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  show (sEnc (.bytes bw) bs).length < 2 ^ w
  rw [aEnc_bytes_length]
  have hlt : 9 * bs.length + 1 < 2 ^ 64 := by
    have h9 : 9 * (2 ^ 28 : ℕ) + 1 < 2 ^ 64 := by norm_num
    omega
  exact lt_of_lt_of_le hlt h2pow

private theorem bits_le_64_of_lt {n : ℕ} (hn : n < 2 ^ 64) : bits n ≤ 64 := by
  dsimp only [bits]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hlt : Nat.log 2 n < 64 := (Nat.log_lt_iff_lt_pow (by norm_num) hn0).mpr hn
    omega

private theorem sessPureOp_fits_ok
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (sSig))}
 (p : AtomicPureOp)
 (a : Expr ((aSessOpsM)) Γ (p.dom ℓ Pt))
 (ρ : Env Γ) {Ba Bio : ℕ}
 (hBio : Fits w (3072 * (Bio + 1)))
 (ha : exprFitsW w (sEnc) a ρ ∧ exprWork ((WD16 (by omega) qc)).f a ρ ≤ Ba)
 (hvf : ValFitsW w (sEnc) (p.cod ℓ Pt) (AtomicPureOp.eval ℓ Pt p (a.eval ρ)))
 (hio : (atomicPureOps ℓ Pt).ioW p (a.eval ρ) ≤ Bio) :
    exprFitsW w (sEnc) (sessPureOp p a) ρ ∧
      exprWork ((WD16 (by omega) qc)).f (sessPureOp p a) ρ ≤
        Ba + 1600 * ((atomicPureOps ℓ Pt).cost p + Bio) := by
  have hfits : Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW p (a.eval ρ) + 1)) := by
    have hm1 : opFitsK * w ≤ 3072 := by dsimp only [opFitsK]; omega
    have hm2 : (atomicPureOps ℓ Pt).ioW p (a.eval ρ) + 1 ≤ Bio + 1 := Nat.add_le_add_right hio 1
    exact lt_of_le_of_lt (Nat.mul_le_mul hm1 hm2) hBio
  have hpure := pureOp_siteD1600_le (C := C) (K_ml := K_ml) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw64 qc p (a.eval ρ)
  have hwk : exprWork ((WD16 (by omega) qc)).f (sessPureOp p a) ρ ≤
      Ba + 1600 * ((atomicPureOps ℓ Pt).cost p + Bio) := by
    change exprWork ((WD16 (by omega) qc)).f a ρ +
        ((WD16 (by omega) qc)).f (.inl (.inl (.inl (.inl p)))) (a.eval ρ) ≤ _
    have h1 := ha.2
    have hm : 1600 * ((atomicPureOps ℓ Pt).cost p + (atomicPureOps ℓ Pt).ioW p (a.eval ρ)) ≤
        1600 * ((atomicPureOps ℓ Pt).cost p + Bio) :=
      Nat.mul_le_mul_left 1600 (Nat.add_le_add_left hio _)
    omega
  exact ⟨⟨ha.1, hvf, hfits⟩, hwk⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem valFitsW_bytes_of_fits {b : ℕ}
 (hb : Fits w (400 * b + 2 ^ 31)) (bw : ℕ+) (bs : Bytes) (hlen : bs.length ≤ b + 8) :
    ValFitsW w (sEnc) (B bw) bs := by
  show (sEnc (.bytes bw) bs).length < 2 ^ w
  rw [aEnc_bytes_length]
  have h31 : (2 ^ 31 : ℕ) = 2147483648 := by norm_num
  exact lt_of_le_of_lt (by omega : 9 * bs.length + 1 ≤ 400 * b + 2 ^ 31) hb

private theorem bio_fits_of_fits400 {b Bio : ℕ}
 (hb : Fits w (400 * b + 2 ^ 31)) (hBio : Bio ≤ 4 * (b / 32) + 50) :
    Fits w (3072 * (Bio + 1)) := by
  have h31 : (2 ^ 31 : ℕ) = 2147483648 := by norm_num
  exact lt_of_le_of_lt (by omega : 3072 * (Bio + 1) ≤ 400 * b + 2 ^ 31) hb

private theorem bits_div256_zero_of_fits {b n : ℕ} (hw192 : w ≤ 192)
 (hb : Fits w (400 * b + 2 ^ 31)) (hn : n ≤ b) :
    bits n / 256 = 0 := by
  have h31 : (2 ^ 31 : ℕ) = 2147483648 := by norm_num
  have hltW : n < 2 ^ w := lt_of_le_of_lt (by omega : n ≤ 400 * b + 2 ^ 31) hb
  have h2w : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by norm_num) hw192
  have hlt192 : n < 2 ^ 192 := lt_of_lt_of_le hltW h2w
  have hb192 : bits n ≤ 192 := by
    dsimp only [bits]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hlog : Nat.log 2 n < 192 := (Nat.log_lt_iff_lt_pow (by norm_num) hn0).mpr hlt192
      omega
  omega

private theorem sessPureU32ToNat_ok
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (sSig))}
 (a : Expr ((aSessOpsM)) Γ U32)
 (ρ : Env Γ) {Ba : ℕ}
 (ha : exprFitsW w (sEnc) a ρ ∧ exprWork ((WD16 (by omega) qc)).f a ρ ≤ Ba) :
    exprFitsW w (sEnc) (sessPureOp .u32ToNat a) ρ ∧
      exprWork ((WD16 (by omega) qc)).f (sessPureOp .u32ToNat a) ρ ≤
        Ba + 250000 := by
  have h32pow : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  let xv := a.eval ρ
  have hb : bits xv.toNat ≤ 64 := bits_le_64_of_lt (lt_trans (BitVec.isLt xv) (by norm_num : 2 ^ 32 < 2 ^ 64))
  exact sessPureScalar_ok hw64 hw192 qc .u32ToNat a ρ ha (lt_of_lt_of_le (BitVec.isLt xv) h32pow)
    (by
      change Ty.io U32 xv + (bits xv.toNat / 256 + 1) ≤ 50
      rw [ty_io_u32]; omega)

/-- Direct `exprFitsW ∧ exprWork` for `liftExpr (spqrEpochIdxExpr curEp linksLen epoch)`. -/
theorem lift_spqrEpochIdxExpr_ok
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (e2eSig ℓ))}
 (curEp : Expr ((csE2eOps)) Γ EU64)
 (linksLen : Expr ((csE2eOps)) Γ .nat)
 (epoch : Expr ((csE2eOps)) Γ EU64)
 (ρ : Env (liftCtx (Pt := Pt) Γ))
 {Bc Bl Be : ℕ}
 (hc : exprFitsW w (sEnc) ((csLiftE) curEp) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) curEp) ρ ≤ Bc)
 (hl : exprFitsW w (sEnc) ((csLiftE) linksLen) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) linksLen) ρ ≤ Bl)
 (he : exprFitsW w (sEnc) ((csLiftE) epoch) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) epoch) ρ ≤ Be) :
    let outE := (csLiftE) (spqrEpochIdxExpr curEp linksLen epoch)
    exprFitsW w (sEnc) outE ρ ∧
      exprWork ((WD16 (by omega) qc)).f outE ρ ≤ Bc + Bl + Be + 2 ^ 20 := by
  intro outE
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h1 : Fits w 1 := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64) h2pow
  let curA := (csLiftE) curEp
  let lenA := (csLiftE) linksLen
  let epA := (csLiftE) epoch
  let ρ1 : Env (.prod U64 (.prod .nat U64) :: liftCtx Γ) := .cons (curA.eval ρ, (lenA.eval ρ, epA.eval ρ)) ρ
  have hltOp := sessPureScalar_ok hw64 hw192 qc .u64Lt (.pair (.fst (.var .zero)) (.snd (.snd (.var .zero))))
    ρ1 (Ba := 0) ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
  have hsubOp := sessPureScalar_ok hw64 hw192 qc .u64Sub (.pair (.fst (.var .zero)) (.snd (.snd (.var .zero))))
    ρ1 (Ba := 0) ⟨⟨trivial, trivial⟩, le_rfl⟩ (valFitsW_bv64 hw64 _)
  have hnatOp := sessPureScalar_ok hw64 hw192 qc .u64ToNat
    (sessPureOp .u64Sub (.pair (.fst (.var .zero)) (.snd (.snd (.var .zero))))) ρ1 (Ba := 250000) hsubOp
    (lt_of_lt_of_le (BitVec.isLt _) h2pow) (by
      let xv := (sessPureOp (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) .u64Sub
        (.pair (.fst (.var .zero)) (.snd (.snd (.var .zero))))).eval ρ1
      have hb : bits xv.toNat ≤ 64 := bits_le_64_of_lt (BitVec.isLt xv)
      simp only [atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW,
        U64, Ty.io, atomicSig, AtomicSort.io]
      change 1 + (bits xv.toNat / 256 + 1) ≤ 50
      omega)
  refine ⟨⟨⟨hc.1, hl.1, he.1⟩, ?_⟩, ?_⟩
  · exact exprFitsW_ite hltOp.1
      (fun _ => trivial)
      (fun _ =>
        ⟨hnatOp.1, exprFitsW_ite ⟨trivial, trivial⟩ (fun _ => ⟨⟨trivial, h1⟩, trivial⟩) (fun _ => trivial)⟩)
  · have hc2 := hc.2; have hl2 := hl.2; have he2 := he.2
    have hwLet : exprWork ((WD16 (by omega) qc)).f outE ρ = (exprWork ((WD16 (by omega) qc)).f curA ρ +
          (exprWork ((WD16 (by omega) qc)).f lenA ρ + exprWork ((WD16 (by omega) qc)).f epA ρ)) +
          exprWork ((WD16 (by omega) qc)).f
            (.ite (sessPureOp .u64Lt (.pair (.fst (.var .zero)) (.snd (.snd (.var .zero))))) .none
              (.letE (sessPureOp .u64ToNat
                  (sessPureOp .u64Sub (.pair (.fst (.var .zero)) (.snd (.snd (.var .zero))))))
                (.ite (.lt (.var .zero) (.fst (.snd (.var (.succ .zero)))))
                  (.some (.sub (.sub (.fst (.snd (.var (.succ .zero)))) (.nat 1)) (.var .zero)))
                  .none))) ρ1 := rfl
    have hwIte : exprWork ((WD16 (by omega) qc)).f
        (.ite (sessPureOp .u64Lt (.pair (.fst (.var .zero)) (.snd (.snd (.var .zero))))) .none
          (.letE (sessPureOp .u64ToNat (sessPureOp .u64Sub (.pair (.fst (.var .zero)) (.snd (.snd (.var .zero))))))
            (.ite (.lt (.var .zero) (.fst (.snd (.var (.succ .zero)))))
              (.some (.sub (.sub (.fst (.snd (.var (.succ .zero)))) (.nat 1)) (.var .zero)))
              .none))) ρ1 ≤ 250000 + 500000 :=
      exprWork_ite_le hltOp.2 (Nat.zero_le _) (by
        let subNatE : Expr ((aSessOpsM)) (.prod U64 (.prod .nat U64) :: liftCtx Γ) .nat :=
          sessPureOp .u64ToNat (sessPureOp .u64Sub (.pair (.fst (.var .zero)) (.snd (.snd (.var .zero)))))
        let ρ2 := Env.cons (subNatE.eval ρ1) ρ1
        change exprWork _ subNatE ρ1 +
          exprWork _
            (.ite (.lt (.var .zero) (.fst (.snd (.var (.succ .zero)))))
              (.some (.sub (.sub (.fst (.snd (.var (.succ .zero)))) (.nat 1)) (.var .zero)))
              .none) ρ2 ≤ 500000
        have hwInner : exprWork ((WD16 (by omega) qc)).f
            (.ite (.lt (.var .zero) (.fst (.snd (.var (.succ .zero)))))
              (.some (.sub (.sub (.fst (.snd (.var (.succ .zero)))) (.nat 1)) (.var .zero)))
              (.none : Expr _ _ (.opt .nat))) ρ2 ≤ 0 + 0 :=
          exprWork_ite_le (ρ := ρ2) le_rfl le_rfl le_rfl
        have hn2 := hnatOp.2
        dsimp only [subNatE] at hwInner ⊢
        omega)
    rw [hwLet]
    dsimp only [curA, lenA, epA] at hc2 hl2 he2 ⊢
    omega

/-- Direct `exprFitsW ∧ eval ∧ exprWork` for `liftExpr (clearLinkSendNextExpr lk)`. -/
private theorem lift_clearLinkSendNextExpr_ok
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (e2eSig ℓ))}
 (lk : Expr ((csE2eOps)) Γ ELinkT)
 (ρ : Env (liftCtx (Pt := Pt) Γ))
 {Blk : ℕ}
 (hlk : exprFitsW w (sEnc) ((csLiftE) lk) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) lk) ρ ≤ Blk) :
    let outE := (csLiftE) (clearLinkSendNextExpr lk)
    let lkA := (csLiftE) lk
    exprFitsW w (sEnc) outE ρ ∧ outE.eval ρ = clearLinkSendNext (ℓ := ℓ) (lkA.eval ρ) ∧
      exprWork ((WD16 (by omega) qc)).f outE ρ ≤ Blk + 250000 := by
  intro outE lkA
  have hnilOp : ∀ {Δ}, ∀ ρ' : Env Δ,
      exprFitsW w (sEnc) (sessPureOp (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (.bytesLit 32 []) .unit) ρ' ∧
        exprWork ((WD16 (by omega) qc)).f
          (sessPureOp (.bytesLit 32 []) .unit) ρ' ≤ 250000 := fun ρ' =>
    sessPureScalar_ok hw64 hw192 qc (.bytesLit 32 []) .unit ρ' (Ba := 0) ⟨trivial, le_rfl⟩
      (valFitsW_bytes_of_le hw64 32 [] (Nat.zero_le _))
      (by scalar_io)
      (by
        have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
        simp only [atomicPureOps, AtomicPureOp.cost, hp32]; norm_num)
  refine ⟨⟨hlk.1, ?_, trivial⟩, ?_, ?_⟩
  · exact exprFitsW_caseOpt trivial (fun _ => trivial)
      (fun _ _ => ⟨trivial, (hnilOp _).1, trivial⟩)
  · dsimp only [outE, clearLinkSendNextExpr, clearLinkSendNext, liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr]
    simp only [Expr.v0, liftVar, Expr.eval, Env.get_cons_zero, eval_sessPureOp, AtomicPureOp.eval]
    rcases lkA.eval ρ with ⟨_ | d, r?⟩ <;> rfl
  · have hlk2 := hlk.2
    have hwOpt : exprWork ((WD16 (by omega) qc)).f ((csLiftE) (.caseOpt (.fst .v0) .none (.some (.pair (.fst .v0)
              (.pair (e2ePureOp (.bytesLit 32 []) .unit) (.snd (.snd .v0))))) :
            Expr _ (ELinkT :: Γ) (.opt EDirT)))
        (.cons (lkA.eval ρ) ρ) ≤ 0 + 250000 :=
      exprWork_caseOpt_le le_rfl (fun _ => Nat.zero_le _) fun d _ => by
        have hn2 := (hnilOp (.cons d (.cons (lkA.eval ρ) ρ))).2
        change 0 + (exprWork _ (sessPureOp (.bytesLit 32 []) .unit) _ + 0) ≤ 250000
        omega
    change exprWork _ lkA ρ + (exprWork _ _ (.cons (lkA.eval ρ) ρ) + 0) ≤ Blk + 250000
    dsimp only [lkA] at hwOpt hlk2 ⊢
    omega

/-- Direct `exprFitsW ∧ io_sum ∧ dir_next ∧ exprWork` for
`liftExpr (linksClearSendPrefixExpr n links)`. -/
theorem lift_linksClearSendPrefixExpr_ok
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (e2eSig ℓ))}
 (n : Expr ((csE2eOps)) Γ .nat)
 (links : Expr ((csE2eOps)) Γ (.list ELinkT))
 (ρ : Env (liftCtx (Pt := Pt) Γ))
 {Bn Bl : ℕ}
 (hn : exprFitsW w (sEnc) ((csLiftE) n) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) n) ρ ≤ Bn)
 (hl : exprFitsW w (sEnc) ((csLiftE) links) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) links) ρ ≤ Bl) :
    let e := (csLiftE) (linksClearSendPrefixExpr n links)
    let lA := (csLiftE) links
    exprFitsW w (sEnc) e ρ ∧
      ((e.eval ρ).map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum ≤
        ((lA.eval ρ).map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum ∧
      (∀ lk' ∈ e.eval ρ, ∃ lk ∈ (lA.eval ρ).take 4, lk' = lk ∨ lk' = clearLinkSendNext (ℓ := ℓ) lk) ∧
      exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bn + Bl + 2 ^ 20 := by
  intro e lA
  let nA := (csLiftE) n
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h4 : Fits w 4 := lt_of_lt_of_le (by norm_num : 4 < 2 ^ 64) h2pow
  have h1 : Fits w 1 := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64) h2pow
  let ρ1 : Env (liftCtx (Pt := Pt) (.prod .nat (.list ELinkT) :: Γ)) := .cons (nA.eval ρ, lA.eval ρ) ρ
  let fbE2E : Expr ((csE2eOps)) (ELinkT :: .prod .nat (.list ELinkT) :: .prod .nat (.list ELinkT) :: Γ)
      (.prod .nat (.list ELinkT)) :=
    .letE (.sub (.fst .v1) (.nat 1))
      (.pair .v0 (.cons (.ite (.lt .v0 (.fst .v3)) (clearLinkSendNextExpr .v1) .v1) (.snd .v2)))
  let fb := (csLiftE) fbE2E
  have hfold := foldrB_pure_ok (sEnc) ((WD16 (by omega) qc)).f
    4 (.snd (.var .zero)) (.pair (.len (.take (.nat 4) (.snd (.var .zero)))) .nil) fb ρ1
    (fun x => x ∈ (lA.eval ρ).take 4) (fun j acc =>
      acc.2.length = j ∧
      ∀ lk' ∈ acc.2, ∃ lk ∈ (lA.eval ρ).take 4, lk' = lk ∨ lk' = clearLinkSendNext (ℓ := ℓ) lk)
    0 0 250000 h4
    ⟨trivial, fun x hx => hx, le_rfl⟩
    (And.intro ⟨⟨h4, trivial⟩, trivial⟩ (And.intro ⟨rfl, fun _ h => nomatch h⟩ le_rfl))
    (fun j x acc hj hx hacc => by
      have hj4 : j < 4 := lt_of_lt_of_le hj (List.length_take_le 4 (lA.eval ρ))
      have hclen : Fits w (acc.2.length + 1) := by rw [hacc.1]; exact lt_of_le_of_lt (Nat.succ_le_of_lt hj4) h4
      let ρ2 : Env (liftCtx (Pt := Pt)
          (.nat :: ELinkT :: .prod .nat (.list ELinkT) :: .prod .nat (.list ELinkT) :: Γ)) :=
        Env.cons (acc.1 - 1) (Env.cons x (Env.cons acc ρ1))
      have hclr := lift_clearLinkSendNextExpr_ok hw64 hw192 qc
        (.v1 : Expr _ (.nat :: ELinkT :: .prod .nat (.list ELinkT) :: .prod .nat (.list ELinkT) :: Γ) ELinkT)
        ρ2 (Blk := 0) ⟨trivial, le_rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨⟨trivial, h1⟩, trivial, ?_, trivial, hclen⟩
        exact exprFitsW_ite ⟨trivial, trivial⟩ (fun _ => hclr.1) (fun _ => trivial)
      · have hclrEv := hclr.2.1
        have hv1Ev : (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam)
            (.v1 : Expr _ (.nat :: ELinkT :: .prod .nat (.list ELinkT) :: .prod .nat (.list ELinkT) :: Γ)
              ELinkT)).eval ρ2 = x := by
          simp only [ρ2, Expr.v1, liftExpr, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
        rw [hv1Ev] at hclrEv
        have hfbEv : (fb.eval (.cons x (.cons acc ρ1))).2 = (if decide (acc.1 - 1 < nA.eval ρ) = true
             then clearLinkSendNext (ℓ := ℓ) x else x) :: acc.2 := by
          simp only [fb, fbE2E, ρ1, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftExpr, liftVar,
            Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
          exact congrArg (fun z => (if decide (acc.1 - 1 < nA.eval ρ) = true then z else x) :: acc.2) hclrEv
        rw [hfbEv]
        cases decide (acc.1 - 1 < nA.eval ρ)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨by rw [List.length_cons, hacc.1], fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨y, hx, Or.inl rfl⟩
          · exact hacc.2 y hy'
        · simp only [↓reduceIte]
          refine ⟨by rw [List.length_cons, hacc.1], fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨x, hx, Or.inr rfl⟩
          · exact hacc.2 y hy'
      · have hclrWk := hclr.2.2
        have hwIte : exprWork ((WD16 (by omega) qc)).f
            ((csLiftE) (.ite (.lt .v0 (.fst .v3)) (clearLinkSendNextExpr .v1) .v1 : Expr _
                (.nat :: ELinkT :: .prod .nat (.list ELinkT) :: .prod .nat (.list ELinkT) :: Γ)
                ELinkT)) ρ2 ≤ 0 + 250000 :=
          exprWork_ite_le le_rfl hclrWk (Nat.zero_le _)
        have hfbWk : exprWork ((WD16 (by omega) qc)).f fb (.cons x (.cons acc ρ1)) =
            exprWork ((WD16 (by omega) qc)).f
              ((csLiftE) (.ite (.lt .v0 (.fst .v3)) (clearLinkSendNextExpr .v1) .v1 : Expr _
                  (.nat :: ELinkT :: .prod .nat (.list ELinkT) :: .prod .nat (.list ELinkT) :: Γ)
                  ELinkT)) ρ2 := by
          simp only [fb, fbE2E, ρ2, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftExpr, liftVar,
            Expr.eval, Env.get_cons_zero, Env.get_cons_succ, exprWork, Nat.add_zero, Nat.zero_add]
        rw [hfbWk]
        omega)
  have hevalClr : e.eval ρ = clearSendPrefixV (ℓ := ℓ) (nA.eval ρ) ((lA.eval ρ).take 4) := by
    let xs := (lA.eval ρ).take 4
    let nv : ℕ := nA.eval ρ
    have haux : ∀ (ys : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) (off : ℕ),
        ys.foldr (fun y (p : ℕ × List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) =>
          (p.1 - 1, (if decide (p.1 - 1 < nv) = true then clearLinkSendNext (ℓ := ℓ) y else y) :: p.2))
          (off + ys.length, []) =
          (off, clearSendPrefixV (ℓ := ℓ) (nv - off) ys) := by
      intro ys; induction ys with
      | nil =>
          intro off
          cases nv - off <;> simp [clearSendPrefixV]
      | cons y rest ih =>
          intro off
          have hlen : off + (y :: rest).length = (off + 1) + rest.length := by simp only [List.length_cons]; omega
          rw [List.foldr_cons, hlen, ih (off + 1)]
          simp only [Nat.add_sub_cancel]
          by_cases hlt : off < nv
          · have hn' : nv - off = (nv - (off + 1)) + 1 := by omega
            have hltt : decide (off < nv) = true := decide_eq_true hlt
            simp [hltt, hn', clearSendPrefixV]
          · have hn0 : nv - off = 0 := by omega
            have hn0' : nv - (off + 1) = 0 := by omega
            have hltf : decide (off < nv) = false := decide_eq_false hlt
            simp [hltf, hn0, hn0', clearSendPrefixV]
    have h0 := haux xs 0
    rw [Nat.zero_add, Nat.sub_zero] at h0
    have hce : ∀ (x : (liftTy (Pt := Pt) ELinkT).denote)
        (acc : (liftTy (Pt := Pt) (.prod .nat (.list ELinkT))).denote),
        fb.eval (.cons x (.cons acc ρ1)) =
          (acc.1 - 1,
            (if decide (acc.1 - 1 < nv) = true then clearLinkSendNext (ℓ := ℓ) x else x) :: acc.2) := by
      intro x acc
      let ρ2 : Env (liftCtx (Pt := Pt)
          (.nat :: ELinkT :: .prod .nat (.list ELinkT) :: .prod .nat (.list ELinkT) :: Γ)) :=
        Env.cons (acc.1 - 1) (Env.cons x (Env.cons acc ρ1))
      have hclr := (lift_clearLinkSendNextExpr_ok hw64 hw192 qc (.v1 : Expr _
          (.nat :: ELinkT :: .prod .nat (.list ELinkT) :: .prod .nat (.list ELinkT) :: Γ) ELinkT)
        ρ2 (Blk := 0) ⟨trivial, le_rfl⟩).2.1
      have hv1Ev : (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)
          (.v1 : Expr _ (.nat :: ELinkT :: .prod .nat (.list ELinkT) :: .prod .nat (.list ELinkT) :: Γ)
            ELinkT)).eval ρ2 = x := by
        simp only [ρ2, Expr.v1, liftExpr, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
      rw [hv1Ev] at hclr
      simp only [fb, fbE2E, ρ1, nv, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftExpr, liftVar,
        Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
      exact congrArg (fun z => (acc.1 - 1, (if decide (acc.1 - 1 < nA.eval ρ) = true then z else x) :: acc.2)) hclr
    dsimp only [e, linksClearSendPrefixExpr, liftExpr, Expr.eval, Expr.v0, liftVar]
    simp only [Env.get_cons_zero]
    change (xs.foldr (fun x acc => fb.eval (.cons x (.cons acc ρ1))) (xs.length, [])).2 =
      clearSendPrefixV (ℓ := ℓ) nv xs
    have hfc : xs.foldr (fun x acc => fb.eval (.cons x (.cons acc ρ1))) (xs.length, []) =
        xs.foldr (fun y (p : ℕ × List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) =>
          (p.1 - 1, (if decide (p.1 - 1 < nv) = true then clearLinkSendNext (ℓ := ℓ) y else y) :: p.2))
          (xs.length, []) := by
      congr 1; funext x acc; exact hce x acc
    rw [hfc]
    exact congrArg Prod.snd h0
  refine ⟨⟨⟨hn.1, hl.1⟩, hfold.1⟩, ?_, hfold.2.1.2, ?_⟩
  · rw [hevalClr]
    exact (clearSendPrefixV_sum_io_le (nA.eval ρ) ((lA.eval ρ).take 4)).trans
      (list_sum_take_le (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io 4 (lA.eval ρ))
  · change (exprWork ((WD16 (by omega) qc)).f nA ρ + exprWork ((WD16 (by omega) qc)).f lA ρ) +
      exprWork ((WD16 (by omega) qc)).f
        (.foldrB 4 (.snd (.var .zero)) (.pair (.len (.take (.nat 4) (.snd (.var .zero)))) .nil) fb)
        ρ1 ≤ Bn + Bl + 2 ^ 20
    have hw0 := hfold.2.2
    have hn2 := hn.2
    have hl2 := hl.2
    dsimp only [nA, lA]
    omega

end AutoVars

/-- Invariant on `(v1?, (vn?, ch?)) : spqrStatePartsT` produced by `.spqrStateSplit` or
`spqrRecvPrepStateComp`. -/
@[expose] def StatePartsWF (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (parts : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  (∀ v1, parts.1 = some v1 → v1.length ≤ 64000) ∧
    Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnConstShp parts.2.1 ∧
    (∀ ch, parts.2.2 = some ch → PreChainWF ℓ w Pt ch)

private theorem valFitsW_vn_of_sat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w)
    (vn : (spqrVnT (ℓ := ℓ) (Pt := Pt)).denote)
    (hvn : Sat (aEnc ℓ Pt) spqrVnT spqrVnConstShp vn) : ValFitsW w (aEnc ℓ Pt) spqrVnT vn := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  rcases vn with ⟨auth, dir, minV, p?⟩
  have hauth : (aEnc ℓ Pt (.bytes 32) auth).length ≤ 577 := hvn.1.2
  refine ⟨lt_of_le_of_lt hauth (lt_of_lt_of_le (by norm_num : 577 < 2 ^ 64) h2pow),
    valFitsW_bv32 hw64 dir, valFitsW_bv32 hw64 minV, ?_⟩
  cases p? with
  | none => exact trivial
  | some p => exact ⟨valFitsW_bv32 hw64 p.1, valFitsW_bv32 hw64 p.2⟩

private theorem vn_opt_io_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (vn? : Option (spqrVnT (ℓ := ℓ) (Pt := Pt)).denote)
    (hvn : Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnConstShp vn?) :
    (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? ≤ 25 := by
  cases vn? with
  | none => rw [ty_io_opt_none]; omega
  | some vn =>
      rcases vn with ⟨auth, dir, minV, p?⟩
      have hauth : (aEnc ℓ Pt (.bytes 32) auth).length ≤ 577 := hvn.1.2
      rw [aEnc_bytes_length] at hauth
      have hp : (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io p? ≤ 4 := by
        cases p? with
        | none => rw [ty_io_opt_none]; omega
        | some p =>
            rcases p with ⟨mj, mo⟩
            change (Ty.opt (.prod U32 U32)).io (some (mj, mo)) ≤ 4
            rw [ty_io_opt_some, ty_io_prod, ty_io_u32, ty_io_u32]
      change (Ty.opt (.prod (B 32) (.prod U32 (.prod U32 (.opt spqrParamsT))))).io
          (some (auth, dir, minV, p?)) ≤ 25
      rw [ty_io_opt_some, ty_io_prod, ty_io_bytes, ty_io_prod, ty_io_u32, ty_io_prod, ty_io_u32]
      omega

private theorem vn_layEnc_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (vn : (spqrVnT (ℓ := ℓ) (Pt := Pt)).denote)
    (hvn : Sat (aEnc ℓ Pt) spqrVnT spqrVnConstShp vn) :
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt spqrVnT (noTbl_of_check _ rfl)) vn).length ≤ 1024 := by
  have h1 := layEnc_len_le_tyDomBits spqrVnT (noTbl_of_check _ rfl) spqrVnConstShp vn hvn
  have h2 : tyDomBits (spqrVnT (ℓ := ℓ) (Pt := Pt)) spqrVnConstShp ≤ 1024 := by
    dsimp only [spqrVnT, spqrParamsT, spqrVnConstShp, U32, B, tyDomBits]
    decide
  exact h1.trans h2

/-- Direct `exprFitsW ∧ StatePartsWF ∧ exprWork` for `sessPureOp .spqrStateSplit a`. -/
private theorem sessPureOp_spqrStateSplit_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (B 32)) (ρ : Env Γ) {Ba : ℕ}
    (ha : exprFitsW w (aEnc ℓ Pt) a ρ ∧ (a.eval ρ).length ≤ 3600000 ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f a ρ ≤ Ba) :
    let e := sessPureOp .spqrStateSplit a
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ (∀ parts, e.eval ρ = some parts → StatePartsWF ℓ w Pt parts) ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Ba + 2 ^ 36 := by
  intro e
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  have hsatIn : Sat (aEnc ℓ Pt) (B 32) (120000, 9 * 3600000 + 1) (a.eval ρ) := by
    have haLen := ha.2.1
    dsimp only [B, Sat, atomicSig, AtomicSort.blocks]
    simp only [hp32]
    rw [aEnc_bytes_length]
    exact ⟨by omega, by omega⟩
  have hsatOut := (outerPureHooks_sound ℓ Pt hPt768 .spqrStateSplit (120000, 9 * 3600000 + 1) (a.eval ρ) hsatIn).1
  dsimp only [outerPureHooks, Computational.Proofs.WordRAM.Compile.NatRangeHooks.overrideHooks,
    Computational.Proofs.WordRAM.Session.OuterDFSimHooks.isOuterPureExtra,
    Computational.Proofs.WordRAM.Session.OuterDFSimHooks.outerPureExtraShp] at hsatOut
  simp only [↓reduceIte] at hsatOut
  have hparts : ∀ parts, AtomicPureOp.eval ℓ Pt .spqrStateSplit (a.eval ρ) = some parts →
      StatePartsWF ℓ w Pt parts := by
    intro parts hp
    rw [hp] at hsatOut
    rcases parts with ⟨v1?, vn?, ch?⟩
    dsimp only [AtomicPureOp.cod, spqrStatePartsT, Sat] at hsatOut
    refine ⟨?_, hsatOut.2.1, ?_⟩
    · intro v1 hv1
      dsimp only at hv1
      have hv1s := hsatOut.1
      rw [hv1] at hv1s
      have hb : (aEnc ℓ Pt (.bytes 32) v1).length ≤ 576001 := hv1s.2
      rw [aEnc_bytes_length] at hb; omega
    · intro ch hch
      dsimp only at hch
      have hchs := hsatOut.2.2
      rw [hch] at hchs
      exact preChainWF_of_splitShp hw64 hℓ hPt ch hchs
  have hvf : ValFitsW w (aEnc ℓ Pt) (.opt spqrStatePartsT)
      (AtomicPureOp.eval ℓ Pt .spqrStateSplit (a.eval ρ)) := by
    cases hp : AtomicPureOp.eval ℓ Pt .spqrStateSplit (a.eval ρ) with
    | none => exact trivial
    | some parts =>
        obtain ⟨hv1, hvn, hch⟩ := hparts parts hp
        rcases parts with ⟨v1?, vn?, ch?⟩
        refine ⟨?_, ?_, ?_⟩
        · cases hv1' : v1? with
          | none => exact trivial
          | some v1 => exact valFitsW_bytes_of_le hw64 32 v1 ((hv1 v1 hv1').trans (by norm_num))
        · cases hvn' : vn? with
          | none => exact trivial
          | some vn =>
              rw [hvn'] at hvn
              exact valFitsW_vn_of_sat hw64 vn hvn
        · cases hch' : ch? with
          | none => exact trivial
          | some ch => exact (hch ch hch').1
  have hio : (atomicPureOps ℓ Pt).ioW .spqrStateSplit (a.eval ρ) ≤ 34200000 := by
    have hinIo : (B (ℓ := ℓ) (Pt := Pt) 32).io (a.eval ρ) ≤ 120000 := by
      have haLen := ha.2.1
      rw [ty_io_bytes]; omega
    have houtIo : (Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).io
        (AtomicPureOp.eval ℓ Pt .spqrStateSplit (a.eval ρ)) ≤ 34050000 := by
      cases hp : AtomicPureOp.eval ℓ Pt .spqrStateSplit (a.eval ρ) with
      | none => rw [ty_io_opt_none]; omega
      | some parts =>
          obtain ⟨hv1, hvn, hch⟩ := hparts parts hp
          rcases parts with ⟨v1?, vn?, ch?⟩
          have hv1Io : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? ≤ 2005 := by
            cases hv1' : v1? with
            | none => rw [ty_io_opt_none]; omega
            | some v1 =>
                have hl := hv1 v1 hv1'
                rw [ty_io_opt_some, ty_io_bytes]; omega
          have hvnIo := vn_opt_io_le vn? hvn
          have hchIo : (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch? ≤ 34000001 := by
            cases hch' : ch? with
            | none => rw [ty_io_opt_none]; omega
            | some ch =>
                have hc := (hch ch hch').2.2
                rw [ty_io_opt_some]; omega
          change (Ty.opt (.prod (.opt (B 32)) (.prod (.opt spqrVnT) (.opt spqrChainT)))).io
              (some (v1?, vn?, ch?)) ≤ 34050000
          rw [ty_io_opt_some, ty_io_prod, ty_io_prod]
          omega
    change (B (ℓ := ℓ) (Pt := Pt) 32).io (a.eval ρ) +
      (Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).io
        (AtomicPureOp.eval ℓ Pt .spqrStateSplit (a.eval ρ)) ≤ 34200000
    omega
  have hd := sessPureOp_direct_ok hw64 hw192 qc .spqrStateSplit a ρ (Bio := 34200000)
    (by norm_num) ⟨ha.1, ha.2.2⟩ hvf hio
  have hcost : (atomicPureOps ℓ Pt).cost .spqrStateSplit = 11200 := rfl
  have hbd : 1600 * (11200 + 34200000) ≤ 2 ^ 36 := by norm_num
  exact ⟨hd.1, hparts, hd.2.trans (by rw [hcost]; omega)⟩

/-- Direct `exprFitsW ∧ length ≤ 352000 ∧ exprWork` for `sessPureOp .spqrStateJoin a`. -/
private theorem sessPureOp_spqrStateJoin_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ spqrStatePartsT) (ρ : Env Γ) {Ba : ℕ}
    (ha : exprFitsW w (aEnc ℓ Pt) a ρ ∧ (∀ v1, (a.eval ρ).1 = some v1 → v1.length ≤ 2 ^ 20) ∧
      Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnConstShp (a.eval ρ).2.1 ∧
      (∀ ch, (a.eval ρ).2.2 = some ch → PostChainWF ℓ w Pt ch) ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f a ρ ≤ Ba) :
    let e := sessPureOp .spqrStateJoin a
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ (e.eval ρ).length ≤ 352000 ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Ba + 2 ^ 37 := by
  intro e
  have hlen : (AtomicPureOp.eval ℓ Pt .spqrStateJoin (a.eval ρ)).length ≤ 352000 :=
    List.length_take_le (32 * 11000) _
  have hvf : ValFitsW w (aEnc ℓ Pt) (B 32) (AtomicPureOp.eval ℓ Pt .spqrStateJoin (a.eval ρ)) :=
    valFitsW_bytes_of_le hw64 32 _ (hlen.trans (by norm_num))
  have hio : (atomicPureOps ℓ Pt).ioW .spqrStateJoin (a.eval ρ) ≤ 71000000 := by
    have hv1Prop := ha.2.1
    have hvnSat := ha.2.2.1
    have hchProp := ha.2.2.2.1
    rcases hav : a.eval ρ with ⟨v1?, vn?, ch?⟩
    rw [hav] at hv1Prop hvnSat hchProp
    have hv1Io : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? ≤ 33000 := by
      cases hv1' : v1? with
      | none => rw [ty_io_opt_none]; omega
      | some v1 =>
          have hl : v1.length ≤ 2 ^ 20 := hv1Prop v1 hv1'
          have h1048576 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
          rw [ty_io_opt_some, ty_io_bytes]; omega
    have hvnIo := vn_opt_io_le vn? hvnSat
    have hchIo : (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch? ≤ 70000001 := by
      cases hch' : ch? with
      | none => rw [ty_io_opt_none]; omega
      | some ch =>
          have hc := (hchProp ch hch').2
          rw [ty_io_opt_some]; omega
    have houtIo : (B (ℓ := ℓ) (Pt := Pt) 32).io
        (AtomicPureOp.eval ℓ Pt .spqrStateJoin (v1?, vn?, ch?)) ≤ 11002 := by
      have hl : (AtomicPureOp.eval ℓ Pt .spqrStateJoin (v1?, vn?, ch?)).length ≤ 352000 :=
        List.length_take_le (32 * 11000) _
      rw [ty_io_bytes]; omega
    change (Ty.prod (.opt (B 32)) (.prod (.opt spqrVnT) (.opt spqrChainT))).io (v1?, vn?, ch?) +
      (B (ℓ := ℓ) (Pt := Pt) 32).io (AtomicPureOp.eval ℓ Pt .spqrStateJoin (v1?, vn?, ch?)) ≤ 71000000
    rw [ty_io_prod, ty_io_prod]
    omega
  have hd := sessPureOp_direct_ok hw64 hw192 qc .spqrStateJoin a ρ (Bio := 71000000)
    (by norm_num) ⟨ha.1, ha.2.2.2.2⟩ hvf hio
  have hcost : (atomicPureOps ℓ Pt).cost .spqrStateJoin = 11200 := rfl
  have hbd : 1600 * (11200 + 71000000) ≤ 2 ^ 37 := by norm_num
  exact ⟨hd.1, hlen, hd.2.trans (by rw [hcost]; omega)⟩

/-- Direct `exprFitsW ∧ length ≤ 96 ∧ exprWork` for `sessPureOp .spqrAssembleMsg a`. -/
private theorem sessPureOp_spqrAssembleMsg_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (.prod U64 (.prod U32 (B 64))))
    (ρ : Env Γ) {Ba : ℕ} (ha : exprFitsW w (aEnc ℓ Pt) a ρ ∧ (a.eval ρ).2.2.length ≤ 2 ^ 20 ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f a ρ ≤ Ba) :
    let e := sessPureOp .spqrAssembleMsg a
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ (e.eval ρ).length ≤ 96 ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Ba + 2 ^ 26 := by
  intro e
  have hlen : (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (a.eval ρ)).length ≤ 96 := List.length_take_le 96 _
  have hvf : ValFitsW w (aEnc ℓ Pt) (B 32) (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (a.eval ρ)) :=
    valFitsW_bytes_of_le hw64 32 _ (hlen.trans (by norm_num))
  have hio : (atomicPureOps ℓ Pt).ioW .spqrAssembleMsg (a.eval ρ) ≤ 40000 := by
    have hsfx0 := ha.2.1
    rcases hav : a.eval ρ with ⟨ep, idx, sfx⟩
    rw [hav] at hsfx0
    dsimp only at hsfx0
    have h1048576 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
    have hout : (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (ep, idx, sfx)).length ≤ 96 := List.length_take_le 96 _
    change (Ty.prod U64 (.prod U32 (B (ℓ := ℓ) (Pt := Pt) 64))).io (ep, idx, sfx) +
      (B (ℓ := ℓ) (Pt := Pt) 32).io (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (ep, idx, sfx)) ≤ 40000
    rw [ty_io_prod, ty_io_u64, ty_io_prod, ty_io_u32, ty_io_bytes, ty_io_bytes]
    omega
  have hd := sessPureOp_direct_ok hw64 hw192 qc .spqrAssembleMsg a ρ (Bio := 40000)
    (by norm_num) ⟨ha.1, ha.2.2⟩ hvf hio
  have hcost : (atomicPureOps ℓ Pt).cost .spqrAssembleMsg = 6 := rfl
  have hbd : 1600 * (6 + 40000) ≤ 2 ^ 26 := by norm_num
  exact ⟨hd.1, hlen, hd.2.trans (by rw [hcost]; omega)⟩

/-- Polymorphic `SessOK` for `liftCompEmpty (spqrResolveChainComp … vn? ch?)`: outputs
`PreChainWF` on `some ch`. -/
theorem lift_spqrResolveChainComp_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (vn? : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ (.opt EVnT))
    (ch? : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ (.opt EChainT)) {Bvn Bch : ℕ}
    (hvn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) vn?
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnConstShp (e.eval ρ) ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bvn)
    (hch : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) ch?
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ (∀ ch, e.eval ρ = some ch → PreChainWF ℓ w Pt ch) ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bch)
    (hqvn : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) vn?) = true)
    (hqch : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) ch?) = true) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega))
        ((liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)) (spqrResolveChainComp (emptyE2EIface (withAtomicSmp I)) vn? ch?)))
      (fun _ y => ∀ ch, y = some ch → PreChainWF ℓ w Pt ch)
      (Bch + Bvn + w + 2 ^ 36) := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  dsimp only [spqrResolveChainComp, spqrChainFromVnC, liftCompEmpty]
  refine liftSessReC_caseOpt_qFree_sessOK (by omega) (Qa := fun _ ch => PreChainWF ℓ w Pt ch)
    (Be := Bch) (Bn := Bvn + w + 2 ^ 36) hqch
    (fun ρ hp hρ => by
      obtain ⟨hf, hs, hw⟩ := hch ρ hp hρ
      exact ⟨hf, hw, hs⟩)
    ?_
    (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl (fun _ _ _ => trivial) (fun ρ' hp' _ ch' h => by
        rcases ρ' with (_ | ⟨ch, _⟩)
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at h
        rw [← Option.some.inj h]
        exact hp'.2)
      (fun _ _ _ => Nat.zero_le _))
    (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK (by omega) (Qa := fun _ vn => Sat (aEnc ℓ Pt) spqrVnT spqrVnConstShp vn)
    (Be := Bvn) (Bn := w + 2 ^ 36) hqvn
    (fun ρ hp hρ => by
      obtain ⟨hf, hs, hw⟩ := hvn ρ hp.1 hρ
      exact ⟨hf, hw, fun vn h => by rw [h] at hs; exact hs⟩)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl (fun _ _ _ => trivial)
      (fun _ _ _ _ h => by simp only [liftExpr, Expr.eval] at h; nomatch h)
      (fun _ _ _ => Nat.zero_le _))
    ?_
    (by omega)
  have ha : SessOK w (aEnc ℓ Pt) A WD
      (fun ρ' : Env (spqrVnT :: liftCtx Γ) =>
        ((P (envTl ρ') ∧
          ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) ch?).eval (envTl ρ') = none) ∧
          ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) vn?).eval (envTl ρ') = some (envHd ρ')) ∧
          Sat (aEnc ℓ Pt) spqrVnT spqrVnConstShp (envHd ρ'))
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (.v0 : Expr _ (EVnT :: Γ) EVnT)))
      (fun _ va =>
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt spqrVnT (noTbl_of_check _ rfl)) va).length ≤ 1024) 0 := by
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) _ rfl]
    exact SessOK.ret A WD (fun _ _ _ => trivial)
      (fun ρ' hp' _ => by
        rcases ρ' with (_ | ⟨vn, _⟩)
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero]
        exact vn_layEnc_le vn hp'.2)
      (fun _ _ _ => le_rfl)
  let K0 := sLayPtK (AtomicSpqrKemOp.spqrChainFromVn.cod ℓ Pt)
  have hK0 : K0 ≤ 3000 := by
    dsimp only [K0, AtomicSpqrKemOp.cod, spqrChainT, spqrEpochLinkT, spqrDirT, spqrPrevEntryT,
      spqrParamsT, U8, U32, U64, BV256, B, sLayPtK]
    norm_num
  have hcap : sessOpAnsCap ℓ (.spqr .spqrChainFromVn) = 8388608 := by dsimp only [sessOpAnsCap]; norm_num
  have hbd : 0 + 97 * (24 + 1024) + (K0 + 2) * sessOpAnsCap ℓ (.spqr .spqrChainFromVn) +
      K0 + w + 33000 ≤ w + 2 ^ 36 := by
    rw [hcap]
    have hm : (K0 + 2) * 8388608 ≤ 3002 * 8388608 := Nat.mul_le_mul_right 8388608 (by omega)
    have h36 : (2 ^ 36 : ℕ) = 68719476736 := by norm_num
    omega
  change SessOK w (aEnc ℓ Pt) A WD _
    ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (sessSpqrKemOp .spqrChainFromVn
        ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (.v0 : Expr _ (EVnT :: Γ) EVnT))))
    _ (w + 2 ^ 36)
  exact SessOK.conseq (liftSessReE_spqrOp_lay_crypto_sessOK hw64 hPt hℓ A qc hCrypto .spqrChainFromVn 1024 ha)
    (fun _ hp => hp) (fun _ y _ hy ch hch => by
      have hlay := hy.2.1
      subst hch
      have heq := layEnc_sLayPt_opt_some (t := spqrChainT (ℓ := ℓ) (Pt := Pt))
        (adm_noTbl _ (spqrCod_adm .spqrChainFromVn)) (noTbl_of_check _ rfl) ch
      rw [heq, hcap, List.length_cons] at hlay
      exact preChainWF_of_layEnc hw64 hℓ hPt ch (by omega))
    hbd

/-- Polymorphic `SessOK` for `liftCompEmpty (spqrAddEpochOptComp … ch epSec?)`: preserves
`PreChainWF` on `some ch1`! -/
theorem lift_spqrAddEpochOptComp_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ch : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ EChainT)
    (epSec? : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ (.opt (.prod EU64 EBV256))) {Bch Bep : ℕ}
    (hch : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) ch
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ PreChainWF ℓ w Pt (e.eval ρ) ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bch)
    (hep : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) epSec?
      exprFitsW w (aEnc ℓ Pt) e ρ ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bep)
    (hqch : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) ch) = true)
    (hqep : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) epSec?) = true) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega))
        ((liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)) (spqrAddEpochOptComp (emptyE2EIface (withAtomicSmp I)) ch epSec?)))
      (fun _ y => ∀ ch1, y = some ch1 → PreChainWF ℓ w Pt ch1)
      (Bch + Bep + w + 2 ^ 37) := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  dsimp only [spqrAddEpochOptComp, spqrChainAddEpochC, liftCompEmpty]
  have hqpair : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (.pair ch epSec?)) = true :=
    Bool.and_eq_true_iff.mpr ⟨hqch, hqep⟩
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (p : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote ×
        Option (BitVec 64 × BitVec 256)) => PreChainWF ℓ w Pt p.1) (B₁ := Bch + Bep) (B₂ := w + 2 ^ 37)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD hqpair (fun ρ hp hρ => ⟨(hch ρ hp hρ).1, (hep ρ hp hρ).1⟩)
      (fun ρ hp hρ => (hch ρ hp hρ).2.1)
      (fun ρ hp hρ => by
        have h1 := (hch ρ hp hρ).2.2; have h2 := (hep ρ hp hρ).2
        dsimp only [WD] at *
        change exprWork _ _ ρ + exprWork _ _ ρ ≤ _
        omega))
    ?_
    (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK (by omega) (Qa := fun _ _ => True) (Be := 0) (Bn := w + 2 ^ 37) rfl
    (fun _ _ _ => ⟨trivial, le_rfl, fun _ _ => trivial⟩)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl (fun _ _ _ => trivial) (fun ρ1 hp1 _ ch1 h => by
        rcases ρ1 with (_ | ⟨⟨chv, _⟩, _⟩)
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at h
        rw [← Option.some.inj h]
        exact hp1.1.2)
      (fun _ _ _ => Nat.zero_le _))
    ?_
    (by omega)
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (res : Bool × Option (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) =>
      ∀ ch1, res.2 = some ch1 → PreChainWF ℓ w Pt ch1)
    (B₁ := w + 2 ^ 37) (B₂ := 0)
    ?_
    (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl (fun _ _ _ => trivial) (fun ρ3 hp3 _ ch1 h => by
        rcases ρ3 with (_ | ⟨res, _⟩)
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at h
        exact hp3.2 ch1 h)
      (fun _ _ _ => le_rfl))
    (by omega)
  have ha : SessOK w (aEnc ℓ Pt) A WD (fun ρ2 : Env (liftCtx (Pt := Pt)
          (.prod EU64 EBV256 :: .prod EChainT (.opt (.prod EU64 EBV256)) :: Γ)) =>
        (((P (envTl (envTl ρ2)) ∧ PreChainWF ℓ w Pt (envHd (envTl ρ2)).1) ∧
          ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (.snd .v0 : Expr _ (_ :: Γ) _)).eval (envTl ρ2) =
            some (envHd ρ2)) ∧ True))
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega))
        ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (.pair (.fst .v1) .v0 : Expr _
            (.prod EU64 EBV256 :: .prod EChainT (.opt (.prod EU64 EBV256)) :: Γ)
            (.prod EChainT (.prod EU64 EBV256)))))
      (fun _ va =>
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (AtomicSpqrKemOp.spqrChainAddEpoch.dom ℓ Pt) (noTbl_of_check _ rfl))
          va).length ≤ 2 ^ 23 + 320) 0 := by
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) _ rfl]
    refine SessOK.ret A WD (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ2 hp2 _ => ?_) (fun _ _ _ => le_rfl)
    rcases ρ2 with (_ | ⟨⟨ep, sec⟩, _ | ⟨⟨chv, _⟩, _⟩⟩)
    have hlayCh := hp2.1.1.2.2.1
    simp only [envHd, envTl] at hlayCh
    have hep64 : (aEnc ℓ Pt .u64 ep).length = 64 := encode_bv_length ep
    have hsec256 : (aEnc ℓ Pt .bv256 sec).length = 256 := encode_bv_length sec
    simp only [liftExpr, Expr.v0, Expr.v1, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
    rw [layEnc_sLayPt_prod (t := spqrChainT) (u := .prod U64 BV256)
          _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
      layEnc_sLayPt_prod (t := U64) (u := BV256) _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
      layEnc_sLayPt_base, layEnc_sLayPt_base]
    simp only [List.length_append, hep64, hsec256]
    omega
  let K0 := sLayPtK (AtomicSpqrKemOp.spqrChainAddEpoch.cod ℓ Pt)
  have hK0 : K0 ≤ 3050 := by
    dsimp only [K0, AtomicSpqrKemOp.cod, spqrChainT, spqrEpochLinkT, spqrDirT, spqrPrevEntryT,
      spqrParamsT, U8, U32, U64, BV256, B, sLayPtK]
    norm_num
  have hcap : sessOpAnsCap ℓ (.spqr .spqrChainAddEpoch) = 8388608 := by dsimp only [sessOpAnsCap]; norm_num
  have hbd : 0 + 4097 * (24 + (2 ^ 23 + 320)) +
      (K0 + 2) * sessOpAnsCap ℓ (.spqr .spqrChainAddEpoch) + K0 + w + 33000 ≤ w + 2 ^ 37 := by
    rw [hcap]
    have hm : (K0 + 2) * 8388608 ≤ 3052 * 8388608 := Nat.mul_le_mul_right 8388608 (by omega)
    have h23 : (2 ^ 23 : ℕ) = 8388608 := by norm_num
    have h37 : (2 ^ 37 : ℕ) = 137438953472 := by norm_num
    omega
  change SessOK w (aEnc ℓ Pt) A WD _
    ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (sessSpqrKemOp .spqrChainAddEpoch
        ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (.pair (.fst .v1) .v0 : Expr _
            (.prod EU64 EBV256 :: .prod EChainT (.opt (.prod EU64 EBV256)) :: Γ)
            (.prod EChainT (.prod EU64 EBV256))))))
    _ (w + 2 ^ 37)
  exact SessOK.conseq
    (liftSessReE_spqrOp_lay_crypto_sessOK hw64 hPt hℓ A qc hCrypto .spqrChainAddEpoch (2 ^ 23 + 320) ha)
    (fun _ hp => hp) (fun _ res _ hres ch1 hch1 => by
      have hlay := hres.2.1
      rcases res with ⟨okB, ch1?⟩
      dsimp only at hch1; subst hch1
      have heq1 := layEnc_sLayPt_prod (t := .bool) (u := .opt spqrChainT)
        (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch)) (noTbl_of_check _ rfl) (noTbl_of_check _ rfl)
        okB (some ch1)
      have heq2 := layEnc_sLayPt_opt_some (t := spqrChainT (ℓ := ℓ) (Pt := Pt))
        (noTbl_of_check _ rfl) (noTbl_of_check _ rfl) ch1
      rw [heq1, layEnc_sLayPt_bool, heq2, hcap, List.length_append, List.length_singleton,
        List.length_cons] at hlay
      exact preChainWF_of_layEnc hw64 hℓ hPt ch1 (by omega))
    hbd

private theorem link_next_layEnc_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote}
    (hlay : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt spqrChainT (noTbl_of_check _ rfl)) ch).length ≤ 2 ^ 23)
    {lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote}
    (hlk : lk ∈ ch.2.2.1) {d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote}
    (hd : lk.1 = some d) : (aEnc ℓ Pt (.bytes 32) d.2.1).length ≤ 2 ^ 23 := by
  rcases ch with ⟨dir, curEp, lks, nextRoot, sendEp, params?⟩
  dsimp only at hlk
  have hmem : ∀ xs : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote, lk ∈ xs →
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt spqrEpochLinkT (noTbl_of_check _ rfl)) lk).length ≤
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.list spqrEpochLinkT) (noTbl_of_check _ rfl)) xs).length := by
    intro xs hxs
    induction xs with
    | nil => cases hxs
    | cons y tl ih =>
        rw [layEnc_sLayPt_list_cons _ (noTbl_of_check _ rfl), List.length_cons, List.length_append]
        rcases List.mem_cons.mp hxs with rfl | htl
        · omega
        · have := ih htl; omega
  have h1 := hmem lks hlk
  have h2 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.list spqrEpochLinkT) (noTbl_of_check _ rfl)) lks).length ≤
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt spqrChainT (noTbl_of_check _ rfl))
        (dir, curEp, lks, nextRoot, sendEp, params?)).length := by
    rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
      layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
      layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
      List.length_append, List.length_append, List.length_append]
    omega
  rcases lk with ⟨s?, r?⟩
  dsimp only at hd; subst hd
  rcases d with ⟨ctr, next, entries, tail⟩
  have h3 : (aEnc ℓ Pt (.bytes 32) next).length ≤
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt spqrEpochLinkT (noTbl_of_check _ rfl))
        (some (ctr, next, entries, tail), r?)).length := by
    rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
      layEnc_sLayPt_opt_some _ (noTbl_of_check _ rfl),
      layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
      layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
      layEnc_sLayPt_base (b := .bytes 32),
      List.length_append, List.length_cons, List.length_append, List.length_append]
    omega
  exact h3.trans (h1.trans (h2.trans hlay))

private theorem list_mem_sum_le {α : Type} {x : α} (g : α → ℕ) : ∀ (xs : List α), x ∈ xs → g x ≤ (xs.map g).sum
  | [], h => nomatch h
  | y :: ys, h => by
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_add_right _ _
      · exact (list_mem_sum_le g ys h').trans (Nat.le_add_left _ _)

private theorem ret_none_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {hw : 0 < w} {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {A : AnsPred (reSampI ((sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w hw))}
    {WD : SiteD ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
      (reSampI ((sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
        (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w hw))}
    {Γ' : List (Ty (atomicSig ℓ Pt))} {a' : Ty (atomicSig ℓ Pt)} {P : Env Γ' → Prop}
    {R : Env Γ' → a'.denote → Prop} {B : ℕ} : SessOK w (aEnc ℓ Pt) A WD P
      (liftSessReC C K_ml Dh encPt encT decT lam I hw (.ret (.none : Expr _ Γ' (.opt a'))))
      (fun ρ y => ∀ out, y = some out → R ρ out) B :=
  liftSessReC_ret_qFree_sessOK hw A WD rfl (fun _ _ _ => trivial)
    (fun _ _ _ _ h => by simp only [Expr.eval] at h; cases h) (fun _ _ _ => Nat.zero_le _)

private theorem lift_listDropExpr_take_eval_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (B : ℕ)
    (n : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .nat)
    (l : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.list t)) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (listDropExpr B n l)).eval ρ =
    (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (listDropExpr B n (.take (.nat B) l))).eval ρ := by
  simp only [listDropExpr, liftExpr, liftVar, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Expr.eval, Env.get, List.take_take, Nat.min_self]

private theorem qFree_lift_clearLinkSendNextExpr {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))} {lk : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ ELinkT}
    (hqlk : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) lk) = true) :
    qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (clearLinkSendNextExpr lk)) = true := by
  dsimp only [clearLinkSendNextExpr, liftExpr, qFree, Expr.v0]
  rw [hqlk]
  rfl

private theorem qFree_lift_linksClearSendPrefixExpr {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))} {n : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .nat}
    {l : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.list ELinkT)}
    (hqn : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) n) = true)
    (hql : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) l) = true) :
    qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (linksClearSendPrefixExpr n l)) = true := by
  dsimp only [linksClearSendPrefixExpr, liftExpr, qFree]
  rw [hqn, hql, qFree_lift_clearLinkSendNextExpr (W := W) (lk := .v1) rfl]
  rfl

private theorem lift_let2_pair3_snd_fst_eval_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))} {t1 t2 α β γ : Ty (e2eSig ℓ)}
    (e1 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t1)
    (e2 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) (t1 :: Γ) t2)
    (a : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) (t2 :: t1 :: Γ) α)
    (b : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) (t2 :: t1 :: Γ) β)
    (c : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) (t2 :: t1 :: Γ) γ) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.letE e1 (.letE e2 (.pair a (.pair b c))))).eval ρ).2.1 =
    (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) b).eval
      (.cons ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) e2).eval
          (.cons ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) e1).eval ρ) ρ))
        (.cons ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) e1).eval ρ) ρ)) := rfl

private theorem lift_some_chain6_eval_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))} {α1 α2 α3 α4 α5 α6 β : Ty (e2eSig ℓ)}
    (e1 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ α1)
    (e2 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ α2)
    (e3 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ α3)
    (e4 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ α4)
    (e5 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ α5)
    (e6 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ α6)
    (eb : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ β) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (.some (.pair (.pair e1 (.pair e2 (.pair e3 (.pair e4 (.pair e5 e6))))) eb))).eval ρ =
      some (((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e1).eval ρ, ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e2).eval ρ, ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e3).eval ρ,
        ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e4).eval ρ, ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e5).eval ρ, (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e6).eval ρ))))),
        (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) eb).eval ρ) := rfl

private theorem lift_some_chain4_eval_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))} {α1 α2 α3 α4 β : Ty (e2eSig ℓ)}
    (e1 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ α1)
    (e2 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ α2)
    (e3 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ α3)
    (e4 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ α4)
    (eb : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ β) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (.some (.pair (.pair e1 (.pair e2 (.pair e3 e4))) eb))).eval ρ =
      some (((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e1).eval ρ, ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e2).eval ρ, ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e3).eval ρ,
        (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e4).eval ρ))), (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) eb).eval ρ) := rfl

private theorem lift_some_chain4_work_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (wf : (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) →
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).denote → ℕ)
    {Γ : List (Ty (e2eSig ℓ))} {α1 α2 α3 α4 β : Ty (e2eSig ℓ)}
    (e1 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ α1)
    (e2 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ α2)
    (e3 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ α3)
    (e4 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ α4)
    (eb : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ β) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    exprWork wf
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (.some (.pair (.pair e1 (.pair e2 (.pair e3 e4))) (.some eb)))) ρ =
      (exprWork wf (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e1) ρ +
        (exprWork wf (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e2) ρ +
          (exprWork wf (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e3) ρ + exprWork wf (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e4) ρ))) +
        exprWork wf (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) eb) ρ := rfl

/-- Polymorphic `SessOK` for `liftCompEmpty (spqrChainSendKeyComp … ch epoch)`: takes
`PreChainWF` and produces `PostChainWF` on `some (ch', (idx, mkBv))`! -/
theorem lift_spqrChainSendKeyComp_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ch : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ EChainT)
    (epoch : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ EU64) {Bch Bep : ℕ}
    (hch : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) ch
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ PreChainWF ℓ w Pt (e.eval ρ) ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bch)
    (hep : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) epoch
      exprFitsW w (aEnc ℓ Pt) e ρ ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bep)
    (hqch : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) ch) = true)
    (hqep : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) epoch) = true) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega))
        ((liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)) (spqrChainSendKeyComp (emptyE2EIface (withAtomicSmp I)) ch epoch)))
      (fun _ y => ∀ out, y = some out → PostChainWF ℓ w Pt out.1)
      (Bch + Bep + w + 2 ^ 31) := by
  have h1Fits : Fits w 1 := fits_of_lt_2pow64 hw64 (by norm_num)
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  have hqpair : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (.pair ch epoch)) = true :=
    Bool.and_eq_true_iff.mpr ⟨hqch, hqep⟩
  let LinksInv (chv : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote)
      (lks2 : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
    (lks2.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum ≤
        (chv.2.2.1.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum ∧
      ∀ lk' ∈ lks2.take 4, ∀ d, lk'.1 = some d → (aEnc ℓ Pt (.bytes 32) d.2.1).length ≤ 2 ^ 23
  let liftE2E {Δ : List (Ty (e2eSig ℓ))} {τ : Ty (e2eSig ℓ)}
      (x : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Δ τ) :
      Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) (liftCtx (Pt := Pt) Δ) (liftTy (Pt := Pt) τ) :=
    liftExpr x
  dsimp only [spqrChainSendKeyComp, spqrChainNextKeyC]
  rw [hlcBind, hlcRet, hlcIte, hlcRet, hlcOpt, hlcRet, hlcBind, hlcRet,
    hlcOpt, hlcRet, hlcOpt, hlcRet, hlcBind, hlcOpt, hlcRet, hlcRet]
  -- 1. bind (.pair ch epoch)
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (p : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × BitVec 64) =>
      PreChainWF ℓ w Pt p.1)
    (B₁ := Bch + Bep) (B₂ := w + 2 ^ 30 + 2 ^ 24)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD hqpair (fun ρ hp hρ => ⟨(hch ρ hp hρ).1, (hep ρ hp hρ).1⟩)
      (fun ρ hp hρ => (hch ρ hp hρ).2.1)
      (fun ρ hp hρ => Nat.add_le_add (hch ρ hp hρ).2.2 (hep ρ hp hρ).2))
    ?_
    (by omega)
  -- 2. ite (epoch < sendEp)
  refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 250000) (Bt := w + 2 ^ 30 + 2 ^ 23) rfl
    (fun ρ1 _ _ => by
      have hltOp := sessPureScalar_ok hw64 hw192 qc .u64Lt
        (liftE2E (.pair (.snd .v0) (.fst (.snd (.snd (.snd (.snd (.fst .v0)))))) :
          Expr _ (.prod EChainT EU64 :: Γ) (.prod EU64 EU64)))
        ρ1 (Ba := 0) ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
      exact ⟨hltOp.1, hltOp.2⟩)
    ret_none_sessOK
    ?_
    (by omega)
  -- 3. caseOpt spqrEpochIdxExpr
  refine liftSessReC_caseOpt_qFree_sessOK (by omega) (Qa := fun _ _ => True)
    (Be := 2 ^ 20) (Bn := w + 2 ^ 30 + 2 ^ 22) rfl
    (fun ρ1 _ _ => by
      rcases ρ1 with (_ | ⟨⟨chv, epv⟩, ρ0⟩)
      have heidx := lift_spqrEpochIdxExpr_ok hw64 hw192 qc (Γ := .prod EChainT EU64 :: Γ)
        (.fst (.snd (.fst .v0))) (.len (.fst (.snd (.snd (.fst .v0))))) (.snd .v0)
        (.cons (chv, epv) ρ0) (Bc := 0) (Bl := 0) (Be := 0)
        ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
      exact ⟨heidx.1, heidx.2, fun _ _ => trivial⟩)
    ret_none_sessOK
    ?_
    (by omega)
  -- 4. bind prepE
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun (ρ2 : Env (liftCtx (Pt := Pt) (.nat :: .prod EChainT EU64 :: Γ)))
        (prep : (liftTy (Pt := Pt) (.prod EU64 (.prod (.list ELinkT) .nat))).denote) =>
      PreChainWF ℓ w Pt (envHd (envTl ρ2)).1 ∧
      LinksInv (envHd (envTl ρ2)).1 prep.2.1)
    (B₁ := 2 ^ 22) (B₂ := w + 2 ^ 30)
    ?_
    ?_
    (by omega)
  · -- Proof of prepE
    let condPrep := liftE2E (e2ePureOp .u64Eq (.pair (.fst (.snd (.snd (.snd (.snd (.fst .v1)))))) (.snd .v1)) :
      Expr _ (.nat :: .prod EChainT EU64 :: Γ) .bool)
    let brPrepT := liftE2E (.pair (.fst (.snd (.snd (.snd (.snd (.fst .v1))))))
      (.pair (.fst (.snd (.snd (.fst .v1)))) .v0) :
      Expr _ (.nat :: .prod EChainT EU64 :: Γ) (.prod EU64 (.prod (.list ELinkT) .nat)))
    let brPrepF := liftE2E (.letE (.sub .v0 (.nat 1)) (.letE (.sub .v1 .v0) (.pair (.snd .v3) (.pair
            (linksClearSendPrefixExpr .v0 (listDropExpr 4 .v1 (.fst (.snd (.snd (.fst .v3))))))
            .v0))) :
      Expr _ (.nat :: .prod EChainT EU64 :: Γ) (.prod EU64 (.prod (.list ELinkT) .nat)))
    refine liftSessReC_ret_qFree_sessOK (by omega) A WD
      (by
        dsimp only [liftExpr, qFree, e2ePureOp, liftOpExpr, liftPureOpExpr, sessPureOp]
        rw [qFree_lift_linksClearSendPrefixExpr (W := W) (n := .v0)
              (l := listDropExpr 4 .v1 (.fst (.snd (.snd (.fst .v3))))) rfl
              (by simp only [listDropExpr, liftExpr, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Bool.and_self])]
        rfl)
      (fun ρ2 _ hρ2 => ?_) (fun ρ2 hp2 hρ2 => ?_) (fun ρ2 _ hρ2 => ?_)
    · rcases ρ2 with (_ | ⟨ei0, _ | ⟨⟨chv, epv⟩, ρ0⟩⟩)
      let ρ2' : Env (liftCtx (Pt := Pt) (.nat :: .prod EChainT EU64 :: Γ)) := .cons ei0 (.cons (chv, epv) ρ0)
      have heqOp := sessPureScalar_ok hw64 hw192 qc .u64Eq
        (liftE2E (.pair (.fst (.snd (.snd (.snd (.snd (.fst .v1)))))) (.snd .v1) :
          Expr _ (.nat :: .prod EChainT EU64 :: Γ) (.prod EU64 EU64)))
        ρ2' (Ba := 0) ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
      refine exprFitsW_ite heqOp.1 (fun _ => ⟨trivial, trivial, trivial⟩) (fun _ => ?_)
      let ρ3 : Env (liftCtx (Pt := Pt) (.nat :: .nat :: .prod EChainT EU64 :: Γ)) :=
        Env.cons ((liftE2E (.sub .v0 (.nat 1) : Expr _ (.nat :: .prod EChainT EU64 :: Γ) .nat)).eval ρ2') ρ2'
      let ρ4 : Env (liftCtx (Pt := Pt) (.nat :: .nat :: .nat :: .prod EChainT EU64 :: Γ)) :=
        Env.cons ((liftE2E (.sub .v1 .v0 : Expr _ (.nat :: .nat :: .prod EChainT EU64 :: Γ) .nat)).eval ρ3) ρ3
      have hρ4 : EnvFitsW w (aEnc ℓ Pt) ρ4 :=
        ⟨lt_of_le_of_lt (Nat.sub_le ei0 _) hρ2.1, lt_of_le_of_lt (Nat.sub_le ei0 1) hρ2.1, hρ2⟩
      have hdrop := lift_listDropExpr_ok hw64 qc (Γ := .nat :: .nat :: .nat :: .prod EChainT EU64 :: Γ)
        4 (by norm_num) .v1 (.fst (.snd (.snd (.fst .v3)))) ρ4 hρ4
        (Bn := 0) (Bl := 0) ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
      have hclr := lift_linksClearSendPrefixExpr_ok hw64 hw192 qc
        (Γ := .nat :: .nat :: .nat :: .prod EChainT EU64 :: Γ)
        .v0 (listDropExpr 4 .v1 (.fst (.snd (.snd (.fst .v3))))) ρ4
        (Bn := 0) (Bl := 0) ⟨trivial, le_rfl⟩ ⟨hdrop.1, hdrop.2.2.2.2⟩
      exact ⟨⟨trivial, h1Fits⟩, ⟨trivial, trivial⟩, trivial, hclr.1, trivial⟩
    · rcases ρ2 with (_ | ⟨ei0, _ | ⟨⟨chv, epv⟩, ρ0⟩⟩)
      have hchWF : PreChainWF ℓ w Pt chv := hp2.1.1.1.2
      simp only [envHd, envTl] at hchWF ⊢
      refine ⟨hchWF, ?_⟩
      let ρ2' : Env (liftCtx (Pt := Pt) (.nat :: .prod EChainT EU64 :: Γ)) := .cons ei0 (.cons (chv, epv) ρ0)
      exact expr_ite_eval_cases (t := liftTy (Pt := Pt) (.prod EU64 (.prod (.list ELinkT) .nat)))
        condPrep brPrepT brPrepF ρ2' (fun v => LinksInv chv v.2.1)
        (fun _ => by
          dsimp only [brPrepT, liftE2E, ρ2', Expr.v0, Expr.v1, liftExpr, liftVar, Expr.eval]
          exact ⟨le_rfl, fun lk' hlk' d hd =>
            link_next_layEnc_le hchWF.2.1 (List.mem_of_mem_take hlk') hd⟩)
        (fun _ => by
          let ρ3 : Env (liftCtx (Pt := Pt) (.nat :: .nat :: .prod EChainT EU64 :: Γ)) :=
            Env.cons ((liftE2E (.sub .v0 (.nat 1) : Expr _ (.nat :: .prod EChainT EU64 :: Γ) .nat)).eval ρ2') ρ2'
          let ρ4 : Env (liftCtx (Pt := Pt) (.nat :: .nat :: .nat :: .prod EChainT EU64 :: Γ)) :=
            Env.cons ((liftE2E (.sub .v1 .v0 : Expr _ (.nat :: .nat :: .prod EChainT EU64 :: Γ) .nat)).eval ρ3) ρ3
          have hρ4 : EnvFitsW w (aEnc ℓ Pt) ρ4 :=
            ⟨lt_of_le_of_lt (Nat.sub_le ei0 _) hρ2.1, lt_of_le_of_lt (Nat.sub_le ei0 1) hρ2.1, hρ2⟩
          have hdrop := lift_listDropExpr_ok hw64 qc (Γ := .nat :: .nat :: .nat :: .prod EChainT EU64 :: Γ)
            4 (by norm_num) .v1 (.fst (.snd (.snd (.fst .v3)))) ρ4 hρ4
            (Bn := 0) (Bl := 0) ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
          have hclr := lift_linksClearSendPrefixExpr_ok hw64 hw192 qc
            (Γ := .nat :: .nat :: .nat :: .prod EChainT EU64 :: Γ)
            .v0 (listDropExpr 4 .v1 (.fst (.snd (.snd (.fst .v3))))) ρ4
            (Bn := 0) (Bl := 0) ⟨trivial, le_rfl⟩ ⟨hdrop.1, hdrop.2.2.2.2⟩
          have hlA_ev : (liftE2E (.fst (.snd (.snd (.fst .v3))) : Expr _
              (.nat :: .nat :: .nat :: .prod EChainT EU64 :: Γ) (.list ELinkT))).eval ρ4 =
              chv.2.2.1 := rfl
          have hdropIo : (((liftE2E (listDropExpr (Γ := .nat :: .nat :: .nat :: .prod EChainT EU64 :: Γ)
              4 .v1 (.fst (.snd (.snd (.fst .v3)))))).eval ρ4).map
              (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum ≤
              (chv.2.2.1.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum := by
            have h4le : ((chv.2.2.1.take 4).length) ≤ 4 := List.length_take_le 4 _
            have hdropTake := lift_listDropExpr_ok hw64 qc (Γ := .nat :: .nat :: .nat :: .prod EChainT EU64 :: Γ)
              4 (by norm_num) .v1 (.take (.nat 4) (.fst (.snd (.snd (.fst .v3))))) ρ4 hρ4
              (Bn := 0) (Bl := 0) ⟨trivial, le_rfl⟩
              ⟨⟨fits_of_lt_2pow64 hw64 (by norm_num), trivial⟩, le_rfl⟩
            have heqDrop : (liftE2E (listDropExpr (Γ := .nat :: .nat :: .nat :: .prod EChainT EU64 :: Γ)
                4 .v1 (.fst (.snd (.snd (.fst .v3)))))).eval ρ4 =
              (liftE2E (listDropExpr (Γ := .nat :: .nat :: .nat :: .prod EChainT EU64 :: Γ)
                4 .v1 (.take (.nat 4) (.fst (.snd (.snd (.fst .v3))))))).eval ρ4 :=
              lift_listDropExpr_take_eval_eq (Pt := Pt) 4 .v1 (.fst (.snd (.snd (.fst .v3)))) ρ4
            have htkEv : (liftE2E (.take (.nat 4) (.fst (.snd (.snd (.fst .v3)))) : Expr _
                (.nat :: .nat :: .nat :: .prod EChainT EU64 :: Γ) (.list ELinkT))).eval ρ4 =
                chv.2.2.1.take 4 := rfl
            have hdeq := hdropTake.2.2.2.1 (by rw [htkEv]; exact h4le)
            rw [heqDrop, hdeq, htkEv]
            exact (list_sum_drop_le _ _ _).trans (list_sum_take_le _ 4 _)
          dsimp only [brPrepF, liftE2E]
          rw [lift_let2_pair3_snd_fst_eval_eq]
          change LinksInv chv ((liftE2E (linksClearSendPrefixExpr .v0
            (listDropExpr 4 .v1 (.fst (.snd (.snd (.fst .v3))))))).eval ρ4)
          refine ⟨hclr.2.1.trans hdropIo, fun lk' hlk' d hd => ?_⟩
          obtain ⟨lk, hlk, hcases⟩ := hclr.2.2.1 lk' (List.mem_of_mem_take hlk')
          have hlkDrop := hdrop.2.1 lk (List.mem_of_mem_take hlk)
          rw [hlA_ev] at hlkDrop
          have hlkCh : lk ∈ chv.2.2.1 := List.mem_of_mem_take hlkDrop
          rcases hcases with rfl | rfl
          · exact link_next_layEnc_le hchWF.2.1 hlkCh hd
          · rcases lk with ⟨s?, r?⟩
            cases s? with
            | none => cases hd
            | some d0 =>
                rcases d0 with ⟨ctr0, next0, entries0, tail0⟩
                dsimp only [clearLinkSendNext, Option.map] at hd
                injection hd with hd'
                subst hd'
                rw [aEnc_bytes_length]
                norm_num)
    · rcases ρ2 with (_ | ⟨ei0, _ | ⟨⟨chv, epv⟩, ρ0⟩⟩)
      let ρ2' : Env (liftCtx (Pt := Pt) (.nat :: .prod EChainT EU64 :: Γ)) := .cons ei0 (.cons (chv, epv) ρ0)
      have heqOp := sessPureScalar_ok hw64 hw192 qc .u64Eq
        (liftE2E (.pair (.fst (.snd (.snd (.snd (.snd (.fst .v1)))))) (.snd .v1) :
          Expr _ (.nat :: .prod EChainT EU64 :: Γ) (.prod EU64 EU64)))
        ρ2' (Ba := 0) ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
      refine (exprWork_ite_le heqOp.2 (Nat.zero_le (2 ^ 21)) ?_).trans (by norm_num)
      let ρ3 : Env (liftCtx (Pt := Pt) (.nat :: .nat :: .prod EChainT EU64 :: Γ)) :=
        Env.cons ((liftE2E (.sub .v0 (.nat 1) : Expr _ (.nat :: .prod EChainT EU64 :: Γ) .nat)).eval ρ2') ρ2'
      let ρ4 : Env (liftCtx (Pt := Pt) (.nat :: .nat :: .nat :: .prod EChainT EU64 :: Γ)) :=
        Env.cons ((liftE2E (.sub .v1 .v0 : Expr _ (.nat :: .nat :: .prod EChainT EU64 :: Γ) .nat)).eval ρ3) ρ3
      have hρ4 : EnvFitsW w (aEnc ℓ Pt) ρ4 :=
        ⟨lt_of_le_of_lt (Nat.sub_le ei0 _) hρ2.1, lt_of_le_of_lt (Nat.sub_le ei0 1) hρ2.1, hρ2⟩
      have hdrop := lift_listDropExpr_ok hw64 qc (Γ := .nat :: .nat :: .nat :: .prod EChainT EU64 :: Γ)
        4 (by norm_num) .v1 (.fst (.snd (.snd (.fst .v3)))) ρ4 hρ4
        (Bn := 0) (Bl := 0) ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
      have hclr := lift_linksClearSendPrefixExpr_ok hw64 hw192 qc
        (Γ := .nat :: .nat :: .nat :: .prod EChainT EU64 :: Γ)
        .v0 (listDropExpr 4 .v1 (.fst (.snd (.snd (.fst .v3))))) ρ4
        (Bn := 0) (Bl := 0) ⟨trivial, le_rfl⟩ ⟨hdrop.1, hdrop.2.2.2.2⟩
      exact (Nat.add_le_add (Nat.zero_le 0) (Nat.add_le_add (Nat.zero_le 0) (Nat.add_le_add (Nat.zero_le 0)
            (Nat.add_le_add hclr.2.2.2 (Nat.zero_le 0))))).trans (by norm_num)
  · -- 5. caseOpt (listGetExpr 4 ...)
    refine liftSessReC_caseOpt_qFree_sessOK (by omega)
      (Qa := fun (ρ3 : Env (liftCtx (Pt := Pt)
          (.prod EU64 (.prod (.list ELinkT) .nat) :: .nat :: .prod EChainT EU64 :: Γ))) lk =>
        lk ∈ (envHd ρ3).2.1.take 4)
      (Be := 0) (Bn := w + 2 ^ 30)
      (by simp only [listGetExpr, liftExpr, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Bool.and_self])
      (fun ρ3 _ _ => by
        have hg := lift_listGetExpr_ok hw64 qc
          (Γ := .prod EU64 (.prod (.list ELinkT) .nat) :: .nat :: .prod EChainT EU64 :: Γ)
          4 (by norm_num) (.snd (.snd .v0)) (.fst (.snd .v0)) ρ3 (Bi := 0) (Bl := 0)
          ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
        rcases ρ3 with (_ | ⟨_, _⟩)
        exact ⟨hg.1, hg.2.2, fun v hv => by
          have hm := hg.2.1 v hv
          simpa only [Expr.v0, liftExpr, liftVar, Expr.eval, Env.get_cons_zero, envHd] using hm⟩)
      ret_none_sessOK
      ?_
      (by omega)
    -- 6. caseOpt (.fst .v0)
    refine liftSessReC_caseOpt_qFree_sessOK (by omega)
      (Qa := fun (ρ4 : Env (liftCtx (Pt := Pt)
          (ELinkT :: .prod EU64 (.prod (.list ELinkT) .nat) :: .nat :: .prod EChainT EU64 :: Γ)))
          dv =>
        (envHd ρ4).1 = some dv ∧ (aEnc ℓ Pt (.bytes 32) dv.2.1).length ≤ 2 ^ 23)
      (Be := 0) (Bn := w + 2 ^ 30) rfl
      (fun ρ4 hp4 _ => by
        rcases ρ4 with (_ | ⟨lkv, _ | ⟨prep, _ | ⟨ei0, _ | ⟨⟨chv, epv⟩, _⟩⟩⟩⟩)
        refine ⟨trivial, le_rfl, fun dv hdv => ?_⟩
        simp only [Expr.v0, liftExpr, liftVar, Expr.eval, Env.get_cons_zero] at hdv
        exact ⟨hdv, hp4.1.1.2.2.2 lkv hp4.2 dv hdv⟩)
      ret_none_sessOK
      ?_
      (by omega)
    -- 7. bind spqrChainNextKey
    refine liftSessReC_bind_sessOK (by omega)
      (R := fun _ (res : Bool × Option (Bytes × BitVec 32 × BitVec 256)) =>
        ∀ out, res.2 = some out → out.1.length ≤ 120)
      (B₁ := w + 2 ^ 30) (B₂ := 0)
      ?_
      ?_
      (by omega)
    · have ha : SessOK w (aEnc ℓ Pt) A WD
          (fun ρ5 : Env (liftCtx (Pt := Pt) (EDirT :: ELinkT :: .prod EU64 (.prod (.list ELinkT) .nat) ::
                .nat :: .prod EChainT EU64 :: Γ)) =>
            (aEnc ℓ Pt (.bytes 32) (envHd ρ5).2.1).length ≤ 2 ^ 23)
          ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (.pair (.fst (.snd .v0)) (.fst .v0))))
          (fun _ va =>
            (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (AtomicSpqrKemOp.spqrChainNextKey.dom ℓ Pt) (noTbl_of_check _ rfl))
              va).length ≤ 2 ^ 23 + 32) 0 := by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) _ rfl]
        refine SessOK.ret A WD (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ5 hp5 _ => ?_) (fun _ _ _ => le_rfl)
        rcases ρ5 with (_ | ⟨dv, _⟩)
        have hn := hp5
        simp only [envHd] at hn
        have hc : (aEnc ℓ Pt .u32 dv.1).length = 32 := encode_bv_length dv.1
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero]
        rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_base, layEnc_sLayPt_base, List.length_append, hc]
        omega
      let K0 := sLayPtK (AtomicSpqrKemOp.spqrChainNextKey.cod ℓ Pt)
      have hK0 : K0 ≤ 800 := by dsimp only [K0, AtomicSpqrKemOp.cod, U32, BV256, B, sLayPtK]; norm_num
      have hcap : sessOpAnsCap ℓ (.spqr .spqrChainNextKey) = 1024 := rfl
      have hbd : 0 + 97 * (24 + (2 ^ 23 + 32)) +
          (K0 + 2) * sessOpAnsCap ℓ (.spqr .spqrChainNextKey) + K0 + w + 33000 ≤ w + 2 ^ 30 := by
        rw [hcap]
        have hm : (K0 + 2) * 1024 ≤ 802 * 1024 := Nat.mul_le_mul_right 1024 (by omega)
        have h23 : (2 ^ 23 : ℕ) = 8388608 := by norm_num
        have h30 : (2 ^ 30 : ℕ) = 1073741824 := by norm_num
        omega
      let nkArgE : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT))
          (EDirT :: ELinkT :: .prod EU64 (.prod (.list ELinkT) .nat) :: .nat :: .prod EChainT EU64 :: Γ)
          (.prod (EB 32) EU32) :=
        .pair (.fst (.snd .v0)) (.fst .v0)
      change SessOK w (aEnc ℓ Pt) A WD _
        ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (sessSpqrKemOp .spqrChainNextKey (liftE2E nkArgE)))
        _ (w + 2 ^ 30)
      exact SessOK.conseq
        (liftSessReE_spqrOp_lay_crypto_sessOK hw64 hPt hℓ A qc hCrypto .spqrChainNextKey (2 ^ 23 + 32) ha)
        (fun _ hp5 => hp5.2.2)
        (fun _ res _ hres out hout => by
          have hlay := hres.2.1
          rcases res with ⟨okB, res?⟩
          dsimp only at hout; subst hout
          rcases out with ⟨next', idx, mkBv⟩
          have hn : (aEnc ℓ Pt (.bytes 32) next').length = 9 * next'.length + 1 := aEnc_bytes_length ℓ Pt 32 next'
          have hi : (aEnc ℓ Pt .u32 idx).length = 32 := encode_bv_length idx
          have hm : (aEnc ℓ Pt .bv256 mkBv).length = 256 := encode_bv_length mkBv
          rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
            layEnc_sLayPt_bool, layEnc_sLayPt_opt_some _ (noTbl_of_check _ rfl),
            layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
            layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
            layEnc_sLayPt_base, layEnc_sLayPt_base, layEnc_sLayPt_base, hcap] at hlay
          simp only [List.length_append, List.length_singleton, List.length_cons, hn, hi, hm] at hlay
          dsimp only
          omega)
        (by simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact hbd)
    · -- 8. caseOpt (.snd .v0) -> finalSomeE
      refine liftSessReC_caseOpt_qFree_sessOK (by omega)
        (Qa := fun _ (out : Bytes × BitVec 32 × BitVec 256) => out.1.length ≤ 120)
        (Be := 0) (Bn := 0) rfl
        (fun ρ6 hp6 _ => by
          rcases ρ6 with (_ | ⟨res, _⟩)
          exact ⟨trivial, le_rfl, fun out hout => by
            simp only [Expr.v0, liftExpr, liftVar, Expr.eval, Env.get_cons_zero] at hout
            exact hp6.2 out hout⟩)
        ret_none_sessOK
        ?_
        (by omega)
      refine liftSessReC_ret_qFree_sessOK (by omega) A WD
        (by
          dsimp only [liftExpr, qFree]
          simp only [listSetExpr, liftExpr, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v6, Bool.and_self])
        (fun ρ7 _ _ => by
          have hset := lift_listSetExpr_ok hw64 qc
            (Γ := .prod (EB 32) (.prod EU32 EBV256) :: .prod .bool (.opt (.prod (EB 32) (.prod EU32 EBV256))) ::
              EDirT :: ELinkT ::
              .prod EU64 (.prod (.list ELinkT) .nat) ::
              .nat :: .prod EChainT EU64 :: Γ)
            4 (by norm_num) (.snd (.snd .v4))
            (.pair (.some (.pair (.fst (.snd .v0)) (.pair (.fst .v0) (.snd (.snd .v2))))) (.snd .v3))
            (.fst (.snd .v4)) ρ7 (Bi := 0) (Bv := 0) (Bl := 0)
            ⟨trivial, le_rfl⟩ ⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, le_rfl⟩ ⟨trivial, le_rfl⟩
          exact ⟨⟨trivial, trivial, hset.1, trivial, trivial, trivial⟩, trivial⟩)
        (fun ρ7 hp7 hρ7 out hout => by
          rcases ρ7 with (_ | ⟨⟨next', idx, mkBv⟩, _ | ⟨res7, _ | ⟨dv, _ | ⟨lkv,
            _ | ⟨⟨sendEp1, lks2, ei1⟩, _ | ⟨ei0, _ | ⟨⟨chv, epv⟩, ρ0⟩⟩⟩⟩⟩⟩⟩)
          let Γ7 : List (Ty (e2eSig ℓ)) := .prod (EB 32) (.prod EU32 EBV256) ::
            .prod .bool (.opt (.prod (EB 32) (.prod EU32 EBV256))) ::
            EDirT :: ELinkT :: .prod EU64 (.prod (.list ELinkT) .nat) ::
            .nat :: .prod EChainT EU64 :: Γ
          let ρ7' : Env (liftCtx (Pt := Pt) Γ7) :=
            .cons (next', (idx, mkBv)) (.cons res7 (.cons dv (.cons lkv
              (.cons (sendEp1, (lks2, ei1)) (.cons ei0 (.cons (chv, epv) ρ0))))))
          rw [lift_some_chain6_eval_eq] at hout
          have hset := lift_listSetExpr_ok hw64 qc (Γ := Γ7) 4 (by norm_num) (.snd (.snd .v4))
            (.pair (.some (.pair (.fst (.snd .v0)) (.pair (.fst .v0) (.snd (.snd .v2))))) (.snd .v3))
            (.fst (.snd .v4)) ρ7' (Bi := 0) (Bv := 0) (Bl := 0)
            ⟨trivial, le_rfl⟩ ⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, le_rfl⟩ ⟨trivial, le_rfl⟩
          have hlksFit0 : ValFitsW w (aEnc ℓ Pt) (.list spqrEpochLinkT) _ :=
            exprFitsW_val w (aEnc ℓ Pt) _ ρ7' hρ7 hset.1
          have hsetIo := hset.2.2.2.1
          have hvalEv : (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam)
              (.pair (.some (.pair (.fst (.snd .v0)) (.pair (.fst .v0) (.snd (.snd .v2))))) (.snd .v3) :
                Expr _ Γ7 ELinkT)).eval ρ7' =
              (some (idx, (next', dv.2.2)), lkv.2) := rfl
          have hlksEv : (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam)
              (.fst (.snd .v4) : Expr _ Γ7 (.list ELinkT))).eval ρ7' = lks2 := rfl
          rw [hvalEv, hlksEv] at hsetIo
          have he1 : (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam)
              (.fst (.fst .v6) : Expr _ Γ7 EU32)).eval ρ7' = chv.1 := rfl
          have he2 : (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam)
              (.fst (.snd (.fst .v6)) : Expr _ Γ7 EU64)).eval ρ7' = chv.2.1 := rfl
          have he4 : (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam)
              (.fst (.snd (.snd (.snd (.fst .v6)))) : Expr _ Γ7 (EB 32))).eval ρ7' =
              chv.2.2.2.1 := rfl
          have he5 : (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam)
              (.fst .v4 : Expr _ Γ7 EU64)).eval ρ7' = sendEp1 := rfl
          have he6 : (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam)
              (.snd (.snd (.snd (.snd (.snd (.fst .v6))))) : Expr _ Γ7
                  (.opt Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrParamsT))).eval
              ρ7' = chv.2.2.2.2.2 := rfl
          rw [he1, he2, he4, he5, he6] at hout
          generalize (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam)
            (listSetExpr (Γ := Γ7) 4 (.snd (.snd .v4))
              (.pair (.some (.pair (.fst (.snd .v0)) (.pair (.fst .v0) (.snd (.snd .v2))))) (.snd .v3))
              (.fst (.snd .v4)))).eval ρ7' = newLks at hlksFit0 hsetIo hout
          injection hout with hout'
          have houtEq : out.1 = (chv.1, (chv.2.1, (newLks, (chv.2.2.2.1, (sendEp1, chv.2.2.2.2.2))))) :=
            (congrArg Prod.fst hout').symm
          rw [houtEq]
          have hchWF : PreChainWF ℓ w Pt chv := hp7.1.1.1.1.1.1.1.2.1
          have hlksIo : (lks2.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum ≤
              (chv.2.2.1.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum :=
            hp7.1.1.1.1.1.1.1.2.2.1
          have hlkMem : lkv ∈ lks2.take 4 := hp7.1.1.1.1.1.2
          have hlkEq : lkv.1 = some dv := hp7.1.1.1.2.1
          have hnextLen : next'.length ≤ 120 := hp7.2
          refine ⟨⟨hchWF.1.1, hchWF.1.2.1, hlksFit0, hchWF.1.2.2.2.1,
            valFitsW_bv64 hw64 sendEp1, hchWF.1.2.2.2.2.2⟩, ?_⟩
          have hchIo := hchWF.2.2
          have hlkIoLe : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io lkv ≤
              (chv.2.2.1.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum :=
            (list_mem_sum_le _ (lks2.take 4) hlkMem).trans ((list_sum_take_le _ 4 lks2).trans hlksIo)
          have hvalIo : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (some (idx, (next', dv.2.2)), lkv.2) ≤
              (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io lkv + 10 := by
            rcases lkv with ⟨s?, r?⟩
            dsimp only at hlkEq; subst hlkEq
            rcases dv with ⟨ctr0, next0, entries0, tail0⟩
            dsimp only
            simp only [spqrEpochLinkT, spqrDirT, Ty.io, U32, B, atomicSig, AtomicSort.io]
            omega
          change (newLks.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum ≤
            ((lks2.take 4).map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum +
              (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (some (idx, (next', dv.2.2)), lkv.2) at hsetIo
          have ht4 := list_sum_take_le (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io 4 lks2
          have hnewLksIo : (newLks.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum ≤
              2 * (chv.2.2.1.map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum + 10 := by
            omega
          rcases chv with ⟨dir, curEp, lks0, nextRoot, sendEp0, params?⟩
          dsimp only at hchIo hnewLksIo ⊢
          change (Ty.prod U32 (.prod U64 (.prod (.list spqrEpochLinkT)
              (.prod (B 32) (.prod U64 (.opt spqrParamsT)))))).io
              (dir, curEp, lks0, nextRoot, sendEp0, params?) ≤ 34000000 at hchIo
          change (Ty.prod U32 (.prod U64 (.prod (.list spqrEpochLinkT)
              (.prod (B 32) (.prod U64 (.opt spqrParamsT)))))).io
              (dir, curEp, newLks, nextRoot, sendEp1, params?) ≤ 70000000
          rw [ty_io_prod, ty_io_u32, ty_io_prod, ty_io_u64, ty_io_prod, ty_io_list,
            ty_io_prod, ty_io_bytes, ty_io_prod, ty_io_u64] at hchIo
          rw [ty_io_prod, ty_io_u32, ty_io_prod, ty_io_u64, ty_io_prod, ty_io_list,
            ty_io_prod, ty_io_bytes, ty_io_prod, ty_io_u64]
          omega)
        (fun ρ7 _ _ => by
          have hset := lift_listSetExpr_ok hw64 qc
            (Γ := .prod (EB 32) (.prod EU32 EBV256) :: .prod .bool (.opt (.prod (EB 32) (.prod EU32 EBV256))) ::
              EDirT :: ELinkT ::
              .prod EU64 (.prod (.list ELinkT) .nat) ::
              .nat :: .prod EChainT EU64 :: Γ)
            4 (by norm_num) (.snd (.snd .v4))
            (.pair (.some (.pair (.fst (.snd .v0)) (.pair (.fst .v0) (.snd (.snd .v2))))) (.snd .v3))
            (.fst (.snd .v4)) ρ7 (Bi := 0) (Bv := 0) (Bl := 0)
            ⟨trivial, le_rfl⟩ ⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, le_rfl⟩ ⟨trivial, le_rfl⟩
          exact (Nat.add_le_add (Nat.add_le_add (Nat.zero_le 0) (Nat.add_le_add (Nat.zero_le 0)
                (Nat.add_le_add hset.2.2.2.2 (Nat.zero_le 0))))
            (Nat.zero_le 0)).trans (by norm_num))

/-- Polymorphic `SessOK` for `liftCompEmpty (spqrRunSendChainComp … vn? ch? epSec? msgEpoch)`:
outputs `PostChainWF` on `some (ch', (idx, mkBv))`. -/
theorem lift_spqrRunSendChainComp_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (vn? : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ (.opt EVnT))
    (ch? : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ (.opt EChainT))
    (epSec? : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ (.opt (.prod EU64 EBV256)))
    (msgEpoch : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ EU64) {Bvn Bch Bep Bmsg : ℕ}
    (hvn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) vn?
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnConstShp (e.eval ρ) ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bvn)
    (hch : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) ch?
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ (∀ ch, e.eval ρ = some ch → PreChainWF ℓ w Pt ch) ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bch)
    (hep : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) epSec?
      exprFitsW w (aEnc ℓ Pt) e ρ ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bep)
    (hmsg : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) msgEpoch
      exprFitsW w (aEnc ℓ Pt) e ρ ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bmsg)
    (hqvn : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) vn?) = true)
    (hqch : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) ch?) = true)
    (hqep : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) epSec?) = true)
    (hqmsg : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) msgEpoch) = true) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega))
        ((liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)) (spqrRunSendChainComp (emptyE2EIface (withAtomicSmp I)) vn? ch? epSec? msgEpoch)))
      (fun _ y => ∀ out, y = some out → PostChainWF ℓ w Pt out.1)
      (Bvn + Bch + Bep + Bmsg + 3 * w + 2 ^ 38) := by
  have hqargs : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (.pair (.pair vn? ch?) (.pair epSec? msgEpoch))) = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hqvn, hqch⟩, Bool.and_eq_true_iff.mpr ⟨hqep, hqmsg⟩⟩
  let argsT : Ty (e2eSig ℓ) := .prod (.prod (.opt EVnT) (.opt EChainT)) (.prod (.opt (.prod EU64 EBV256)) EU64)
  have hlcBind : ∀ {Δ a b} (c : Comp ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT))
      (emptyE2EIface (withAtomicSmp I)) Δ a) (k : Comp _ _ (a :: Δ) b),
      liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.bind c k) =
        .bind (liftCompEmpty c) (liftCompEmpty k) := fun _ _ => rfl
  have hlcRet : ∀ {Δ a} (x : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Δ a),
      (liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)) (.ret x) =
        .ret (liftExpr x) := fun _ => rfl
  have hlcOpt : ∀ {Δ a b} (x : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Δ (.opt a))
      (n : Comp _ (emptyE2EIface (withAtomicSmp I)) Δ b) (s : Comp _ _ (a :: Δ) b),
      liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.caseOpt x n s) =
        .caseOpt (liftExpr x) (liftCompEmpty n) (liftCompEmpty s) := fun _ _ _ => rfl
  have hlcIte : ∀ {Δ a} (x : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Δ .bool)
      (c d : Comp _ (emptyE2EIface (withAtomicSmp I)) Δ a),
      liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.ite x c d) =
        .ite (liftExpr x) (liftCompEmpty c) (liftCompEmpty d) := fun _ _ _ => rfl
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  dsimp only [spqrRunSendChainComp]
  rw [hlcBind, hlcRet, hlcBind, hlcOpt, hlcRet, hlcBind, hlcOpt, hlcRet, hlcIte, hlcRet]
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (a : (liftTy (Pt := Pt) argsT).denote) =>
      Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnConstShp a.1.1 ∧
        (∀ ch, a.1.2 = some ch → PreChainWF ℓ w Pt ch))
    (B₁ := Bvn + Bch + Bep + Bmsg) (B₂ := 3 * w + 2 ^ 38)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD hqargs
      (fun ρ hp hρ => ⟨⟨(hvn ρ hp hρ).1, (hch ρ hp hρ).1⟩, (hep ρ hp hρ).1, (hmsg ρ hp hρ).1⟩)
      (fun ρ hp hρ => ⟨(hvn ρ hp hρ).2.1, (hch ρ hp hρ).2.1⟩)
      (fun ρ hp hρ => by
        have h1 := (hvn ρ hp hρ).2.2; have h2 := (hch ρ hp hρ).2.2
        have h3 := (hep ρ hp hρ).2; have h4 := (hmsg ρ hp hρ).2
        dsimp only [WD] at *
        change (exprWork _ _ ρ + exprWork _ _ ρ) + (exprWork _ _ ρ + exprWork _ _ ρ) ≤ _
        omega))
    ?_
    (by omega)
  refine liftSessReC_bind_sessOK (by omega) (R := fun _ y => ∀ ch, y = some ch → PreChainWF ℓ w Pt ch)
    (B₁ := w + 2 ^ 36) (B₂ := 2 * w + 2 ^ 37 + 2 ^ 32)
    (SessOK.conseq (lift_spqrResolveChainComp_sessOK hw64 hPt hℓ A qc hCrypto (Γ := argsT :: Γ)
        (.fst (.fst .v0)) (.snd (.fst .v0)) (Bvn := 0) (Bch := 0)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with (_ | ⟨a, _⟩)
          simp only [Expr.v0, liftExpr, liftVar, Expr.eval, Env.get_cons_zero]
          exact ⟨trivial, hp1.2.1, le_rfl⟩)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with (_ | ⟨a, _⟩)
          simp only [Expr.v0, liftExpr, liftVar, Expr.eval, Env.get_cons_zero]
          exact ⟨trivial, hp1.2.2, le_rfl⟩)
        rfl rfl)
      (fun _ hp => hp) (fun _ _ _ h => h) (by omega))
    ?_
    (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK (by omega)
    (Qa := fun _ ch => PreChainWF ℓ w Pt ch) (Be := 0) (Bn := 2 * w + 2 ^ 37 + 2 ^ 32) rfl
    (fun ρ2 hp2 _ => by
      rcases ρ2 with (_ | ⟨_, _⟩)
      exact ⟨trivial, le_rfl, fun ch hch => by
        simp only [Expr.v0, liftExpr, liftVar, Expr.eval, Env.get_cons_zero] at hch
        exact hp2.2 ch hch⟩)
    ret_none_sessOK
    ?_
    (by omega)
  refine liftSessReC_bind_sessOK (by omega) (R := fun _ y => ∀ ch1, y = some ch1 → PreChainWF ℓ w Pt ch1)
    (B₁ := w + 2 ^ 37) (B₂ := w + 2 ^ 32)
    (SessOK.conseq (lift_spqrAddEpochOptComp_sessOK hw64 hPt hℓ A qc hCrypto
        (Γ := EChainT :: .opt EChainT :: argsT :: Γ)
        .v0 (.fst (.snd .v2)) (Bch := 0) (Bep := 0)
        (fun ρ3 hp3 _ => by
          rcases ρ3 with (_ | ⟨_, _⟩)
          simp only [Expr.v0, liftExpr, liftVar, Expr.eval, Env.get_cons_zero]
          exact ⟨trivial, hp3.2, le_rfl⟩)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        rfl rfl)
      (fun _ hp => hp) (fun _ _ _ h => h) (by omega))
    ?_
    (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK (by omega)
    (Qa := fun _ ch1 => PreChainWF ℓ w Pt ch1) (Be := 0) (Bn := w + 2 ^ 32) rfl
    (fun ρ4 hp4 _ => by
      rcases ρ4 with (_ | ⟨_, _⟩)
      exact ⟨trivial, le_rfl, fun ch1 hch1 => by
        simp only [Expr.v0, liftExpr, liftVar, Expr.eval, Env.get_cons_zero] at hch1
        exact hp4.2 ch1 hch1⟩)
    ret_none_sessOK
    ?_
    (by omega)
  refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 500000) (Bt := 500000 + w + 2 ^ 31) rfl
    (fun ρ5 _ _ => by
      have hlit := sessPureScalar_ok hw64 hw192 qc (.u64Lit 0#64) .unit ρ5 (Ba := 0)
        ⟨trivial, le_rfl⟩ (valFitsW_bv64 hw64 _)
      have heqOp := sessPureScalar_ok hw64 hw192 qc .u64Eq
        (.pair (liftExpr (.snd (.snd .v4) :
            Expr _ (EChainT :: .opt EChainT :: EChainT :: .opt EChainT :: argsT :: Γ) EU64))
          (sessPureOp (.u64Lit 0#64) .unit))
        ρ5 (Ba := 250000)
        ⟨⟨trivial, hlit.1⟩, by change 0 + exprWork _ _ ρ5 ≤ 250000; have := hlit.2; omega⟩ trivial
      exact ⟨heqOp.1, heqOp.2⟩)
    ret_none_sessOK
    (SessOK.conseq (lift_spqrChainSendKeyComp_sessOK hw64 hw192 hPt hℓ A qc hCrypto
        (Γ := EChainT :: .opt EChainT :: EChainT :: .opt EChainT :: argsT :: Γ)
        .v0 (e2ePureOp .u64Sub (.pair (.snd (.snd .v4)) (e2ePureOp (.u64Lit 1#64) .unit)))
        (Bch := 0) (Bep := 500000)
        (fun ρ5 hp5 _ => by
          rcases ρ5 with (_ | ⟨_, _⟩)
          simp only [Expr.v0, liftExpr, liftVar, Expr.eval, Env.get_cons_zero]
          exact ⟨trivial, hp5.1.2, le_rfl⟩)
        (fun ρ5 _ _ => by
          have hlit := sessPureScalar_ok hw64 hw192 qc (.u64Lit 1#64) .unit ρ5 (Ba := 0)
            ⟨trivial, le_rfl⟩ (valFitsW_bv64 hw64 _)
          have hsub := sessPureScalar_ok hw64 hw192 qc .u64Sub
            (.pair (liftExpr (.snd (.snd .v4) :
                Expr _ (EChainT :: .opt EChainT :: EChainT :: .opt EChainT :: argsT :: Γ) EU64))
              (sessPureOp (.u64Lit 1#64) .unit))
            ρ5 (Ba := 250000)
            ⟨⟨trivial, hlit.1⟩, by change 0 + exprWork _ _ ρ5 ≤ 250000; have := hlit.2; omega⟩
            (valFitsW_bv64 hw64 _)
          exact ⟨hsub.1, hsub.2⟩)
        rfl rfl)
      (fun _ hp => hp) (fun _ _ _ h => h) (by omega))
    (by omega)

/-- Polymorphic `SessOK` for `liftCompEmpty (spqrSendComp … e)`: accepts any `pq` with
`pq.length ≤ 3600000` (which covers `Sat pqShp pq` for `ℓ < 10 ^ 6`) and outputs
`pq'.length ≤ 352000 ∧ pqMsg.length ≤ 96` on `some (pq', (_, pqMsg))`. -/
theorem lift_spqrSendComp_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ (.prod (EB 32) EBV512)) {Be : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let eA := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) e
      exprFitsW w (aEnc ℓ Pt) eA ρ ∧ (eA.eval ρ).1.length ≤ 3600000 ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f eA ρ ≤ Be)
    (hqe : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) e) = true) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega))
        ((liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)) (spqrSendComp (emptyE2EIface (withAtomicSmp I)) e)))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧ out.2.2.length ≤ 96)
      (Be + 4 * w + 2 ^ 39) := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  let braidOutT : Ty (e2eSig ℓ) := .prod (EB 32) (.prod EU64 (.prod (.opt (.prod EU64 EBV256)) (EB 64)))
  have hlcBind : ∀ {Δ a b} (c : Comp ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT))
      (emptyE2EIface (withAtomicSmp I)) Δ a) (k : Comp _ _ (a :: Δ) b),
      liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.bind c k) =
        .bind (liftCompEmpty c) (liftCompEmpty k) := fun _ _ => rfl
  have hlcRet : ∀ {Δ a} (x : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Δ a),
      (liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)) (.ret x) =
        .ret (liftExpr x) := fun _ => rfl
  have hlcOpt : ∀ {Δ a b} (x : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Δ (.opt a))
      (n : Comp _ (emptyE2EIface (withAtomicSmp I)) Δ b) (s : Comp _ _ (a :: Δ) b),
      liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.caseOpt x n s) =
        .caseOpt (liftExpr x) (liftCompEmpty n) (liftCompEmpty s) := fun _ _ _ => rfl
  dsimp only [spqrSendComp, spqrBraidSendC]
  rw [hlcBind, hlcRet, hlcOpt, hlcRet, hlcOpt, hlcRet, hlcBind, hlcRet, hlcOpt, hlcRet,
    hlcBind, hlcOpt, hlcRet, hlcRet]
  -- 1. bind e
  refine liftSessReC_bind_sessOK (by omega) (R := fun _ (p : Bytes × BitVec 512) => p.1.length ≤ 3600000)
    (B₁ := Be) (B₂ := 4 * w + 2 ^ 39)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD hqe (fun ρ hp hρ => (he ρ hp hρ).1)
      (fun ρ hp hρ => (he ρ hp hρ).2.1)
      (fun ρ hp hρ => (he ρ hp hρ).2.2))
    ?_
    (by omega)
  -- 2. caseOpt spqrStateSplit
  refine liftSessReC_caseOpt_qFree_sessOK (by omega) (Qa := fun _ parts => StatePartsWF ℓ w Pt parts)
    (Be := 2 ^ 36) (Bn := 4 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36) rfl
    (fun ρ1 hp1 _ => by
      rcases ρ1 with (_ | ⟨⟨pq, coins⟩, ρ0⟩)
      have hsp := sessPureOp_spqrStateSplit_ok hw64 hw192 hℓ hPt qc
        (liftExpr (.fst .v0 : Expr _ (.prod (EB 32) EBV512 :: Γ) (EB 32)))
        (.cons (pq, coins) ρ0) (Ba := 0)
        ⟨trivial, by
          simp only [Expr.v0, liftExpr, liftVar, Expr.eval, Env.get_cons_zero]
          exact hp1.2, le_rfl⟩
      exact ⟨hsp.1, hsp.2.2, hsp.2.1⟩)
    ret_none_sessOK
    ?_
    (by omega)
  -- 3. caseOpt v1?
  refine liftSessReC_caseOpt_qFree_sessOK (by omega) (Qa := fun _ (v1 : Bytes) => v1.length ≤ 64000)
    (Be := 0) (Bn := 4 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36) rfl
    (fun ρ2 hp2 _ => by
      rcases ρ2 with (_ | ⟨parts, _⟩)
      exact ⟨trivial, le_rfl, fun v1 hv1 => by
        simp only [Expr.v0, liftExpr, liftVar, Expr.eval, Env.get_cons_zero] at hv1
        exact hp2.2.1 v1 hv1⟩)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl (fun ρ2 _ _ => by
        have hnil := sessPureScalar_ok hw64 hw192 qc (.bytesLit 32 []) .unit ρ2 (Ba := 0)
          ⟨trivial, le_rfl⟩ (valFitsW_bytes_of_le hw64 32 [] (Nat.zero_le _))
          (by scalar_io)
          (by
            have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
            simp only [atomicPureOps, AtomicPureOp.cost, hp32]; norm_num)
        exact ⟨hnil.1, trivial, hnil.1⟩)
      (fun _ _ _ out hout => by
        simp only [liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, Expr.eval, eval_sessPureOp,
          AtomicPureOp.eval] at hout
        injection hout with hout'; subst hout'; exact ⟨Nat.zero_le _, Nat.zero_le _⟩)
      (fun ρ2 _ _ => by
        have hnil := sessPureScalar_ok hw64 hw192 qc (.bytesLit 32 []) .unit ρ2 (Ba := 0)
          ⟨trivial, le_rfl⟩ (valFitsW_bytes_of_le hw64 32 [] (Nat.zero_le _))
          (by scalar_io)
          (by
            have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
            simp only [atomicPureOps, AtomicPureOp.cost, hp32]; norm_num)
        have hw0 := hnil.2
        dsimp only [WD, liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, sessPureOp, exprWork] at hw0 ⊢
        omega))
    ?_
    (by omega)
  -- 4. bind spqrBraidSend
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (res : Bool × Option (liftTy (Pt := Pt) braidOutT).denote) =>
      ∀ bo, res.2 = some bo → bo.1.length ≤ 2 ^ 20 ∧ bo.2.2.2.length ≤ 2 ^ 20)
    (B₁ := w + 2 ^ 35) (B₂ := 3 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 27)
    ?_
    ?_
    (by omega)
  · have ha : SessOK w (aEnc ℓ Pt) A WD
        (fun ρ3 : Env (liftCtx (Pt := Pt) (EB 32 :: EPartsT :: .prod (EB 32) EBV512 :: Γ)) =>
          (envHd ρ3).length ≤ 64000)
        ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega))
          ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (.pair .v0 (.snd .v2) :
              Expr _ (EB 32 :: EPartsT :: .prod (EB 32) EBV512 :: Γ) (.prod (EB 32) EBV512))))
        (fun _ va =>
          (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (AtomicSpqrKemOp.spqrBraidSend.dom ℓ Pt) (noTbl_of_check _ rfl))
            va).length ≤ 600000) 0 := by
      rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) _ rfl]
      refine SessOK.ret A WD (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ3 hp3 _ => ?_) (fun _ _ _ => le_rfl)
      rcases ρ3 with (_ | ⟨v1, _ | ⟨_, _ | ⟨⟨_, coins⟩, _⟩⟩⟩)
      have hv1 := hp3
      simp only [envHd] at hv1
      have hb : (aEnc ℓ Pt (.bytes 32) v1).length = 9 * v1.length + 1 := aEnc_bytes_length ℓ Pt 32 v1
      have hc : (aEnc ℓ Pt .bv512 coins).length = 512 := encode_bv_length coins
      simp only [Expr.v0, Expr.v2, liftExpr, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
      rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
        layEnc_sLayPt_base, layEnc_sLayPt_base, List.length_append, hb, hc]
      omega
    let K0 := sLayPtK (AtomicSpqrKemOp.spqrBraidSend.cod ℓ Pt)
    have hK0 : K0 ≤ 2000 := by dsimp only [K0, AtomicSpqrKemOp.cod, U64, BV256, B, sLayPtK]; norm_num
    have hcap : sessOpAnsCap ℓ (.spqr .spqrBraidSend) = 8388608 := by dsimp only [sessOpAnsCap]; norm_num
    have hbd : 0 + 97 * (24 + 600000) +
        (K0 + 2) * sessOpAnsCap ℓ (.spqr .spqrBraidSend) + K0 + w + 33000 ≤ w + 2 ^ 35 := by
      rw [hcap]
      have hm : (K0 + 2) * 8388608 ≤ 2002 * 8388608 := Nat.mul_le_mul_right 8388608 (by omega)
      have h35 : (2 ^ 35 : ℕ) = 34359738368 := by norm_num
      omega
    change SessOK w (aEnc ℓ Pt) A WD _
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (sessSpqrKemOp .spqrBraidSend
          ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (.pair .v0 (.snd .v2) :
              Expr _ (EB 32 :: EPartsT :: .prod (EB 32) EBV512 :: Γ) (.prod (EB 32) EBV512)))))
      _ (w + 2 ^ 35)
    exact SessOK.conseq (liftSessReE_spqrOp_lay_crypto_sessOK hw64 hPt hℓ A qc hCrypto .spqrBraidSend 600000 ha)
      (fun _ hp => hp.2)
      (fun _ res _ hres bo hbo => by
        have hlay := hres.2.1
        rcases res with ⟨okB, bo?⟩
        dsimp only at hbo; subst hbo
        rcases bo with ⟨v1', msgEp, epSec?, sfx⟩
        have hv1' : (aEnc ℓ Pt (.bytes 32) v1').length = 9 * v1'.length + 1 := aEnc_bytes_length ℓ Pt 32 v1'
        have hsfx : (aEnc ℓ Pt (.bytes 64) sfx).length = 9 * sfx.length + 1 := aEnc_bytes_length ℓ Pt 64 sfx
        have h20 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
        rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_bool, layEnc_sLayPt_opt_some _ (noTbl_of_check _ rfl),
          layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_base (b := .bytes 32), layEnc_sLayPt_base (b := .bytes 64), hcap] at hlay
        simp only [List.length_append, List.length_singleton, List.length_cons, hv1', hsfx] at hlay
        dsimp only
        omega)
      (by simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact hbd)
  · -- 5. caseOpt (.snd .v0) -> bind spqrRunSendChainComp -> caseOpt -> joinSomeE
    refine liftSessReC_caseOpt_qFree_sessOK (by omega)
      (Qa := fun _ (bo : (liftTy (Pt := Pt) braidOutT).denote) =>
        bo.1.length ≤ 2 ^ 20 ∧ bo.2.2.2.length ≤ 2 ^ 20)
      (Be := 0) (Bn := 3 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 27) rfl
      (fun ρ4 hp4 _ => by
        rcases ρ4 with (_ | ⟨res, _⟩)
        exact ⟨trivial, le_rfl, fun bo hbo => by
          simp only [Expr.v0, liftExpr, liftVar, Expr.eval, Env.get_cons_zero] at hbo
          exact hp4.2 bo hbo⟩)
      ret_none_sessOK
      ?_
      (by omega)
    refine liftSessReC_bind_sessOK (by omega) (R := fun _ y => ∀ out, y = some out → PostChainWF ℓ w Pt out.1)
      (B₁ := 3 * w + 2 ^ 38) (B₂ := 2 ^ 37 + 2 ^ 27)
      (SessOK.conseq (lift_spqrRunSendChainComp_sessOK hw64 hw192 hPt hℓ A qc hCrypto
          (Γ := braidOutT :: .prod .bool (.opt braidOutT) :: EB 32 :: EPartsT :: .prod (EB 32) EBV512 :: Γ)
          (.fst (.snd .v3)) (.snd (.snd .v3)) (.fst (.snd (.snd .v0))) (.fst (.snd .v0))
          (Bvn := 0) (Bch := 0) (Bep := 0) (Bmsg := 0)
          (fun ρ5 hp5 _ => by
            rcases ρ5 with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨parts, _⟩⟩⟩⟩)
            simp only [Expr.v3, liftExpr, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
            exact ⟨trivial, hp5.1.1.1.1.1.2.2.1, le_rfl⟩)
          (fun ρ5 hp5 _ => by
            rcases ρ5 with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨parts, _⟩⟩⟩⟩)
            simp only [Expr.v3, liftExpr, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
            exact ⟨trivial, hp5.1.1.1.1.1.2.2.2, le_rfl⟩)
          (fun _ _ _ => ⟨trivial, le_rfl⟩)
          (fun _ _ _ => ⟨trivial, le_rfl⟩)
          rfl rfl rfl rfl)
        (fun _ hp => hp) (fun _ _ _ h => h) (by omega))
      ?_
      (by omega)
    refine liftSessReC_caseOpt_qFree_sessOK (by omega)
      (Qa := fun _ (out : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × _) =>
        PostChainWF ℓ w Pt out.1)
      (Be := 0) (Bn := 2 ^ 37 + 2 ^ 27) rfl
      (fun ρ6 hp6 _ => by
        rcases ρ6 with (_ | ⟨_, _⟩)
        exact ⟨trivial, le_rfl, fun out hout => by
          simp only [Expr.v0, liftExpr, liftVar, Expr.eval, Env.get_cons_zero] at hout
          exact hp6.2 out hout⟩)
      ret_none_sessOK
      ?_
      (by omega)
    refine liftSessReC_ret_qFree_sessOK (by omega) A WD rfl
      (fun ρ7 hp7 _ => by
        rcases ρ7 with (_ | ⟨⟨ch', idx, mkBv⟩, _ | ⟨r1, _ | ⟨⟨v1', msgEp, epSec?, sfx⟩,
          _ | ⟨r2, _ | ⟨r3, _ | ⟨parts, ρ0⟩⟩⟩⟩⟩⟩)
        let ρ7' : Env (liftCtx (Pt := Pt)
            (.prod EChainT (.prod EU32 EBV256) :: .opt (.prod EChainT (.prod EU32 EBV256)) ::
              braidOutT :: .prod .bool (.opt braidOutT) :: EB 32 :: EPartsT ::
              .prod (EB 32) EBV512 :: Γ)) :=
          .cons (ch', (idx, mkBv)) (.cons r1 (.cons (v1', (msgEp, (epSec?, sfx)))
            (.cons r2 (.cons r3 (.cons parts ρ0)))))
        have hj := sessPureOp_spqrStateJoin_ok hw64 hw192 qc
          (liftExpr (.pair (.some (.fst .v2)) (.pair (.fst (.snd .v5)) (.some (.fst .v0))) :
            Expr _ (.prod EChainT (.prod EU32 EBV256) :: .opt (.prod EChainT (.prod EU32 EBV256)) ::
              braidOutT :: .prod .bool (.opt braidOutT) :: EB 32 :: EPartsT ::
              .prod (EB 32) EBV512 :: Γ) EPartsT))
          ρ7' (Ba := 0)
          ⟨⟨trivial, trivial, trivial⟩,
           fun v hv => by
             simp only [ρ7', Expr.v2, liftExpr, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hv
             injection hv with hv'; subst hv'; exact hp7.1.1.1.2.1,
           by
             simp only [ρ7', Expr.v5, liftExpr, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
             exact hp7.1.1.1.1.1.1.1.1.2.2.1,
           fun c hc => by
             simp only [ρ7', Expr.v0, liftExpr, liftVar, Expr.eval, Env.get_cons_zero] at hc
             injection hc with hc'; subst hc'; exact hp7.2,
           le_rfl⟩
        have hm := sessPureOp_spqrAssembleMsg_ok hw64 hw192 qc
          (liftExpr (.pair (.fst (.snd .v2)) (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v2)))) :
            Expr _ (.prod EChainT (.prod EU32 EBV256) :: .opt (.prod EChainT (.prod EU32 EBV256)) ::
              braidOutT :: .prod .bool (.opt braidOutT) :: EB 32 :: EPartsT ::
              .prod (EB 32) EBV512 :: Γ) (.prod EU64 (.prod EU32 (EB 64)))))
          ρ7' (Ba := 0)
          ⟨⟨trivial, trivial, trivial⟩,
           by
             simp only [ρ7', Expr.v2, liftExpr, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
             exact hp7.1.1.1.2.2,
           le_rfl⟩
        exact ⟨hj.1, trivial, hm.1⟩)
      (fun _ _ _ out hout => by
        simp only [liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, Expr.eval, eval_sessPureOp] at hout
        injection hout with hout'
        subst hout'
        exact ⟨List.length_take_le (32 * 11000) _, List.length_take_le 96 _⟩)
      (fun ρ7 hp7 _ => by
        rcases ρ7 with (_ | ⟨⟨ch', idx, mkBv⟩, _ | ⟨r1, _ | ⟨⟨v1', msgEp, epSec?, sfx⟩,
          _ | ⟨r2, _ | ⟨r3, _ | ⟨parts, ρ0⟩⟩⟩⟩⟩⟩)
        let ρ7' : Env (liftCtx (Pt := Pt)
            (.prod EChainT (.prod EU32 EBV256) :: .opt (.prod EChainT (.prod EU32 EBV256)) ::
              braidOutT :: .prod .bool (.opt braidOutT) :: EB 32 :: EPartsT ::
              .prod (EB 32) EBV512 :: Γ)) :=
          .cons (ch', (idx, mkBv)) (.cons r1 (.cons (v1', (msgEp, (epSec?, sfx)))
            (.cons r2 (.cons r3 (.cons parts ρ0)))))
        have hj := sessPureOp_spqrStateJoin_ok hw64 hw192 qc
          (liftExpr (.pair (.some (.fst .v2)) (.pair (.fst (.snd .v5)) (.some (.fst .v0))) :
            Expr _ (.prod EChainT (.prod EU32 EBV256) :: .opt (.prod EChainT (.prod EU32 EBV256)) ::
              braidOutT :: .prod .bool (.opt braidOutT) :: EB 32 :: EPartsT ::
              .prod (EB 32) EBV512 :: Γ) EPartsT))
          ρ7' (Ba := 0)
          ⟨⟨trivial, trivial, trivial⟩,
           fun v hv => by
             simp only [ρ7', Expr.v2, liftExpr, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hv
             injection hv with hv'; subst hv'; exact hp7.1.1.1.2.1,
           by
             simp only [ρ7', Expr.v5, liftExpr, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
             exact hp7.1.1.1.1.1.1.1.1.2.2.1,
           fun c hc => by
             simp only [ρ7', Expr.v0, liftExpr, liftVar, Expr.eval, Env.get_cons_zero] at hc
             injection hc with hc'; subst hc'; exact hp7.2,
           le_rfl⟩
        have hm := sessPureOp_spqrAssembleMsg_ok hw64 hw192 qc
          (liftExpr (.pair (.fst (.snd .v2)) (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v2)))) :
            Expr _ (.prod EChainT (.prod EU32 EBV256) :: .opt (.prod EChainT (.prod EU32 EBV256)) ::
              braidOutT :: .prod .bool (.opt braidOutT) :: EB 32 :: EPartsT ::
              .prod (EB 32) EBV512 :: Γ) (.prod EU64 (.prod EU32 (EB 64)))))
          ρ7' (Ba := 0)
          ⟨⟨trivial, trivial, trivial⟩,
           by
             simp only [ρ7', Expr.v2, liftExpr, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
             exact hp7.1.1.1.2.2,
           le_rfl⟩
        have hjw := hj.2.2; have hmw := hm.2.2
        have h37 : (2 ^ 37 : ℕ) = 137438953472 := by norm_num
        have h27 : (2 ^ 27 : ℕ) = 134217728 := by norm_num
        dsimp only [WD, ρ7', liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, sessPureOp,
          Expr.v0, Expr.v2, Expr.v5, liftVar, exprWork] at hjw hmw ⊢
        omega)

/-- Convenience conversion: any `pq'` with `pq'.length ≤ 352000` satisfies
`Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq'`. -/
theorem sat_pqShp_of_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {pq' : Bytes} (hpq' : pq'.length ≤ 352000) :
    Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq' := by
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  dsimp only [B, Sat, atomicSig, AtomicSort.blocks, outerPrimCap]
  simp only [hp32]
  rw [aEnc_bytes_length]
  have h23 : (2 ^ 23 : ℕ) = 8388608 := by norm_num
  exact ⟨by omega, by omega⟩

/-- Polymorphic `SessOK` for `spqrSendAtomicC (withAtomicSmp I) inpE` (`inpE` may contain oracle
queries!). -/
theorem spqrSendAtomicC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (inpE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (.prod (B 32) BV512))
    {Be : ℕ} (he : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) inpE)
      (fun _ p => p.1.length ≤ 3600000) Be) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega)) (spqrSendAtomicC (withAtomicSmp I) inpE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
          Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
          out.2.2.length ≤ 96)
      (Be + 4 * w + 2 ^ 39) := by
  dsimp only [spqrSendAtomicC]
  rw [liftSessReC_bind]
  let body := liftCompEmpty (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)
    (spqrSendComp (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K_ml) (decT := decT) (encT := encT)
      (emptyE2EIface (withAtomicSmp I))
      (Γ := [.prod (EB 32) EBV512]) .v0)
  have hwk : liftSessReC (w := w) C K_ml Dh encPt encT decT lam I (by omega) (wk1Comp (Γ := Γ) body) =
      (liftSessReC (w := w) C K_ml Dh encPt encT decT lam I (by omega) body).renameM
        (fun ⦃_⦄ v => wk1Ren v) := by
    dsimp only [wk1Comp]
    rw [renComp_eq_renameM wk1Ren body, liftSessReC_renameM]
  rw [hwk]
  have hbody0 := lift_spqrSendComp_sessOK hw64 hw192 hPt hℓ A qc hCrypto (Γ := [.prod (EB 32) EBV512])
    (P := fun ρ0 => (envHd ρ0).1.length ≤ 3600000)
    .v0 (Be := 0)
    (fun ρ0 hp0 _ => by rcases ρ0 with (_ | ⟨_, _⟩); exact ⟨trivial, hp0, le_rfl⟩) rfl
  have hbody : SessOK w (aEnc ℓ Pt) A ((spqrSiteD1600 (w := w) (by omega) qc))
      (fun ρ1 : Env (.prod (B 32) BV512 :: Γ) => P (envTl ρ1) ∧ (envHd ρ1).1.length ≤ 3600000)
      (((liftSessReC C K_ml Dh encPt encT decT lam I (by omega)) body).renameM (fun ⦃_⦄ v => wk1Ren v))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
          Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
          out.2.2.length ≤ 96)
      (4 * w + 2 ^ 39) :=
    SessOK.conseq (hbody0.renameM (fun ⦃_⦄ v => wk1Ren v) fun ρ1 hp1 hρ1 => by
      rcases ρ1 with (_ | ⟨x, _⟩)
      exact ⟨.cons x .nil, hp1.2, ⟨hρ1.1, trivial⟩, fun _ v => by rcases v with _ | v' <;> [rfl; nomatch v'],
        fun _ hy out hout =>
          let ⟨h1, h2⟩ := hy out hout
          ⟨h1, sat_pqShp_of_len_le h1, h2⟩⟩)
      (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  exact SessOK.conseq (SessOK.bind he hbody) (fun _ hp => hp) (fun _ _ _ h => h) (by omega)

/-- Pure `exprFitsW ∧ exprWork` helper for `effSaltE s`. -/
private theorem effSaltE_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (.opt BV256)) (ρ : Env Γ) {Bs : ℕ}
    (hs : exprFitsW w (aEnc ℓ Pt) s ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f s ρ ≤ Bs) :
    exprFitsW w (aEnc ℓ Pt) (effSaltE s) ρ ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f (effSaltE s) ρ ≤
        Bs + 250000 := by
  have hlit := sessPureScalar_ok hw64 hw192 qc (.bv256Lit 0) .unit ρ (Ba := 0)
    ⟨trivial, le_rfl⟩ (valFitsW_bv256 hw64 0)
  dsimp only [effSaltE, sOpPure]
  exact ⟨exprFitsW_caseOpt hs.1 (fun _ => hlit.1) (fun _ _ => trivial),
    exprWork_caseOpt_le hs.2 (fun _ => hlit.2) (fun _ _ => Nat.zero_le _)⟩

/-- Polymorphic `SessOK` for `mkPubRawAtomicC (withAtomicSmp I) inpE`. -/
theorem mkPubRawAtomicC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (inpE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ
      (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32))))))
    {Be : ℕ} (he : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) inpE)
      (fun _ p => p.1.length ≤ 3600000 ∧ ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64) Be) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega)) (mkPubRawAtomicC (withAtomicSmp I) inpE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
          Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
          out.2.2.1.length ≤ 96 ∧
          (∀ addr, out.2.2.2.2 = some addr → addr.length ≤ 64) ∧
          Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      (Be + 4 * w + 2 ^ 39 + 2 ^ 20) := by
  dsimp only [mkPubRawAtomicC]
  rw [liftSessReC_bind, liftSessReC_bind]
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  let inpT : Ty (atomicSig ℓ Pt) := .prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32))))
  let sendOutT : Ty (atomicSig ℓ Pt) := .prod (B 32) (.prod (.opt BV256) (B 32))
  let retE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
      (.opt sendOutT :: inpT :: Γ) (.opt (.prod (B 32) lpubT)) :=
    .caseOpt .v0 .none
      (.some (.pair (.fst .v0) (.pair (.fst (.snd (.snd .v2))) (.pair (.snd (.snd .v0))
            (.pair (effSaltE (.fst (.snd .v0))) (.snd (.snd (.snd .v2))))))))
  have hqret : qFree ((sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam)) retE = true := rfl
  rw [show liftSessReC (w := w) C K_ml Dh encPt encT decT lam I (by omega) (.ret retE) = .ret retE from
    liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) retE hqret]
  have hsend : SessOK w (aEnc ℓ Pt) A WD
      (fun ρ1 : Env (inpT :: Γ) =>
        P (envTl ρ1) ∧
          ((envHd ρ1).1.length ≤ 3600000 ∧ ∀ addr, (envHd ρ1).2.2.2 = some addr → addr.length ≤ 64))
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega)) (spqrSendAtomicC (withAtomicSmp I) (.pair (.fst .v0) (.fst (.snd .v0)))))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
          Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
          out.2.2.length ≤ 96)
      (4 * w + 2 ^ 39) :=
    SessOK.conseq (spqrSendAtomicC_sessOK hw64 hw192 hPt hℓ A qc hCrypto
      (.pair (.fst .v0) (.fst (.snd .v0))) (Be := 0)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) _ rfl]
        exact SessOK.ret A WD (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ1 hp1 _ => by rcases ρ1 with (_ | ⟨_, _⟩); exact hp1.2.1)
          (fun _ _ _ => le_rfl)))
      (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  have hret : SessOK w (aEnc ℓ Pt) A WD
      (fun ρ2 : Env (.opt sendOutT :: inpT :: Γ) =>
        (P (envTl (envTl ρ2)) ∧ ((envHd (envTl ρ2)).1.length ≤ 3600000 ∧
            ∀ addr, (envHd (envTl ρ2)).2.2.2 = some addr → addr.length ≤ 64)) ∧
          (∀ out, envHd ρ2 = some out → out.1.length ≤ 352000 ∧
              Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
              out.2.2.length ≤ 96))
      (.ret retE)
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
          Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
          out.2.2.1.length ≤ 96 ∧
          (∀ addr, out.2.2.2.2 = some addr → addr.length ≤ 64) ∧
          Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      250000 := by
    have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
    refine SessOK.ret A WD
      (fun ρ2 _ _ =>
        exprFitsW_caseOpt trivial (fun _ => trivial) fun sv _ =>
          ⟨trivial, trivial, trivial, (effSaltE_ok hw64 hw192 qc (.fst (.snd .v0)) (.cons sv ρ2) (Bs := 0)
             ⟨trivial, le_rfl⟩).1,
           trivial⟩)
      (fun ρ2 hp2 _ out hout => ?_)
      (fun ρ2 _ _ =>
        (exprWork_caseOpt_le (show exprWork WD.f .v0 ρ2 ≤ 0 by simp only [Expr.v0, exprWork, le_refl])
          (fun _ => Nat.zero_le _) fun sv _ => by
            have hs := (effSaltE_ok hw64 hw192 qc (.fst (.snd .v0)) (.cons sv ρ2) (Bs := 0) ⟨trivial, le_rfl⟩).2
            dsimp only [WD]
            change 0 + (0 + (0 + (exprWork _ (effSaltE (.fst (.snd .v0))) (.cons sv ρ2) + 0))) ≤ 250000
            omega).trans (by omega))
    rcases ρ2 with (_ | ⟨s?, _ | ⟨⟨pq0, r0, pn0, addr?⟩, ρ0⟩⟩)
    cases s? with
    | none =>
        simp only [retE, Expr.v0, Expr.eval, Env.get_cons_zero] at hout
        cases hout
    | some sv =>
        obtain ⟨hpq', hpqSat, hmsg⟩ := hp2.2 sv rfl
        have haddr := hp2.1.2.2
        simp only [envHd, envTl] at haddr
        simp only [retE, Expr.v0, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hout
        injection hout with hout'
        subst hout'
        rcases sv with ⟨pq1, s1?, msg1⟩
        dsimp only at hpq' hpqSat hmsg ⊢
        refine ⟨hpq', hpqSat, hmsg, haddr, ?_⟩
        refine ⟨⟨le_rfl, by change (BitCodec.encode pn0).length ≤ 32; rw [encode_bv_length]⟩,
          ⟨by dsimp only [B, Sat, atomicSig, AtomicSort.blocks]; simp only [hp32]; omega,
           by show (aEnc ℓ Pt (.bytes 32) msg1).length ≤ 865; rw [aEnc_bytes_length]; omega⟩,
          ⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩, ?_⟩
        cases haddr' : addr? with
        | none => exact trivial
        | some av =>
            have hav := haddr av haddr'
            exact ⟨by dsimp only [B, Sat, atomicSig, AtomicSort.blocks]; simp only [hp32]; omega,
              by show (aEnc ℓ Pt (.bytes 32) av).length ≤ 577; rw [aEnc_bytes_length]; omega⟩
  exact SessOK.conseq (SessOK.bind he (SessOK.bind hsend hret)) (fun _ hp => hp) (fun _ _ _ h => h) (by omega)

/-- `SimFig8WireSnap.mkPubAtomicC` is definitionally identical (`rfl`) to `mkPubRawAtomicC`. -/
theorem wireSnapMkPubAtomicC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (inpE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ
      (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32))))))
    {Be : ℕ} (he : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) inpE)
      (fun _ p => p.1.length ≤ 3600000 ∧ ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64) Be) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega))
        (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.mkPubAtomicC (withAtomicSmp I) inpE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
          Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
          out.2.2.1.length ≤ 96 ∧
          (∀ addr, out.2.2.2.2 = some addr → addr.length ≤ 64) ∧
          Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      (Be + 4 * w + 2 ^ 39 + 2 ^ 20) :=
  mkPubRawAtomicC_sessOK hw64 hw192 hPt hℓ A qc hCrypto inpE he

/-- Polymorphic `SessOK` for `mkPubAtomicC (withAtomicSmp I) idA idB sBaseE qBE rqE pnE`. -/
theorem mkPubAtomicC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (idA idB : IdentityKey)
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (sBaseE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (simBaseT ℓ Pt))
    (qBE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .bool)
    (rqE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ BV512)
    (pnE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ U32) {Bs Bq Br Bp : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) sBaseE)
      (fun _ sb => sb.2.1.1.length ≤ 3600000 ∧ sb.2.1.2.length ≤ 3600000) Bs)
    (hq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) qBE) (fun _ _ => True) Bq)
    (hr : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) rqE) (fun _ _ => True) Br)
    (hp : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) pnE) (fun _ _ => True) Bp) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega)) (mkPubAtomicC (withAtomicSmp I) idA idB sBaseE qBE rqE pnE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
          Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
          out.2.2.1.length ≤ 96 ∧
          (∀ addr, out.2.2.2.2 = some addr → addr.length ≤ 64) ∧
          Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      (Bs + Bq + Br + Bp + 4 * w + 2 ^ 39 + 2 ^ 21) := by
  dsimp only [mkPubAtomicC]
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  let tupE := Expr.pair sBaseE (.pair qBE (.pair rqE pnE))
  have htup : SessOK w (aEnc ℓ Pt) A WD P ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) tupE)
      (fun _ t => t.1.2.1.1.length ≤ 3600000 ∧ t.1.2.1.2.length ≤ 3600000)
      (Bs + (Bq + (Br + Bp))) :=
    SessOK.conseq (liftSessReE_pair_sessOK hs (liftSessReE_pair_sessOK hq (liftSessReE_pair_sessOK hr hp)))
      (fun _ hp0 => hp0) (fun _ _ _ h => h.1) le_rfl
  let tB := Ty.prod (simBaseT ℓ Pt) (.prod .bool (.prod BV512 U32))
  let bodyE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) (tB :: Γ)
      (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32))))) :=
    let s0 : Expr _ _ (simBaseT ℓ Pt) := .fst .v0
    let q0 : Expr _ _ .bool := .fst (.snd .v0)
    let r0 : Expr _ _ BV512 := .fst (.snd (.snd .v0))
    let pn0 : Expr _ _ U32 := .snd (.snd (.snd .v0))
    let pqE : Expr _ _ (B 32) := pGet (ssPq s0) q0
    let addrE : Expr _ _ (.opt (B 32)) :=
      .ite (.and (.not q0) (ssUnackA s0)) (optBytesLitE (paramsV1 C K_ml idA idB).addrAB) .none
    .pair pqE (.pair r0 (.pair pn0 addrE))
  have hqb : qFree ((sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam)) bodyE = true := by
    dsimp only [bodyE, pGet, ssPq, ssUnackA, optBytesLitE, sOpPure]
    cases (paramsV1 C K_ml idA idB).addrAB <;> rfl
  have hbody : SessOK w (aEnc ℓ Pt) A WD
      (fun ρ1 : Env (tB :: Γ) =>
        P (envTl ρ1) ∧ ((envHd ρ1).1.2.1.1.length ≤ 3600000 ∧ (envHd ρ1).1.2.1.2.length ≤ 3600000))
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) bodyE)
      (fun _ p => p.1.length ≤ 3600000 ∧ ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64)
      250000 := by
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) bodyE hqb]
    have habLen := serializedPartyAddresses_len_le_36 .A .B
    let addrLitE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) (tB :: Γ) (.opt (B 32)) :=
      optBytesLitE (paramsV1 C K_ml idA idB).addrAB
    have hoptLit : ∀ ρ1 : Env (tB :: Γ), exprFitsW w (aEnc ℓ Pt) addrLitE ρ1 ∧
        (∀ addr, addrLitE.eval ρ1 = some addr → addr.length ≤ 64) ∧
        exprWork WD.f addrLitE ρ1 ≤ 250000 := by
      intro ρ1
      dsimp only [addrLitE]
      cases hab : (paramsV1 C K_ml idA idB).addrAB with
      | none =>
          exact ⟨trivial, (fun _ h => by simp only [optBytesLitE, Expr.eval] at h; cases h), Nat.zero_le _⟩
      | some bs =>
          have hbs36 : bs.length ≤ 36 := habLen bs hab
          have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
          have hlit := sessPureScalar_ok hw64 hw192 qc (.bytesLit 32 bs) .unit ρ1 (Ba := 0)
            ⟨trivial, le_rfl⟩ (valFitsW_bytes_of_le hw64 32 bs (hbs36.trans (by norm_num)))
            (by
              simp only [atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
                Ops.ioW, B, Ty.io, atomicSig, AtomicSort.io]
              change 1 + ((bs.length + 31) / 32 + 1) ≤ 50
              omega)
            (by
              simp only [atomicPureOps, AtomicPureOp.cost, hp32]
              omega)
          exact ⟨hlit.1,
            (fun addr h => by
              dsimp only [optBytesLitE, sOpPure] at h
              rw [Expr.eval, eval_sessPureOp, AtomicPureOp.eval] at h
              injection h with h'; subst h'; omega),
            hlit.2⟩
    let pgetE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) (tB :: Γ) (B 32) :=
      pGet (ssPq (.fst .v0)) (.fst (.snd .v0))
    let cond2E : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) (tB :: Γ) .bool :=
      .and (.not (.fst (.snd .v0))) (ssUnackA (.fst .v0))
    have hpget : ∀ ρ1 : Env (tB :: Γ), exprFitsW w (aEnc ℓ Pt) pgetE ρ1 ∧ pgetE.eval ρ1 =
          (if ((Expr.fst (.snd (.v0 : Expr _ (tB :: Γ) tB))).eval ρ1) = true
           then ((ssPq (.fst (.v0 : Expr _ (tB :: Γ) tB))).eval ρ1).2
           else ((ssPq (.fst (.v0 : Expr _ (tB :: Γ) tB))).eval ρ1).1) ∧
        exprWork WD.f pgetE ρ1 ≤ 0 + 0 :=
      fun ρ1 => pGet_pure_ok (aEnc ℓ Pt) WD.f (ssPq (.fst .v0)) (.fst (.snd .v0)) ρ1
        ⟨trivial, by dsimp only [ssPq, Expr.v0, exprWork]; omega⟩
        ⟨trivial, by dsimp only [Expr.v0, exprWork]; omega⟩
    refine SessOK.ret A WD
      (fun ρ1 _ _ => by
        dsimp only [bodyE]
        exact ⟨(hpget ρ1).1, trivial, trivial,
          exprFitsW_ite ⟨trivial, trivial⟩ (fun _ => (hoptLit ρ1).1) (fun _ => trivial)⟩)
      (fun ρ1 hp1 _ => ?_)
      (fun ρ1 _ _ => by
        have hw1 := (hpget ρ1).2.2
        have hw2 : exprWork WD.f (.ite cond2E addrLitE .none) ρ1 ≤ 0 + 250000 :=
          exprWork_ite_le (by dsimp only [cond2E, ssUnackA, Expr.v0, exprWork]; omega)
            (hoptLit ρ1).2.2 (Nat.zero_le _)
        change exprWork WD.f pgetE ρ1 + (0 + (0 + exprWork WD.f (.ite cond2E addrLitE .none) ρ1)) ≤ 250000
        omega)
    rcases ρ1 with (_ | ⟨⟨sb, qv, rv, pnv⟩, ρ0⟩)
    let ρ1' : Env (tB :: Γ) := .cons (sb, (qv, (rv, pnv))) ρ0
    simp only [envHd] at hp1
    refine ⟨?_, ?_⟩
    · change (pgetE.eval ρ1').length ≤ 3600000
      rw [(hpget ρ1').2.1]
      dsimp only [ρ1', ssPq, Expr.v0, Expr.eval]
      simp only [Env.get_cons_zero]
      cases qv
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hp1.2.1
      · simp only [↓reduceIte]; exact hp1.2.2
    · change ∀ addr, (Expr.ite cond2E addrLitE .none).eval ρ1' = some addr → addr.length ≤ 64
      exact expr_ite_eval_cases cond2E addrLitE .none ρ1' (fun v => ∀ addr, v = some addr → addr.length ≤ 64)
        (fun _ => (hoptLit ρ1').2.1)
        (fun _ _ h => by simp only [Expr.eval] at h; cases h)
  have hinp : SessOK w (aEnc ℓ Pt) A WD P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (mkPubInpE idA idB sBaseE qBE rqE pnE))
      (fun _ p => p.1.length ≤ 3600000 ∧ ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64)
      (Bs + Bq + Br + Bp + 250000) :=
    SessOK.conseq (liftSessReE_letE_sessOK htup hbody) (fun _ hp0 => hp0) (fun _ _ _ h => h) (by omega)
  exact SessOK.conseq (mkPubRawAtomicC_sessOK hw64 hw192 hPt hℓ A qc hCrypto _ hinp)
    (fun _ hp0 => hp0) (fun _ _ _ h => h) (by omega)

end SpqrSendAndMkPub

/-! ## §4. `spqrRecvAtomicC_sessOK` & `parseRecv*AtomicC_sessOK` -/

section SpqrRecvAndParseRecv



section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseIM" => sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I
local notation "sReFnM" => sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w
local notation "lReEM" => liftSessReE C K_ml Dh encPt encT decT lam I
local notation "lReCM" => liftSessReC C K_ml Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOpsM" => atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam
local notation "sTblLM" => sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam
local notation "csLiftE" => liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "csLiftCE" => liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)
local notation "csE2eOps" => e2eOps ℓ zeroPqxdhPrims C K_ml decT encT
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem recvLink_wf_of_preChain
 {ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote}
 (hch : PreChainWF ℓ w Pt ch)
 {lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote}
 (hlk : lk ∈ ch.2.2.1)
 {d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote}
 (hd : lk.2 = some d) :
    (sEnc (.bytes 32) d.2.1).length ≤ 2 ^ 23 ∧ d.2.2.2.length ≤ 1000000 ∧
      (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d ≤ 34000000 := by
  have hlay := hch.2.1
  have hchio := hch.2.2
  rcases ch with ⟨dir, curEp, lks, nextRoot, sendEp, params?⟩
  dsimp only at hlk
  have hmem : ∀ xs : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote, lk ∈ xs →
      (layEnc (sEnc) (sLayPt ℓ Pt spqrEpochLinkT (noTbl_of_check _ rfl)) lk).length ≤
        (layEnc (sEnc) (sLayPt ℓ Pt (.list spqrEpochLinkT) (noTbl_of_check _ rfl)) xs).length := by
    intro xs hxs
    induction xs with
    | nil => cases hxs
    | cons y tl ih =>
        rw [layEnc_sLayPt_list_cons _ (noTbl_of_check _ rfl), List.length_cons, List.length_append]
        rcases List.mem_cons.mp hxs with rfl | htl
        · omega
        · have := ih htl; omega
  have h1 := hmem lks hlk
  have h2 : (layEnc (sEnc) (sLayPt ℓ Pt (.list spqrEpochLinkT) (noTbl_of_check _ rfl)) lks).length ≤
      (layEnc (sEnc) (sLayPt ℓ Pt spqrChainT (noTbl_of_check _ rfl))
        (dir, curEp, lks, nextRoot, sendEp, params?)).length := by
    rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
      layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
      layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
      List.length_append, List.length_append, List.length_append]
    omega
  have hlklay : (layEnc (sEnc) (sLayPt ℓ Pt spqrEpochLinkT (noTbl_of_check _ rfl)) lk).length ≤
      2 ^ 23 := h1.trans (h2.trans hlay)
  rcases lk with ⟨s?, r?⟩
  dsimp only at hd; subst hd
  rcases d with ⟨ctr, next, entries, tail⟩
  rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
    layEnc_sLayPt_opt_some _ (noTbl_of_check _ rfl),
    layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
    layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
    layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
    layEnc_sLayPt_base (b := .bytes 32),
    layEnc_sLayPt_base (b := .bytes 35),
    List.length_append, List.length_cons, List.length_append, List.length_append,
    List.length_append] at hlklay
  have htlEnc : (sEnc (.bytes 35) tail).length = 9 * tail.length + 1 := aEnc_bytes_length ℓ Pt 35 tail
  have h23 : (2 ^ 23 : ℕ) = 8388608 := by norm_num
  have hnextLe : (sEnc (.bytes 32) next).length ≤ 2 ^ 23 := by omega
  have htailLe : tail.length ≤ 1000000 := by omega
  have hlkSum := list_mem_sum_le (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io lks
    (x := (s?, some (ctr, next, entries, tail))) hlk
  change (Ty.prod U32 (.prod U64 (.prod (.list spqrEpochLinkT) (.prod (B 32) (.prod U64 (.opt spqrParamsT)))))).io
      (dir, curEp, lks, nextRoot, sendEp, params?) ≤ 34000000 at hchio
  rw [ty_io_prod, ty_io_prod, ty_io_prod, ty_io_list] at hchio
  change (Ty.prod (.opt spqrDirT) (.opt spqrDirT)).io (s?, some (ctr, next, entries, tail)) ≤ _ at hlkSum
  rw [ty_io_prod, ty_io_opt_some] at hlkSum
  exact ⟨hnextLe, htailLe, by omega⟩

/-- Direct `exprFitsW ∧ length ≤ K ∧ exprWork` for `liftExpr (spqrListRevExpr K dflt l)`. -/
theorem lift_spqrListRevExpr_ok
 (hw64 : 64 ≤ w)
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (e2eSig ℓ))}
 {t : Ty (e2eSig ℓ)}
 (K : ℕ) (hK64 : K < 2 ^ 64)
 (dflt : Expr ((csE2eOps)) Γ t)
 (l : Expr ((csE2eOps)) Γ (.list t))
 (ρ : Env (liftCtx (Pt := Pt) Γ))
 {Bd Bl : ℕ}
 (hd : exprFitsW w (sEnc) ((csLiftE) dflt) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) dflt) ρ ≤ Bd)
 (hl : exprFitsW w (sEnc) ((csLiftE) l) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) l) ρ ≤ Bl) :
    let e := (csLiftE) (spqrListRevExpr K dflt l)
    exprFitsW w (sEnc) e ρ ∧ (e.eval ρ).length ≤ K ∧
      exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bd + Bl := by
  intro e
  let dA := (csLiftE) dflt
  let lA := (csLiftE) l
  have hK : Fits w K := fits_of_lt_2pow64 hw64 hK64
  have h1 : Fits w 1 := fits_of_lt_2pow64 hw64 (by norm_num)
  let xs := (lA.eval ρ).take K
  have hxsLen : xs.length ≤ K := List.length_take_le K (lA.eval ρ)
  let ρ1 : Env (.prod (liftTy t) (.list (liftTy t)) :: liftCtx Γ) := .cons (dA.eval ρ, xs) ρ
  let ρ2 : Env (.nat :: .prod (liftTy t) (.list (liftTy t)) :: liftCtx Γ) := .cons xs.length ρ1
  let fb1 : Expr ((aSessOpsM)) (liftTy t :: .prod .nat (.tbl (liftTy t)) ::
        .nat :: .prod (liftTy t) (.list (liftTy t)) :: liftCtx Γ)
      (.prod .nat (.tbl (liftTy t))) :=
    .letE (.sub (.fst .v1) (.nat 1)) (.pair .v0 (.tset (.snd .v2) .v0 .v1))
  have hfold1 := foldrB_pure_ok (sEnc) ((WD16 (by omega) qc)).f
    K (.snd .v1) (.pair .v0 (.tconst (.fst .v1))) fb1 ρ2
    (fun _ => True) (fun _ _ => True) 0 0 0 hK ⟨trivial, (fun _ _ => trivial), le_rfl⟩
    ⟨⟨trivial, trivial⟩, trivial, le_rfl⟩
    (fun _ _ _ _ _ _ => ⟨⟨⟨trivial, h1⟩, trivial, trivial, trivial, trivial⟩, trivial, le_rfl⟩)
  let tblVal := ((Expr.foldrB K (.snd .v1) (.pair .v0 (.tconst (.fst .v1))) fb1).eval ρ2).2
  let ρ3 : Env (.tbl (liftTy t) :: .nat :: .prod (liftTy t) (.list (liftTy t)) :: liftCtx Γ) := .cons tblVal ρ2
  let fb2 : Expr ((aSessOpsM)) (liftTy t :: .prod .nat (.list (liftTy t)) ::
        .tbl (liftTy t) :: .nat :: .prod (liftTy t) (.list (liftTy t)) :: liftCtx Γ)
      (.prod .nat (.list (liftTy t))) :=
    .letE (.sub (.fst .v1) (.nat 1)) (.pair .v0 (.cons (.tget .v3 (.sub (.sub .v4 (.nat 1)) .v0)) (.snd .v2)))
  have hfold2 := foldrB_pure_ok (sEnc) ((WD16 (by omega) qc)).f K (.snd .v2) (.pair .v1 .nil) fb2 ρ3
    (fun _ => True) (fun j acc => acc.2.length = j) 0 0 0 hK ⟨trivial, (fun _ _ => trivial), le_rfl⟩
    ⟨⟨trivial, trivial⟩, rfl, le_rfl⟩
    (fun j x acc hj _ hacc => by
      have hjK : j < K := lt_of_lt_of_le hj (List.length_take_le K _)
      have hfitCons : Fits w (acc.2.length + 1) := by rw [hacc]; exact fits_of_lt_2pow64 hw64 (by omega)
      refine ⟨⟨⟨trivial, h1⟩, trivial, ⟨⟨trivial, ⟨⟨trivial, h1⟩, trivial⟩⟩, trivial, hfitCons⟩⟩, ?_, le_rfl⟩
      simp only [fb2, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, List.length_cons, hacc])
  have hlenOut : (e.eval ρ).length ≤ K := by
    have h2eq : ((Expr.foldrB K (.snd .v2) (.pair .v1 .nil) fb2).eval ρ3).2.length =
        ((xs).take K).length := hfold2.2.1
    have htk : (xs.take K).length ≤ K := List.length_take_le K xs
    change ((Expr.foldrB K (.snd .v2) (.pair .v1 .nil) fb2).eval ρ3).2.length ≤ K
    omega
  refine ⟨⟨⟨hd.1, ⟨hK, hl.1⟩⟩, trivial, hfold1.1, hfold2.1⟩, hlenOut, ?_⟩
  let bodyA : Expr ((aSessOpsM)) (.prod (liftTy t) (.list (liftTy t)) :: liftCtx Γ) (.list (liftTy t)) :=
    .letE (.len (.snd .v0))
      (.letE (.snd (.foldrB K (.snd .v1) (.pair .v0 (.tconst (.fst .v1))) fb1))
        (.snd (.foldrB K (.snd .v2) (.pair .v1 .nil) fb2)))
  have hbody0 : exprWork ((WD16 (by omega) qc)).f bodyA ρ1 = 0 := exprWork_of_exprNoOp _ bodyA rfl ρ1
  change (exprWork ((WD16 (by omega) qc)).f dA ρ + (0 + exprWork ((WD16 (by omega) qc)).f lA ρ)) +
    exprWork ((WD16 (by omega) qc)).f bodyA ρ1 ≤ Bd + Bl
  rw [hbody0]
  have hd2 := hd.2
  have hl2 := hl.2
  dsimp only [dA, lA]
  omega

/-- Direct `exprFitsW ∧ entries'.length ≤ 2201 ∧ exprWork` for
`liftExpr (spqrPrevGetExpr entries tail atIdx curCtr maxOoo)`. -/
theorem lift_spqrPrevGetExpr_ok
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (e2eSig ℓ))}
 (entries : Expr ((csE2eOps)) Γ (.list EPrevEntryT))
 (tail : Expr ((csE2eOps)) Γ (EB 35))
 (atIdx curCtr maxOoo : Expr ((csE2eOps)) Γ EU32)
 (ρ : Env (liftCtx (Pt := Pt) Γ))
 {Bent Btl Bat Bcur Booo : ℕ}
 (hent : exprFitsW w (sEnc) ((csLiftE) entries) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) entries) ρ ≤ Bent)
 (htl : exprFitsW w (sEnc) ((csLiftE) tail) ρ ∧ (((csLiftE) tail).eval ρ).length ≤ 1000000 ∧
 exprWork (WD16 (by omega) qc).f ((csLiftE) tail) ρ ≤ Btl)
 (hat : exprFitsW w (sEnc) ((csLiftE) atIdx) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) atIdx) ρ ≤ Bat)
 (hcur : exprFitsW w (sEnc) ((csLiftE) curCtr) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) curCtr) ρ ≤ Bcur)
 (hooo : exprFitsW w (sEnc) ((csLiftE) maxOoo) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) maxOoo) ρ ≤ Booo) :
    let e := (csLiftE) (spqrPrevGetExpr entries tail atIdx curCtr maxOoo)
    exprFitsW w (sEnc) e ρ ∧ (∀ out, e.eval ρ = some out → out.1.length ≤ 2201) ∧
      exprWork ((WD16 (by omega) qc)).f e ρ ≤
        Bent + Btl + Bat + Bcur + Booo + 2 ^ 30 := by
  intro e
  let WD := (WD16 (by omega) qc)
  have hcap : Fits w 2201 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h1 : Fits w 1 := fits_of_lt_2pow64 hw64 (by norm_num)
  have hp35 : ((35 : ℕ+) : ℕ) = 35 := rfl
  let entA := (csLiftE) entries
  let tlA := (csLiftE) tail
  let atA := (csLiftE) atIdx
  let curA := (csLiftE) curCtr
  let oooA := (csLiftE) maxOoo
  let argsT : Ty (e2eSig ℓ) := .prod (.prod (.list EPrevEntryT) (EB 35)) (.prod EU32 (.prod EU32 EU32))
  let ρ1 : Env (liftCtx (Pt := Pt) (argsT :: Γ)) :=
    .cons ((entA.eval ρ, tlA.eval ρ), (atA.eval ρ, (curA.eval ρ, oooA.eval ρ))) ρ
  have htlLen : (tlA.eval ρ).length ≤ 1000000 := htl.2.1
  -- Guard 1: .not (.bytesEq 35 35 (.pair (.snd (.fst .v0)) (.bytesLit 35 [])))
  have hlit35 := sessPureScalar_ok hw64 hw192 qc (.bytesLit 35 []) .unit ρ1 (Ba := 0)
    ⟨trivial, le_rfl⟩ (valFitsW_bytes_of_le hw64 35 [] (Nat.zero_le _))
    (by scalar_io) (by simp only [atomicPureOps, AtomicPureOp.cost, hp35]; norm_num)
  have hbeq35 := sessPureOp_direct_ok hw64 hw192 qc (.bytesEq 35 35)
    (.pair (liftExpr (.snd (.fst .v0) : Expr _ (argsT :: Γ) (EB 35)))
      (sessPureOp (.bytesLit 35 []) .unit)) ρ1 (Ba := 250000) (Bio := 40000) (by norm_num)
    ⟨⟨trivial, hlit35.1⟩, by
      have hw0 := hlit35.2
      change 0 + exprWork _ _ ρ1 ≤ 250000
      omega⟩
    trivial
    (by
      change (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 35) (B 35)).io (tlA.eval ρ, []) + Ty.bool.io _ ≤ 40000
      rw [ty_io_prod, ty_io_bytes, ty_io_bytes]
      simp only [Ty.io, hp35, List.length_nil]
      omega)
  have hc1Work : exprWork WD.f (.not (sessPureOp (.bytesEq 35 35)
        (.pair (liftExpr (.snd (.fst .v0) : Expr _ (argsT :: Γ) (EB 35)))
          (sessPureOp (.bytesLit 35 []) .unit)))) ρ1 ≤ 70000000 := by
    have hcost : (atomicPureOps ℓ Pt).cost (.bytesEq 35 35) = 70 := rfl
    have hw0 := hbeq35.2
    rw [hcost] at hw0
    dsimp only [WD] at hw0 ⊢
    change exprWork _ (sessPureOp (.bytesEq 35 35) _) ρ1 ≤ 70000000
    omega
  -- Guard 2: u32Lt (u32Sub (0xffffffff, maxOoo), atIdx)
  have hmax32 := sessPureScalar_ok hw64 hw192 qc (.u32Lit 0xffffffff#32) .unit ρ1 (Ba := 0)
    ⟨trivial, le_rfl⟩ (valFitsW_bv32 hw64 _)
  have hsub2 := sessPureScalar_ok hw64 hw192 qc .u32Sub
    (.pair (sessPureOp (.u32Lit 0xffffffff#32) .unit)
      (liftExpr (.snd (.snd (.snd .v0)) : Expr _ (argsT :: Γ) EU32))) ρ1 (Ba := 250000)
    ⟨⟨hmax32.1, trivial⟩, by change exprWork _ _ ρ1 + 0 ≤ 250000; have := hmax32.2; omega⟩
    (valFitsW_bv32 hw64 _)
  have hc2 := sessPureScalar_ok hw64 hw192 qc .u32Lt
    (.pair (sessPureOp .u32Sub (.pair (sessPureOp (.u32Lit 0xffffffff#32) .unit)
        (liftExpr (.snd (.snd (.snd .v0)) : Expr _ (argsT :: Γ) EU32))))
      (liftExpr (.fst (.snd .v0) : Expr _ (argsT :: Γ) EU32))) ρ1 (Ba := 500000)
    ⟨⟨hsub2.1, trivial⟩, by change exprWork _ _ ρ1 + 0 ≤ 500000; have := hsub2.2; omega⟩
    trivial
  -- Guard 3: u32Lt (u32Add (atIdx, maxOoo), curCtr)
  have hadd3 := sessPureScalar_ok hw64 hw192 qc .u32Add
    (.pair (liftExpr (.fst (.snd .v0) : Expr _ (argsT :: Γ) EU32))
      (liftExpr (.snd (.snd (.snd .v0)) : Expr _ (argsT :: Γ) EU32))) ρ1 (Ba := 0)
    ⟨⟨trivial, trivial⟩, le_rfl⟩ (valFitsW_bv32 hw64 _)
  have hc3 := sessPureScalar_ok hw64 hw192 qc .u32Lt
    (.pair (sessPureOp .u32Add (.pair (liftExpr (.fst (.snd .v0) : Expr _ (argsT :: Γ) EU32))
          (liftExpr (.snd (.snd (.snd .v0)) : Expr _ (argsT :: Γ) EU32))))
      (liftExpr (.fst (.snd (.snd .v0)) : Expr _ (argsT :: Γ) EU32))) ρ1 (Ba := 250000)
    ⟨⟨hadd3.1, trivial⟩, by change exprWork _ _ ρ1 + 0 ≤ 250000; have := hadd3.2; omega⟩
    trivial
  -- Search foldrB 2201
  let fb : Expr ((aSessOpsM)) _ _ :=
    (csLiftE) (.letE (.sub (.fst .v1) (.nat 1)) (.pair .v0
          (.ite (e2ePureOp .u32Eq (.pair (.fst .v1) (.fst (.snd .v3)))) (.some (.pair .v0 (.snd .v1)))
            (.snd .v2))) :
        Expr _ (EPrevEntryT :: .prod .nat (.opt (.prod .nat EBV256)) :: argsT :: Γ)
          (.prod .nat (.opt (.prod .nat EBV256))))
  have hfold := foldrB_pure_ok (sEnc) WD.f 2201
    (liftExpr (.fst (.fst .v0) : Expr _ (argsT :: Γ) (.list EPrevEntryT)))
    (liftExpr (.pair (.len (.take (.nat 2201) (.fst (.fst .v0)))) .none :
      Expr _ (argsT :: Γ) (.prod .nat (.opt (.prod .nat EBV256)))))
    fb ρ1 (fun _ => True) (fun _ _ => True) 0 0 250000 hcap
    ⟨trivial, (fun _ _ => trivial), le_rfl⟩
    ⟨⟨⟨hcap, trivial⟩, trivial⟩, trivial, le_rfl⟩
    (fun _ x acc _ _ _ => by
      let ρs : Env (liftCtx (Pt := Pt)
          (.nat :: EPrevEntryT :: .prod .nat (.opt (.prod .nat EBV256)) :: argsT :: Γ)) :=
        .cons (acc.1 - 1) (.cons x (.cons acc ρ1))
      have heq32 := sessPureScalar_ok hw64 hw192 qc .u32Eq
        (liftExpr (.pair (.fst .v1) (.fst (.snd .v3)) :
          Expr _ (.nat :: EPrevEntryT :: .prod .nat (.opt (.prod .nat EBV256)) :: argsT :: Γ)
            (.prod EU32 EU32))) ρs (Ba := 0)
        ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
      refine ⟨⟨⟨trivial, h1⟩, trivial, exprFitsW_ite heq32.1 (fun _ => ⟨trivial, trivial⟩) (fun _ => trivial)⟩,
        trivial, ?_⟩
      have hwite : exprWork WD.f (liftExpr (.ite (e2ePureOp .u32Eq (.pair (.fst .v1) (.fst (.snd .v3))))
            (.some (.pair .v0 (.snd .v1))) (.snd .v2) :
            Expr _ (.nat :: EPrevEntryT :: .prod .nat (.opt (.prod .nat EBV256)) :: argsT :: Γ) _))
          ρs ≤ 250000 + 0 :=
        exprWork_ite_le heq32.2 (Nat.zero_le _) (Nat.zero_le _)
      change 0 + (0 + exprWork WD.f _ ρs) ≤ 250000
      omega)
  let found? := ((Expr.foldrB 2201 (liftExpr (.fst (.fst .v0) : Expr _ (argsT :: Γ) (.list EPrevEntryT)))
    (liftExpr (.pair (.len (.take (.nat 2201) (.fst (.fst .v0)))) .none :
      Expr _ (argsT :: Γ) (.prod .nat (.opt (.prod .nat EBV256))))) fb).eval ρ1).2
  let ρ2 : Env (liftCtx (Pt := Pt) (.opt (.prod .nat EBV256) :: argsT :: Γ)) := .cons found? ρ1
  let tailBody : Expr ((aSessOpsM)) (liftCtx (Pt := Pt) (.opt (.prod .nat EBV256) :: argsT :: Γ))
      (.opt (.prod (.list spqrPrevEntryT) BV256)) :=
    (csLiftE) (.caseOpt .v0 .none (.letE (.sub (.len (.fst (.fst .v2))) (.nat 1))
          (.caseOpt (listGetExpr 2201 .v0 (.fst (.fst .v3))) .none (.some (.pair
              (.take .v1 (listSetExpr 2201 (.fst .v2) .v0 (.fst (.fst .v4))))
              (.snd .v2))))))
  have htailBody : exprFitsW w (sEnc) tailBody ρ2 ∧ (∀ out, tailBody.eval ρ2 = some out → out.1.length ≤ 2201) ∧
      exprWork WD.f tailBody ρ2 ≤ 0 := by
    have hwk0 : exprWork WD.f tailBody ρ2 = 0 := exprWork_of_exprNoOp WD.f tailBody rfl ρ2
    refine ⟨exprFitsW_caseOpt trivial (fun _ => trivial) (fun fv _ => ?_), ?_, by omega⟩
    · let ρ3 : Env (liftCtx (Pt := Pt)
          (.nat :: .prod .nat EBV256 :: .opt (.prod .nat EBV256) :: argsT :: Γ)) :=
        .cons ((entA.eval ρ).length - 1) (.cons fv ρ2)
      have hget := lift_listGetExpr_ok hw64 qc 2201 (by norm_num)
        (.v0 : Expr _ (.nat :: .prod .nat EBV256 :: .opt (.prod .nat EBV256) :: argsT :: Γ) .nat)
        (.fst (.fst .v3)) ρ3 (Bi := 0) (Bl := 0) ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
      refine ⟨⟨trivial, h1⟩, exprFitsW_caseOpt hget.1 (fun _ => trivial) (fun lastV _ => ?_)⟩
      let ρ4 : Env (liftCtx (Pt := Pt)
          (EPrevEntryT :: .nat :: .prod .nat EBV256 :: .opt (.prod .nat EBV256) :: argsT :: Γ)) :=
        .cons lastV ρ3
      have hset := lift_listSetExpr_ok hw64 qc 2201 (by norm_num)
        (.fst .v2 : Expr _
          (EPrevEntryT :: .nat :: .prod .nat EBV256 :: .opt (.prod .nat EBV256) :: argsT :: Γ) .nat)
        .v0 (.fst (.fst .v4)) ρ4 (Bi := 0) (Bv := 0) (Bl := 0)
        ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
      exact ⟨⟨trivial, hset.1⟩, trivial⟩
    · exact expr_caseOpt_eval_cases
        (b := .opt (.prod (.list spqrPrevEntryT) BV256))
        (liftExpr (.v0 : Expr _ (.opt (.prod .nat EBV256) :: argsT :: Γ) (.opt (.prod .nat EBV256))))
        .none _ ρ2
        (fun v => ∀ out, v = some out → out.1.length ≤ 2201)
        (fun _ _ h => nomatch h)
        (fun fv _ => by
          let ρ3 : Env (liftCtx (Pt := Pt)
              (.nat :: .prod .nat EBV256 :: .opt (.prod .nat EBV256) :: argsT :: Γ)) :=
            .cons
              ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
                (encT := encT) (decT := decT) (lam := lam)
                (.sub (.len (.fst (.fst .v2))) (.nat 1) :
                  Expr _ (.prod .nat EBV256 :: .opt (.prod .nat EBV256) :: argsT :: Γ) .nat)).eval
                (.cons fv ρ2))
              (.cons fv ρ2)
          let setE := liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam)
            (listSetExpr 2201 (.fst .v2) .v0 (.fst (.fst .v4)) :
              Expr _ (EPrevEntryT :: .nat :: .prod .nat EBV256 ::
                .opt (.prod .nat EBV256) :: argsT :: Γ) (.list EPrevEntryT))
          exact expr_caseOpt_eval_cases (b := .opt (.prod (.list spqrPrevEntryT) BV256))
            (liftExpr (listGetExpr 2201 .v0 (.fst (.fst .v3)) :
              Expr _ (.nat :: .prod .nat EBV256 :: .opt (.prod .nat EBV256) :: argsT :: Γ)
                (.opt EPrevEntryT)))
            .none _ ρ3
            (fun v => ∀ out, v = some out → out.1.length ≤ 2201)
            (fun _ _ h => nomatch h)
            (fun lastV _ out hout => by
              let ρ4 : Env (liftCtx (Pt := Pt)
                  (EPrevEntryT :: .nat :: .prod .nat EBV256 :: .opt (.prod .nat EBV256) :: argsT :: Γ)) :=
                .cons lastV ρ3
              have hset := lift_listSetExpr_ok hw64 qc 2201 (by norm_num)
                (.fst .v2 : Expr _ (EPrevEntryT :: .nat :: .prod .nat EBV256 :: .opt (.prod .nat EBV256) ::
                    argsT :: Γ) .nat)
                .v0 (.fst (.fst .v4)) ρ4 (Bi := 0) (Bv := 0) (Bl := 0)
                ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
              have hsetLen : (setE.eval ρ4).length ≤ 2201 := by
                dsimp only [setE]
                rw [hset.2.1]
                exact List.length_take_le 2201 _
              dsimp only [liftExpr, Expr.eval] at hout
              injection hout with hout'; subst hout'
              exact (List.length_take_le' _ (setE.eval ρ4)).trans hsetLen))
  -- Assemble 3 nested `.ite`s on ρ1
  let inner3 : Expr ((aSessOpsM)) (liftCtx (Pt := Pt) (argsT :: Γ)) _ :=
    .letE (.snd (.foldrB 2201 (liftExpr (.fst (.fst .v0) : Expr _ (argsT :: Γ) (.list EPrevEntryT)))
        (liftExpr (.pair (.len (.take (.nat 2201) (.fst (.fst .v0)))) .none :
          Expr _ (argsT :: Γ) (.prod .nat (.opt (.prod .nat EBV256))))) fb))
      tailBody
  have hinner3 : exprFitsW w (sEnc) inner3 ρ1 ∧ (∀ out, inner3.eval ρ1 = some out → out.1.length ≤ 2201) ∧
      exprWork WD.f inner3 ρ1 ≤ 600000000 := by
    refine ⟨⟨hfold.1, htailBody.1⟩, htailBody.2.1, ?_⟩
    have hwF : exprWork WD.f _ ρ1 ≤ _ := hfold.2.2
    have hwT : exprWork WD.f tailBody ρ2 ≤ 0 := htailBody.2.2
    exact (Nat.add_le_add hwF hwT).trans (by norm_num)
  refine ⟨⟨⟨⟨hent.1, htl.1⟩, ⟨hat.1, ⟨hcur.1, hooo.1⟩⟩⟩,
      exprFitsW_ite hbeq35.1 (fun _ => trivial) (fun _ =>
        exprFitsW_ite hc2.1 (fun _ => trivial) (fun _ =>
          exprFitsW_ite hc3.1 (fun _ => trivial) (fun _ => hinner3.1)))⟩,
    ?_, ?_⟩
  · let PostOpt : Option (List (BitVec 32 × BitVec 256) × BitVec 256) → Prop :=
      fun v => ∀ out, v = some out → out.1.length ≤ 2201
    exact expr_ite_eval_cases (t := .opt (.prod (.list spqrPrevEntryT) BV256)) _ .none _ ρ1 PostOpt
      (fun _ _ h => by cases h)
      (fun _ => expr_ite_eval_cases (t := .opt (.prod (.list spqrPrevEntryT) BV256)) _ .none _ ρ1 PostOpt
        (fun _ _ h => by cases h)
        (fun _ => expr_ite_eval_cases (t := .opt (.prod (.list spqrPrevEntryT) BV256)) _ .none inner3 ρ1 PostOpt
          (fun _ _ h => by cases h)
          (fun _ => hinner3.2.1)))
  · have hwIte3 : exprWork WD.f
        (.ite (liftExpr (e2ePureOp .u32Lt (.pair (e2ePureOp .u32Add
            (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v0))))) (.fst (.snd (.snd .v0)))) :
            Expr _ (argsT :: Γ) .bool)) .none inner3) ρ1 ≤ 500000 + 600000000 :=
      exprWork_ite_le hc3.2 (Nat.zero_le _) hinner3.2.2
    have hwIte2 : exprWork WD.f (.ite (liftExpr (e2ePureOp .u32Lt (.pair (e2ePureOp .u32Sub
            (.pair (e2ePureOp (.u32Lit 0xffffffff#32) .unit) (.snd (.snd (.snd .v0)))))
            (.fst (.snd .v0))) : Expr _ (argsT :: Γ) .bool)) .none _) ρ1 ≤
        750000 + (500000 + 600000000) :=
      exprWork_ite_le hc2.2 (Nat.zero_le _) hwIte3
    let ite1 : Expr ((aSessOpsM)) (liftCtx (Pt := Pt) (argsT :: Γ)) (.opt (.prod (.list spqrPrevEntryT) BV256)) :=
      .ite (.not (sessPureOp (.bytesEq 35 35) (.pair (liftExpr (.snd (.fst .v0) : Expr _ (argsT :: Γ) (EB 35)))
            (sessPureOp (.bytesLit 35 []) .unit)))) .none
        (.ite (liftExpr (e2ePureOp .u32Lt (.pair (e2ePureOp .u32Sub
            (.pair (e2ePureOp (.u32Lit 0xffffffff#32) .unit) (.snd (.snd (.snd .v0)))))
            (.fst (.snd .v0))) : Expr _ (argsT :: Γ) .bool)) .none
          (.ite (liftExpr (e2ePureOp .u32Lt (.pair (e2ePureOp .u32Add
              (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v0))))) (.fst (.snd (.snd .v0)))) :
              Expr _ (argsT :: Γ) .bool)) .none inner3))
    have hwIte1 : exprWork WD.f ite1 ρ1 ≤ 70000000 + (750000 + (500000 + 600000000)) :=
      exprWork_ite_le hc1Work (Nat.zero_le _) hwIte2
    have h30 : (2 ^ 30 : ℕ) = 1073741824 := by norm_num
    have hwEnt : exprWork WD.f entA ρ ≤ Bent := hent.2
    have hwTl : exprWork WD.f tlA ρ ≤ Btl := htl.2.2
    have hwAt : exprWork WD.f atA ρ ≤ Bat := hat.2
    have hwCur : exprWork WD.f curA ρ ≤ Bcur := hcur.2
    have hwOoo : exprWork WD.f oooA ρ ≤ Booo := hooo.2
    change ((exprWork WD.f entA ρ + exprWork WD.f tlA ρ) +
      (exprWork WD.f atA ρ + (exprWork WD.f curA ρ + exprWork WD.f oooA ρ))) +
      exprWork WD.f ite1 ρ1 ≤ Bent + Btl + Bat + Bcur + Booo + 2 ^ 30
    omega

/-- Direct `exprFitsW ∧ entriesGc.length ≤ 4201 ∧ exprWork` for
`liftExpr (spqrPrevGcExpr entries curKey maxOoo trimSize)`. -/
theorem lift_spqrPrevGcExpr_ok
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (e2eSig ℓ))}
 (entries : Expr ((csE2eOps)) Γ (.list EPrevEntryT))
 (curKey maxOoo : Expr ((csE2eOps)) Γ EU32)
 (trimSize : Expr ((csE2eOps)) Γ .nat)
 (ρ : Env (liftCtx (Pt := Pt) Γ))
 {Bent Bcur Booo Btr : ℕ}
 (hent : exprFitsW w (sEnc) ((csLiftE) entries) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) entries) ρ ≤ Bent)
 (hcur : exprFitsW w (sEnc) ((csLiftE) curKey) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) curKey) ρ ≤ Bcur)
 (hooo : exprFitsW w (sEnc) ((csLiftE) maxOoo) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) maxOoo) ρ ≤ Booo)
 (htr : exprFitsW w (sEnc) ((csLiftE) trimSize) ρ ∧ exprWork (WD16 (by omega) qc).f ((csLiftE) trimSize) ρ ≤ Btr) :
    let e := (csLiftE) (spqrPrevGcExpr entries curKey maxOoo trimSize)
    exprFitsW w (sEnc) e ρ ∧ (∀ esGc, e.eval ρ = some esGc → esGc.length ≤ 4201) ∧
      exprWork ((WD16 (by omega) qc)).f e ρ ≤
        Bent + Bcur + Booo + Btr + 2 ^ 31 := by
  intro e
  let WD := (WD16 (by omega) qc)
  have hcap : Fits w 4201 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h0 : Fits w 0 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h1 : Fits w 1 := fits_of_lt_2pow64 hw64 (by norm_num)
  let entA := (csLiftE) entries
  let curA := (csLiftE) curKey
  let oooA := (csLiftE) maxOoo
  let trA := (csLiftE) trimSize
  let es := (entA.eval ρ).take 4201
  have hesLen : es.length ≤ 4201 := List.length_take_le 4201 (entA.eval ρ)
  let argsT : Ty (e2eSig ℓ) := .prod (.list EPrevEntryT) (.prod EU32 (.prod EU32 .nat))
  let ρ1 : Env (liftCtx (Pt := Pt) (argsT :: Γ)) := .cons (es, (curA.eval ρ, (oooA.eval ρ, trA.eval ρ))) ρ
  let ρ2 : Env (liftCtx (Pt := Pt) (.nat :: argsT :: Γ)) := .cons es.length ρ1
  -- Guard 2: u32Lt (curKey, maxOoo)
  have hc2 := sessPureScalar_ok hw64 hw192 qc .u32Lt
    (liftExpr (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1))) :
      Expr _ (.nat :: argsT :: Γ) (.prod EU32 EU32))) ρ2 (Ba := 0)
    ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
  -- horizon := u32Sub (curKey, maxOoo)
  have hhor := sessPureScalar_ok hw64 hw192 qc .u32Sub
    (liftExpr (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1))) :
      Expr _ (.nat :: argsT :: Γ) (.prod EU32 EU32))) ρ2 (Ba := 0)
    ⟨⟨trivial, trivial⟩, le_rfl⟩ (valFitsW_bv32 hw64 _)
  let ρ3 : Env (liftCtx (Pt := Pt) (EU32 :: .nat :: argsT :: Γ)) := .cons (curA.eval ρ - oooA.eval ρ) ρ2
  -- Fold 1: load table
  have hu0 := sessPureScalar_ok hw64 hw192 qc (.u32Lit 0#32) .unit ρ3 (Ba := 0)
    ⟨trivial, le_rfl⟩ (valFitsW_bv32 hw64 _)
  have hb0 := sessPureScalar_ok hw64 hw192 qc (.bv256Lit 0#256) .unit ρ3 (Ba := 0)
    ⟨trivial, le_rfl⟩ (valFitsW_bv256 hw64 _)
  let fb1 := (csLiftE)
    (.letE (.sub (.fst .v1) (.nat 1)) (.pair .v0 (.tset (.snd .v2) .v0 .v1)) :
      Expr _ (EPrevEntryT :: .prod .nat (.tbl EPrevEntryT) :: EU32 :: .nat :: argsT :: Γ)
        (.prod .nat (.tbl EPrevEntryT)))
  have hfold1 := foldrB_pure_ok (sEnc) WD.f 4201
    (liftExpr (.fst .v2 : Expr _ (EU32 :: .nat :: argsT :: Γ) (.list EPrevEntryT)))
    (liftExpr (.pair .v1 (.tconst (.pair (e2ePureOp (.u32Lit 0#32) .unit) (e2ePureOp (.bv256Lit 0#256) .unit))) :
      Expr _ (EU32 :: .nat :: argsT :: Γ) (.prod .nat (.tbl EPrevEntryT))))
    fb1 ρ3 (fun _ => True) (fun _ _ => True) 0 500000 0 hcap
    ⟨trivial, (fun _ _ => trivial), le_rfl⟩
    ⟨⟨trivial, ⟨hu0.1, hb0.1⟩⟩, trivial,
      by
        have hw1 := hu0.2; have hw2 := hb0.2
        dsimp only [WD, liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, sessPureOp,
          Expr.v1, liftVar, exprWork] at hw1 hw2 ⊢
        omega⟩
    (fun _ _ _ _ _ _ => ⟨⟨⟨trivial, h1⟩, trivial, trivial, trivial, trivial⟩, trivial, le_rfl⟩)
  let tbl0 := ((Expr.foldrB 4201 (liftExpr (.fst .v2 : Expr _ (EU32 :: .nat :: argsT :: Γ) (.list EPrevEntryT)))
    (liftExpr (.pair .v1 (.tconst (.pair (e2ePureOp (.u32Lit 0#32) .unit) (e2ePureOp (.bv256Lit 0#256) .unit))) :
      Expr _ (EU32 :: .nat :: argsT :: Γ) (.prod .nat (.tbl EPrevEntryT)))) fb1).eval ρ3).2
  let ρ4 : Env (liftCtx (Pt := Pt) (.tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ)) := .cons tbl0 ρ3
  -- Fold 2: partition / GC loop
  let gcAccT : Ty (e2eSig ℓ) := .prod .nat (.prod .nat (.tbl EPrevEntryT))
  let fb2 := (csLiftE)
    (.ite (.lt (.fst .v1) (.fst (.snd .v1)))
      (.ite (e2ePureOp .u32Lt (.pair (.fst (.tget (.snd (.snd .v1)) (.fst .v1))) .v3))
        (.letE (.sub (.fst (.snd .v1)) (.nat 1)) (.pair (.fst .v2) (.pair .v0
            (.tset (.snd (.snd .v2)) (.fst .v2) (.tget (.snd (.snd .v2)) .v0)))))
        (.pair (.add (.fst .v1) (.nat 1)) (.snd .v1)))
      .v1 :
      Expr _ (EPrevEntryT :: gcAccT :: .tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ) gcAccT)
  have hfold2 := foldrB_pure_ok (sEnc) WD.f 4201
    (liftExpr (.fst .v3 : Expr _ (.tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ) (.list EPrevEntryT)))
    (liftExpr (.pair (.nat 0) (.pair .v2 .v0) : Expr _ (.tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ) gcAccT))
    fb2 ρ4 (fun _ => True) (fun _ acc => acc.2.1 ≤ 4201) 0 0 250000 hcap
    ⟨trivial, (fun _ _ => trivial), le_rfl⟩
    ⟨⟨h0, trivial, trivial⟩, hesLen, le_rfl⟩
    (fun _ x acc _ _ hacc => by
      rcases acc with ⟨lo, hi, tbl⟩
      let loN : ℕ := lo
      let hiN : ℕ := hi
      have hacc' : hiN ≤ 4201 := hacc
      let ρs : Env (liftCtx (Pt := Pt)
          (EPrevEntryT :: gcAccT :: .tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ)) :=
        .cons x (.cons (lo, (hi, tbl)) ρ4)
      have hcmp := sessPureScalar_ok hw64 hw192 qc .u32Lt
        (liftExpr (.pair (.fst (.tget (.snd (.snd .v1)) (.fst .v1))) .v3 :
          Expr _ (EPrevEntryT :: gcAccT :: .tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ)
            (.prod EU32 EU32))) ρs (Ba := 0)
        ⟨⟨⟨trivial, trivial⟩, trivial⟩, le_rfl⟩ trivial
      refine ⟨exprFitsW_ite ⟨trivial, trivial⟩
          (fun hlt => by
            have hlt' : loN < hiN := by
              dsimp only [ρs, liftExpr, Expr.v1, liftVar, Expr.eval] at hlt
              exact of_decide_eq_true hlt
            have hfitAdd : Fits w (loN + 1) := fits_of_lt_2pow64 hw64 (by omega)
            exact exprFitsW_ite hcmp.1
              (fun _ => ⟨⟨trivial, h1⟩, trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩⟩)
              (fun _ => ⟨⟨trivial, h1, hfitAdd⟩, trivial⟩))
          (fun _ => trivial),
        expr_ite_eval_cases (t := liftTy (Pt := Pt) gcAccT) _ _ _ ρs (fun v => v.2.1 ≤ 4201)
          (fun _ => expr_ite_eval_cases (t := liftTy (Pt := Pt) gcAccT) _ _ _ ρs (fun v => v.2.1 ≤ 4201)
            (fun _ => (Nat.sub_le hiN 1).trans hacc')
            (fun _ => hacc'))
          (fun _ => hacc'),
        ?_⟩
      have hwInner : exprWork WD.f
          (liftExpr (.ite (e2ePureOp .u32Lt (.pair (.fst (.tget (.snd (.snd .v1)) (.fst .v1))) .v3))
            (.letE (.sub (.fst (.snd .v1)) (.nat 1)) (.pair (.fst .v2) (.pair .v0
                (.tset (.snd (.snd .v2)) (.fst .v2) (.tget (.snd (.snd .v2)) .v0)))))
            (.pair (.add (.fst .v1) (.nat 1)) (.snd .v1)) :
            Expr _ (EPrevEntryT :: gcAccT :: .tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ) gcAccT))
          ρs ≤ 250000 + 0 :=
        exprWork_ite_le hcmp.2 (Nat.zero_le _) (Nat.zero_le _)
      exact (exprWork_ite_le (Nat.zero_le 0) hwInner (Nat.zero_le _)).trans (by omega))
  let sFin := (Expr.foldrB 4201 (liftExpr (.fst .v3 : Expr _ (.tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ)
      (.list EPrevEntryT)))
    (liftExpr (.pair (.nat 0) (.pair .v2 .v0) :
      Expr _ (.tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ) gcAccT)) fb2).eval ρ4
  let ρ5 : Env (liftCtx (Pt := Pt) (gcAccT :: .tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ)) := .cons sFin ρ4
  -- Fold 3: read slice
  let fb3 := (csLiftE)
    (.letE (.sub (.fst .v1) (.nat 1)) (.pair .v0 (.ite (.lt .v0 (.fst (.snd .v3)))
          (.cons (.tget (.snd (.snd .v3)) .v0) (.snd .v2))
          (.snd .v2))) :
      Expr _ (EPrevEntryT :: .prod .nat (.list EPrevEntryT) ::
        gcAccT :: .tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ)
        (.prod .nat (.list EPrevEntryT)))
  have hfold3 := foldrB_pure_ok (sEnc) WD.f 4201
    (liftExpr (.fst .v4 : Expr _ (gcAccT :: .tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ) (.list EPrevEntryT)))
    (liftExpr (.pair .v3 .nil : Expr _ (gcAccT :: .tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ)
        (.prod .nat (.list EPrevEntryT))))
    fb3 ρ5 (fun _ => True) (fun j acc => acc.2.length ≤ j) 0 0 0 hcap
    ⟨trivial, (fun _ _ => trivial), le_rfl⟩
    ⟨⟨trivial, trivial⟩, le_rfl, le_rfl⟩
    (fun j x acc hj _ hacc => by
      have hjK : j < 4201 := lt_of_lt_of_le hj (List.length_take_le 4201 _)
      have hfitCons : Fits w (acc.2.length + 1) := fits_of_lt_2pow64 hw64 (by omega)
      refine ⟨⟨⟨trivial, h1⟩, trivial, exprFitsW_ite ⟨trivial, trivial⟩
            (fun _ => ⟨⟨trivial, trivial⟩, trivial, hfitCons⟩) (fun _ => trivial)⟩,
        ?_, le_rfl⟩
      by_cases hc : acc.1 - 1 < sFin.2.1
      · simp only [fb3, ρ5, liftExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval,
          Env.get_cons_zero, Env.get_cons_succ, hc, decide_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [fb3, ρ5, liftExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval,
          Env.get_cons_zero, Env.get_cons_succ, hc, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega)
  let gcCore : Expr ((aSessOpsM)) (liftCtx (Pt := Pt) (.nat :: argsT :: Γ)) (.opt (.list spqrPrevEntryT)) :=
    .letE (liftExpr (e2ePureOp .u32Sub (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))) :
        Expr _ (.nat :: argsT :: Γ) EU32))
      (.letE (.snd (.foldrB 4201 (liftExpr (.fst .v2 : Expr _ (EU32 :: .nat :: argsT :: Γ) (.list EPrevEntryT)))
          (liftExpr (.pair .v1 (.tconst (.pair (e2ePureOp (.u32Lit 0#32) .unit)
              (e2ePureOp (.bv256Lit 0#256) .unit))) :
            Expr _ (EU32 :: .nat :: argsT :: Γ) (.prod .nat (.tbl EPrevEntryT)))) fb1))
        (.letE (.foldrB 4201 (liftExpr (.fst .v3 : Expr _ (.tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ)
              (.list EPrevEntryT)))
            (liftExpr (.pair (.nat 0) (.pair .v2 .v0) :
              Expr _ (.tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ) gcAccT)) fb2)
          (.some (.snd (.foldrB 4201 (liftExpr (.fst .v4 :
              Expr _ (gcAccT :: .tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ)
                (.list EPrevEntryT)))
            (liftExpr (.pair .v3 .nil : Expr _ (gcAccT :: .tbl EPrevEntryT :: EU32 :: .nat :: argsT :: Γ)
                (.prod .nat (.list EPrevEntryT)))) fb3)))))
  have hgcCore : exprFitsW w (sEnc) gcCore ρ2 ∧ (∀ esGc, gcCore.eval ρ2 = some esGc → esGc.length ≤ 4201) ∧
      exprWork WD.f gcCore ρ2 ≤ 1200000000 := by
    refine ⟨⟨hhor.1, hfold1.1, hfold2.1, hfold3.1⟩, ?_, ?_⟩
    · intro esGc hgc
      change some ((Expr.foldrB 4201 _ _ fb3).eval ρ5).2 = some esGc at hgc
      injection hgc with hgc'; subst hgc'
      exact hfold3.2.1.trans (List.length_take_le 4201 _)
    · have hw0 : exprWork WD.f _ ρ2 ≤ 250000 := hhor.2
      exact (Nat.add_le_add hw0
        (Nat.add_le_add hfold1.2.2 (Nat.add_le_add hfold2.2.2 hfold3.2.2))).trans (by norm_num)
  refine ⟨⟨⟨⟨hcap, hent.1⟩, ⟨hcur.1, ⟨hooo.1, htr.1⟩⟩⟩, trivial,
      exprFitsW_ite ⟨trivial, trivial⟩ (fun _ => trivial) (fun _ =>
        exprFitsW_ite hc2.1 (fun _ => trivial) (fun _ => hgcCore.1))⟩,
    ?_, ?_⟩
  · let PostGc : Option (List (BitVec 32 × BitVec 256)) → Prop :=
      fun v => ∀ esGc, v = some esGc → esGc.length ≤ 4201
    exact expr_ite_eval_cases (t := .opt (.list spqrPrevEntryT))
      _ (liftExpr (.some (.fst .v1) : Expr _ (.nat :: argsT :: Γ) _)) _ ρ2 PostGc
      (fun _ esGc hs => by
        simp only [ρ2, ρ1, liftExpr, Expr.v1, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hs
        injection hs with hs'; subst hs'; exact hesLen)
      (fun _ => expr_ite_eval_cases (t := .opt (.list spqrPrevEntryT)) _ .none gcCore ρ2 PostGc
        (fun _ _ h => by cases h)
        (fun _ => hgcCore.2.1))
  · have hwIte2 : exprWork WD.f
        (.ite (liftExpr (e2ePureOp .u32Lt (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))) :
          Expr _ (.nat :: argsT :: Γ) .bool)) .none gcCore) ρ2 ≤ 250000 + 1200000000 :=
      exprWork_ite_le hc2.2 (Nat.zero_le _) hgcCore.2.2
    let ite1 : Expr ((aSessOpsM)) (liftCtx (Pt := Pt) (.nat :: argsT :: Γ)) (.opt (.list spqrPrevEntryT)) :=
      .ite (liftExpr (.lt .v0 (.snd (.snd (.snd .v1))) : Expr _ (.nat :: argsT :: Γ) .bool))
        (liftExpr (.some (.fst .v1) : Expr _ (.nat :: argsT :: Γ) _))
        (.ite (liftExpr (e2ePureOp .u32Lt (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))) :
          Expr _ (.nat :: argsT :: Γ) .bool)) .none gcCore)
    have hwIte1 : exprWork WD.f ite1 ρ2 ≤ 0 + (250000 + 1200000000) :=
      exprWork_ite_le (Nat.zero_le 0) (Nat.zero_le _) hwIte2
    have h31 : (2 ^ 31 : ℕ) = 2147483648 := by norm_num
    have hwEnt : exprWork WD.f entA ρ ≤ Bent := hent.2
    have hwCur : exprWork WD.f curA ρ ≤ Bcur := hcur.2
    have hwOoo : exprWork WD.f oooA ρ ≤ Booo := hooo.2
    have hwTr : exprWork WD.f trA ρ ≤ Btr := htr.2
    change ((0 + exprWork WD.f entA ρ) + (exprWork WD.f curA ρ + (exprWork WD.f oooA ρ + exprWork WD.f trA ρ))) +
      (0 + exprWork WD.f ite1 ρ2) ≤ Bent + Bcur + Booo + Btr + 2 ^ 31
    omega

/-- Polymorphic `SessOK` for `liftCompEmpty (spqrKeyAdvanceComp … ctr0 next0 entries0 atIdx maxOoo)`. -/
theorem lift_spqrKeyAdvanceComp_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseIM) (sReFnM (by omega)))) (qc : QueryCode (sBaseIM))
 (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
 (ctr0 : Expr ((csE2eOps)) Γ EU32)
 (next0 : Expr ((csE2eOps)) Γ (EB 32))
 (entries0 : Expr ((csE2eOps)) Γ (.list EPrevEntryT))
 (atIdx maxOoo : Expr ((csE2eOps)) Γ EU32)
 {Bctr Bnxt Bent Bat Booo : ℕ}
 (hctr : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) ctr0
 exprFitsW w (sEnc) e ρ ∧ exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bctr)
 (hnxt : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) next0
 exprFitsW w (sEnc) e ρ ∧ (sEnc (.bytes 32) (e.eval ρ)).length ≤ 2 ^ 23 ∧
 exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bnxt)
 (hent : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) entries0
 exprFitsW w (sEnc) e ρ ∧ exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bent)
 (hat : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) atIdx
 exprFitsW w (sEnc) e ρ ∧ exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bat)
 (hooo : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) maxOoo
 exprFitsW w (sEnc) e ρ ∧ exprWork ((WD16 (by omega) qc)).f e ρ ≤ Booo)
 (hqctr : qFree (sTblLM) ((csLiftE) ctr0) = true)
 (hqnxt : qFree (sTblLM) ((csLiftE) next0) = true)
 (hqent : qFree (sTblLM) ((csLiftE) entries0) = true)
 (hqat : qFree (sTblLM) ((csLiftE) atIdx) = true)
 (hqooo : qFree (sTblLM) ((csLiftE) maxOoo) = true) :
    SOKw A (WD16 (by omega) qc) P
      ((lReCM (by omega))
        ((csLiftCE) (spqrKeyAdvanceComp (emptyE2EIface (withAtomicSmp I)) ctr0 next0 entries0 atIdx maxOoo)))
      (fun _ y => ∀ s1, y = some s1 → (sEnc (.bytes 32) s1.2.1).length ≤ 2 ^ 23)
      (Bctr + Bnxt + Bent + Bat + Booo + 25000 * w + 2 ^ 35 + 2 ^ 34) := by
  let WD := (WD16 (by omega) qc)
  have h0 : Fits w 0 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h1 : Fits w 1 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h32f : Fits w 32 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h4201 : Fits w 4201 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h25000 : Fits w 25000 := fits_of_lt_2pow64 hw64 (by norm_num)
  let argsT : Ty (e2eSig ℓ) := .prod (.prod EU32 (EB 32)) (.prod (.list EPrevEntryT) (.prod EU32 EU32))
  dsimp only [spqrKeyAdvanceComp, spqrKeyAdvanceFuelComp, spqrKeyAdvanceStep, spqrChainNextKeyC]
  rw [hlcBind, hlcRet, hlcBind, hlcRet, hlcIte, hlcIte, hlcRet, hlcRet]
  have hqargs : qFree ((sTblLM))
      ((csLiftE) (.pair (.pair ctr0 next0) (.pair entries0 (.pair atIdx maxOoo)))) = true := by
    simp only [liftExpr, qFree, hqctr, hqnxt, hqent, hqat, hqooo, Bool.and_self]
  -- 1. bind args
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (p : (liftTy (Pt := Pt) argsT).denote) =>
      (sEnc (.bytes 32) p.1.2).length ≤ 2 ^ 23)
    (B₁ := Bctr + Bnxt + Bent + Bat + Booo) (B₂ := 25000 * w + 2 ^ 35 + 2 ^ 34)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD hqargs (fun ρ hp hρ => ⟨⟨(hctr ρ hp hρ).1, (hnxt ρ hp hρ).1⟩,
        ⟨(hent ρ hp hρ).1, ⟨(hat ρ hp hρ).1, (hooo ρ hp hρ).1⟩⟩⟩)
      (fun ρ hp hρ => (hnxt ρ hp hρ).2.1)
      (fun ρ hp hρ =>
        (Nat.add_le_add (Nat.add_le_add (hctr ρ hp hρ).2 (hnxt ρ hp hρ).2.2) (Nat.add_le_add (hent ρ hp hρ).2
            (Nat.add_le_add (hat ρ hp hρ).2 (hooo ρ hp hρ).2))).trans (by omega)))
    ?_
    (by omega)
  -- 2. bind (rem, maxOooNat)
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun (ρ1 : Env (liftCtx (Pt := Pt) (argsT :: Γ))) _ =>
      (sEnc (.bytes 32) (envHd ρ1).1.2).length ≤ 2 ^ 23)
    (B₁ := 1000000) (B₂ := 25000 * w + 2 ^ 35 + 2 ^ 33)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl (fun ρ1 _ _ => by
        have hu1 := sessPureU32ToNat_ok hw64 hw192 qc
          (liftExpr (.fst (.snd (.snd .v0)) : Expr _ (argsT :: Γ) EU32)) ρ1 (Ba := 0)
          ⟨trivial, le_rfl⟩
        have hu2 := sessPureU32ToNat_ok hw64 hw192 qc
          (liftExpr (.fst (.fst .v0) : Expr _ (argsT :: Γ) EU32)) ρ1 (Ba := 0)
          ⟨trivial, le_rfl⟩
        have hu3 := sessPureU32ToNat_ok hw64 hw192 qc
          (liftExpr (.snd (.snd (.snd .v0)) : Expr _ (argsT :: Γ) EU32)) ρ1 (Ba := 0)
          ⟨trivial, le_rfl⟩
        exact ⟨⟨⟨hu1.1, hu2.1⟩, h1⟩, hu3.1⟩)
      (fun _ hp1 _ => hp1.2)
      (fun ρ1 _ _ => by
        have hu1 := sessPureU32ToNat_ok hw64 hw192 qc
          (liftExpr (.fst (.snd (.snd .v0)) : Expr _ (argsT :: Γ) EU32)) ρ1 (Ba := 0)
          ⟨trivial, le_rfl⟩
        have hu2 := sessPureU32ToNat_ok hw64 hw192 qc
          (liftExpr (.fst (.fst .v0) : Expr _ (argsT :: Γ) EU32)) ρ1 (Ba := 0)
          ⟨trivial, le_rfl⟩
        have hu3 := sessPureU32ToNat_ok hw64 hw192 qc
          (liftExpr (.snd (.snd (.snd .v0)) : Expr _ (argsT :: Γ) EU32)) ρ1 (Ba := 0)
          ⟨trivial, le_rfl⟩
        exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hu1.2 hu2.2) (Nat.zero_le 0))
          hu3.2).trans (by norm_num)))
    ?_
    (by omega)
  -- 3. ite (0 < rem)
  refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 0) (Bt := 25000 * w + 2 ^ 35 + 2 ^ 33) rfl
    (fun _ _ _ => ⟨⟨h0, trivial⟩, le_rfl⟩) ?_ (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl
      (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
      (fun ρ2 hp2 _ s1 hs1 => by
        rcases ρ2 with (_ | ⟨_, _ | ⟨⟨⟨c0, n0⟩, _⟩, _⟩⟩)
        simp only [liftExpr, Expr.v1, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hs1
        injection hs1 with hs1'; subst hs1'
        exact hp2.1.2)
      (fun _ _ _ => Nat.zero_le _))
    (by omega)
  -- 4. ite (bytesLen next0 == 32 ∧ no_ovf)
  let Γ2 : List (Ty (e2eSig ℓ)) := .prod .nat .nat :: argsT :: Γ
  refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 60000000) (Bt := 25000 * w + 2 ^ 35 + 2 ^ 32) rfl
    (fun ρ2 hp2 _ => by
      rcases ρ2 with (_ | ⟨rn, _ | ⟨⟨⟨c0, n0⟩, rArgs⟩, ρ0⟩⟩)
      let ρ2' : Env (liftCtx (Pt := Pt) Γ2) := .cons rn (.cons ((c0, n0), rArgs) ρ0)
      have hn0Enc : (sEnc (.bytes 32) n0).length ≤ 2 ^ 23 := hp2.1.2
      rw [aEnc_bytes_length] at hn0Enc
      have h23 : (2 ^ 23 : ℕ) = 8388608 := by norm_num
      have hn0Len : n0.length ≤ 1000000 := by omega
      have hbl := sessPureOp_direct_ok hw64 hw192 qc (.bytesLen 32)
        (liftExpr (.snd (.fst .v1) : Expr _ Γ2 (EB 32))) ρ2' (Ba := 0) (Bio := 35000) (by norm_num)
        ⟨trivial, le_rfl⟩ (by show Fits w n0.length; exact fits_of_lt_2pow64 hw64 (by omega))
        (by
          change (B (ℓ := ℓ) (Pt := Pt) 32).io n0 + (bits n0.length / 256 + 1) ≤ 35000
          rw [ty_io_bytes]
          have := bits_le_64_of_lt (by omega : n0.length < 2 ^ 64)
          omega)
      have hlMax := sessPureScalar_ok hw64 hw192 qc (.u32Lit 0xffffffff#32) .unit ρ2' (Ba := 0)
        ⟨trivial, le_rfl⟩ (valFitsW_bv32 hw64 _)
      have hl1 := sessPureScalar_ok hw64 hw192 qc (.u32Lit 1#32) .unit ρ2' (Ba := 0)
        ⟨trivial, le_rfl⟩ (valFitsW_bv32 hw64 _)
      have hsubA := sessPureScalar_ok hw64 hw192 qc .u32Sub
        (.pair (sessPureOp (.u32Lit 0xffffffff#32) .unit)
          (liftExpr (.snd (.snd (.snd .v1)) : Expr _ Γ2 EU32))) ρ2' (Ba := 250000)
        ⟨⟨hlMax.1, trivial⟩, by change exprWork _ _ ρ2' + 0 ≤ 250000; have := hlMax.2; omega⟩
        (valFitsW_bv32 hw64 _)
      have hsubB := sessPureScalar_ok hw64 hw192 qc .u32Sub
        (.pair (liftExpr (.fst (.snd (.snd .v1)) : Expr _ Γ2 EU32))
          (sessPureOp (.u32Lit 1#32) .unit)) ρ2' (Ba := 250000)
        ⟨⟨trivial, hl1.1⟩, by change 0 + exprWork _ _ ρ2' ≤ 250000; have := hl1.2; omega⟩
        (valFitsW_bv32 hw64 _)
      have hltAB := sessPureScalar_ok hw64 hw192 qc .u32Lt
        (.pair (sessPureOp .u32Sub (.pair (sessPureOp (.u32Lit 0xffffffff#32) .unit)
            (liftExpr (.snd (.snd (.snd .v1)) : Expr _ Γ2 EU32))))
          (sessPureOp .u32Sub (.pair (liftExpr (.fst (.snd (.snd .v1)) : Expr _ Γ2 EU32))
            (sessPureOp (.u32Lit 1#32) .unit)))) ρ2' (Ba := 1000000)
        ⟨⟨hsubA.1, hsubB.1⟩, by
          have hwA := hsubA.2; have hwB := hsubB.2
          change exprWork _ _ ρ2' + exprWork _ _ ρ2' ≤ 1000000; omega⟩
        trivial
      refine ⟨⟨⟨hbl.1, h32f⟩, hltAB.1⟩, ?_⟩
      have hcostBl : (atomicPureOps ℓ Pt).cost (.bytesLen 32) ≤ 20 := by
        have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
        have hb32 : bits 32 = 6 := by decide
        simp only [atomicPureOps, AtomicPureOp.cost, hp32, hb32]; omega
      have hwBl : exprWork WD.f (sessPureOp (.bytesLen 32) (liftExpr (.snd (.fst .v1) : Expr _ Γ2 (EB 32)))) ρ2' ≤
          57000000 :=
        hbl.2.trans (by omega)
      exact (Nat.add_le_add (Nat.add_le_add hwBl (Nat.zero_le 0)) hltAB.2).trans (by norm_num))
    ?_
    ret_none_sessOK
    (by omega)
  -- 5. bind (Comp.iter 25000 ...) -> ret (.some (... appendL 4201 ... spqrListRevExpr 2000 ...))
  rw [hlcBind, hlcRet]
  change SOKw A WD _
    ((lReCM (by omega)) (.bind (.iter 25000
          (liftExpr (.pair (.fst .v0) (.pair .nil (.pair (.snd (.fst .v1)) (.fst (.fst .v1)))) :
            Expr _ Γ2 (spqrCatchAccT ℓ)))
          (liftCompEmpty (spqrKeyAdvanceStep (emptyE2EIface (withAtomicSmp I)))))
        (.ret (liftExpr (.some (.pair (.snd (.snd (.snd .v0))) (.pair (.fst (.snd (.snd .v0)))
            (.appendL 4201 (.fst (.snd .v2)) (spqrListRevExpr 2000
                (.pair (e2ePureOp (.u32Lit 0#32) .unit) (e2ePureOp (.bv256Lit 0#256) .unit))
                (.fst (.snd .v0)))))))))))
    _ (25000 * w + 2 ^ 35 + 2 ^ 32)
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (acc : (liftTy (Pt := Pt) (spqrCatchAccT ℓ)).denote) =>
      acc.2.1.length ≤ 25000 ∧ (sEnc (.bytes 32) acc.2.2.1).length ≤ 1024)
    (B₁ := 25000 * w + 2 ^ 35) (B₂ := 2 ^ 32)
    ?_
    ?_
    (by omega)
  · refine liftSessReC_iter_qFree_sessOK (by omega)
      (Inv := fun _ i (acc : (liftTy (Pt := Pt) (spqrCatchAccT ℓ)).denote) =>
        acc.2.1.length ≤ i ∧ (sEnc (.bytes 32) acc.2.2.1).length ≤ 1024)
      (Bi := 0) (Bb := w + 1100000) h25000 rfl
      (fun ρ2 hp2 _ => by
        rcases ρ2 with (_ | ⟨rn, _ | ⟨⟨⟨c0, n0⟩, rArgs⟩, ρ0⟩⟩)
        have hcond := hp2.2
        dsimp only [liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, Expr.v1, liftVar] at hcond
        simp only [eval_sessPureOp, Expr.eval, atomicSessionOps, atomicFig8Ops,
          ReductionDsl.atomicFsOps, Ops.sum, atomicPureOps, AtomicPureOp.eval, Env.get,
          Env.get_cons_zero, Env.get_cons_succ, Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hn0Eq32 : n0.length = 32 := of_decide_eq_true hcond.1
        refine ⟨⟨trivial, trivial, trivial, trivial⟩, ⟨le_rfl, ?_⟩, le_rfl⟩
        show (sEnc (.bytes 32) n0).length ≤ 1024
        rw [aEnc_bytes_length, hn0Eq32]; norm_num)
      (fun i hi => by
        dsimp only [spqrKeyAdvanceStep, spqrChainNextKeyC]
        rw [hlcIte, hlcBind, hlcOpt, hlcRet, hlcRet, hlcRet]
        refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 0) (Bt := w + 1100000) rfl
          (fun _ _ _ => ⟨⟨h0, trivial⟩, le_rfl⟩)
          ?_
          (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl (fun _ _ _ => trivial)
            (fun ρs hps _ => by
              rcases ρs with (_ | ⟨acc, _⟩)
              exact ⟨hps.1.2.1.trans (Nat.le_succ i), hps.1.2.2⟩)
            (fun _ _ _ => Nat.zero_le _))
          (by omega)
        -- bind spqrChainNextKey
        refine liftSessReC_bind_sessOK (by omega)
          (R := fun _ (res : Bool × Option (Bytes × BitVec 32 × BitVec 256)) =>
            ∀ out, res.2 = some out → (sEnc (.bytes 32) out.1).length ≤ 1024)
          (B₁ := w + 1100000) (B₂ := 0)
          ?_
          ?_
          (by omega)
        · have ha : SOKw A WD
              (fun ρs : Env (liftCtx (Pt := Pt) (spqrCatchAccT ℓ :: Γ2)) =>
                (sEnc (.bytes 32) (envHd ρs).2.2.1).length ≤ 1024)
              ((lReEM (by
                  omega)) (liftExpr (.snd (.snd .v0) :
                  Expr _ (spqrCatchAccT ℓ :: Γ2) (.prod (EB 32) EU32))))
              (fun _ va =>
                (layEnc (sEnc) (sLayPt ℓ Pt (AtomicSpqrKemOp.spqrChainNextKey.dom ℓ Pt) (noTbl_of_check _ rfl))
                  va).length ≤ 1400) 0 := by
            rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) _ rfl]
            refine SessOK.ret A WD (fun _ _ _ => trivial) (fun ρs hps _ => ?_) (fun _ _ _ => le_rfl)
            rcases ρs with (_ | ⟨⟨remv, revv, nxtv, ctrv⟩, _⟩)
            have hnxt1024 := hps
            simp only [envHd] at hnxt1024
            have hctr32 : (sEnc .u32 ctrv).length = 32 := encode_bv_length ctrv
            simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero]
            rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
              layEnc_sLayPt_base, layEnc_sLayPt_base, List.length_append, hctr32]
            omega
          let K0 := sLayPtK (AtomicSpqrKemOp.spqrChainNextKey.cod ℓ Pt)
          have hK0 : K0 ≤ 800 := by dsimp only [K0, AtomicSpqrKemOp.cod, U32, BV256, B, sLayPtK]; norm_num
          have hcapNk : sessOpAnsCap ℓ (.spqr .spqrChainNextKey) = 1024 := rfl
          have hbd : 0 + 97 * (24 + 1400) + (K0 + 2) * sessOpAnsCap ℓ (.spqr .spqrChainNextKey) + K0 + w + 33000 ≤
              w + 1100000 := by
            rw [hcapNk]
            have hm : (K0 + 2) * 1024 ≤ 802 * 1024 := Nat.mul_le_mul_right 1024 (by omega)
            omega
          change SOKw A WD _
            ((lReEM (by omega)) (sessSpqrKemOp .spqrChainNextKey (liftExpr (.snd (.snd .v0) :
                  Expr _ (spqrCatchAccT ℓ :: Γ2) (.prod (EB 32) EU32)))))
            _ (w + 1100000)
          exact SessOK.conseq
            (liftSessReE_spqrOp_lay_crypto_sessOK hw64 hPt hℓ A qc hCrypto .spqrChainNextKey 1400 ha)
            (fun _ hp => hp.1.2.2)
            (fun _ res _ hres out hout => by
              have hlay := hres.2.1
              rcases res with ⟨okB, out?⟩
              dsimp only at hout; subst hout
              rcases out with ⟨nxt', idx', mk'⟩
              rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
                layEnc_sLayPt_bool, layEnc_sLayPt_opt_some _ (noTbl_of_check _ rfl),
                layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
                layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
                layEnc_sLayPt_base, layEnc_sLayPt_base, layEnc_sLayPt_base, hcapNk] at hlay
              simp only [List.length_append, List.length_singleton, List.length_cons] at hlay
              dsimp only
              omega)
            (by simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact hbd)
        · refine liftSessReC_caseOpt_qFree_sessOK (by omega)
            (Qa := fun _ (out : Bytes × BitVec 32 × BitVec 256) =>
              (sEnc (.bytes 32) out.1).length ≤ 1024)
            (Be := 0) (Bn := 0) rfl
            (fun ρr hpr _ => by
              rcases ρr with (_ | ⟨res, _⟩)
              exact ⟨trivial, le_rfl, fun out hout => by
                simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hout
                exact hpr.2 out hout⟩)
            (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl (fun _ _ _ => trivial)
              (fun ρr hpr _ => by
                rcases ρr with (_ | ⟨_, _ | ⟨acc, _⟩⟩)
                simp only [liftExpr, Expr.v1, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
                exact ⟨hpr.1.1.1.2.1.trans (Nat.le_succ i), hpr.1.1.1.2.2⟩)
              (fun _ _ _ => le_rfl))
            (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl
              (fun ρo hpo _ => by
                rcases ρo with (_ | ⟨out, _ | ⟨res, _ | ⟨acc, _⟩⟩⟩)
                have hlenI : acc.2.1.length ≤ i := hpo.1.1.1.1.2.1
                have hfitCons : Fits w (acc.2.1.length + 1) := fits_of_lt_2pow64 hw64 (by omega)
                exact ⟨⟨trivial, h1⟩, trivial, exprFitsW_ite ⟨trivial, trivial⟩
                    (fun _ => ⟨trivial, trivial, hfitCons⟩) (fun _ => trivial),
                  trivial, trivial⟩)
              (fun ρo hpo _ => by
                rcases ρo with (_ | ⟨⟨nxt', idx', mk'⟩, _ | ⟨res, _ | ⟨⟨remv, revv, nxt0, ctr0'⟩,
                  _ | ⟨⟨remInit, oooNat⟩, _⟩⟩⟩⟩)
                have hlenI : revv.length ≤ i := hpo.1.1.1.1.2.1
                have hnxt' : (sEnc (.bytes 32) nxt').length ≤ 1024 := hpo.2
                by_cases hc : remv - 1 < oooNat
                · simp only [liftExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, liftVar,
                    Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hc, decide_true, ↓reduceIte,
                    List.length_cons]
                  exact ⟨by omega, hnxt'⟩
                · simp only [liftExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, liftVar,
                    Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hc, decide_false,
                    Bool.false_eq_true, ↓reduceIte]
                  exact ⟨by omega, hnxt'⟩)
              (fun _ _ _ => le_rfl))
            (by omega))
      (by
        have h35 : (2 ^ 35 : ℕ) = 34359738368 := by norm_num
        omega)
  · refine liftSessReC_ret_qFree_sessOK (by omega) A WD rfl
      (fun ρf _ _ => by
        have hu0 := sessPureScalar_ok hw64 hw192 qc (.u32Lit 0#32) .unit ρf (Ba := 0)
          ⟨trivial, le_rfl⟩ (valFitsW_bv32 hw64 _)
        have hb0 := sessPureScalar_ok hw64 hw192 qc (.bv256Lit 0#256) .unit ρf (Ba := 0)
          ⟨trivial, le_rfl⟩ (valFitsW_bv256 hw64 _)
        have hrev := lift_spqrListRevExpr_ok hw64 qc 2000 (by norm_num)
          (.pair (e2ePureOp (.u32Lit 0#32) .unit) (e2ePureOp (.bv256Lit 0#256) .unit) :
            Expr _ (spqrCatchAccT ℓ :: Γ2) EPrevEntryT)
          (.fst (.snd .v0)) ρf (Bd := 500000) (Bl := 0)
          ⟨⟨hu0.1, hb0.1⟩, by
            have hw1 := hu0.2; have hw2 := hb0.2
            dsimp only [WD, liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, sessPureOp, exprWork] at hw1 hw2 ⊢
            omega⟩
          ⟨trivial, le_rfl⟩
        exact ⟨trivial, trivial, h4201, trivial, hrev.1⟩)
      (fun ρf hpf _ s1 hs1 => by
        rcases ρf with (_ | ⟨⟨remf, revf, nxtf, ctrf⟩, _⟩)
        have hnxt1024 : (sEnc (.bytes 32) nxtf).length ≤ 1024 := hpf.2.2
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hs1
        injection hs1 with hs1'; subst hs1'
        have h23 : 1024 ≤ (2 ^ 23 : ℕ) := by norm_num
        exact hnxt1024.trans h23)
      (fun ρf _ _ => by
        have hu0 := sessPureScalar_ok hw64 hw192 qc (.u32Lit 0#32) .unit ρf (Ba := 0)
          ⟨trivial, le_rfl⟩ (valFitsW_bv32 hw64 _)
        have hb0 := sessPureScalar_ok hw64 hw192 qc (.bv256Lit 0#256) .unit ρf (Ba := 0)
          ⟨trivial, le_rfl⟩ (valFitsW_bv256 hw64 _)
        have hrev := (lift_spqrListRevExpr_ok hw64 qc 2000 (by norm_num)
          (.pair (e2ePureOp (.u32Lit 0#32) .unit) (e2ePureOp (.bv256Lit 0#256) .unit) :
            Expr _ (spqrCatchAccT ℓ :: Γ2) EPrevEntryT)
          (.fst (.snd .v0)) ρf (Bd := 500000) (Bl := 0)
          ⟨⟨hu0.1, hb0.1⟩, (Nat.add_le_add hu0.2 hb0.2).trans (by norm_num)⟩
          ⟨trivial, le_rfl⟩).2.2
        exact (Nat.add_le_add (Nat.zero_le 0) (Nat.add_le_add (Nat.zero_le 0)
            (Nat.add_le_add (Nat.zero_le 0) hrev))).trans (by norm_num))

/-- Polymorphic `SessOK` for `liftCompEmpty (spqrDirKeyFwdComp …)`: outputs `d'.io ≤ 50000` on
`some (d', mk)`. -/
theorem lift_spqrDirKeyFwdComp_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseIM) (sReFnM (by omega)))) (qc : QueryCode (sBaseIM))
 (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
 (ctr0 : Expr ((csE2eOps)) Γ EU32)
 (next0 : Expr ((csE2eOps)) Γ (EB 32))
 (entriesInit : Expr ((csE2eOps)) Γ (.list EPrevEntryT))
 (atIdx maxOoo : Expr ((csE2eOps)) Γ EU32)
 (trimSize : Expr ((csE2eOps)) Γ .nat)
 {Bctr Bnxt Bent Bat Booo Btr : ℕ}
 (hctr : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) ctr0
 exprFitsW w (sEnc) e ρ ∧ exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bctr)
 (hnxt : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) next0
 exprFitsW w (sEnc) e ρ ∧ (sEnc (.bytes 32) (e.eval ρ)).length ≤ 2 ^ 23 ∧
 exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bnxt)
 (hent : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) entriesInit
 exprFitsW w (sEnc) e ρ ∧ exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bent)
 (hat : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) atIdx
 exprFitsW w (sEnc) e ρ ∧ exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bat)
 (hooo : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) maxOoo
 exprFitsW w (sEnc) e ρ ∧ exprWork ((WD16 (by omega) qc)).f e ρ ≤ Booo)
 (htr : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) trimSize
 exprFitsW w (sEnc) e ρ ∧ exprWork ((WD16 (by omega) qc)).f e ρ ≤ Btr)
 (hqctr : qFree (sTblLM) ((csLiftE) ctr0) = true)
 (hqnxt : qFree (sTblLM) ((csLiftE) next0) = true)
 (hqent : qFree (sTblLM) ((csLiftE) entriesInit) = true)
 (hqat : qFree (sTblLM) ((csLiftE) atIdx) = true)
 (hqooo : qFree (sTblLM) ((csLiftE) maxOoo) = true)
 (hqtr : qFree (sTblLM) ((csLiftE) trimSize) = true) :
    SOKw A (WD16 (by omega) qc) P
      ((lReCM (by omega)) ((csLiftCE) (spqrDirKeyFwdComp (emptyE2EIface (withAtomicSmp I))
            ctr0 next0 entriesInit atIdx maxOoo trimSize)))
      (fun _ y => ∀ out, y = some out → (spqrDirT (ℓ := ℓ) (Pt := Pt)).io out.1 ≤ 50000)
      (Bctr + Bnxt + Bent + Bat + Booo + Btr + 25001 * w + 2 ^ 36) := by
  let WD := (WD16 (by omega) qc)
  let argsT : Ty (e2eSig ℓ) :=
    .prod (.prod EU32 (EB 32)) (.prod (.list EPrevEntryT) (.prod EU32 (.prod EU32 .nat)))
  let advT : Ty (e2eSig ℓ) := .prod EU32 (.prod (EB 32) (.list EPrevEntryT))
  unfold spqrDirKeyFwdComp
  rw [hlcBind, hlcRet, hlcBind, hlcOpt, hlcRet, hlcOpt, hlcRet]
  have hqargs : qFree ((sTblLM)) ((csLiftE) (.pair (.pair ctr0 next0)
          (.pair entriesInit (.pair atIdx (.pair maxOoo trimSize))))) = true := by
    simp only [liftExpr, qFree, hqctr, hqnxt, hqent, hqat, hqooo, hqtr, Bool.and_self]
  -- 1. bind args
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (p : (liftTy (Pt := Pt) argsT).denote) =>
      (sEnc (.bytes 32) p.1.2).length ≤ 2 ^ 23)
    (B₁ := Bctr + Bnxt + Bent + Bat + Booo + Btr)
    (B₂ := 25001 * w + 2 ^ 36)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD hqargs (fun ρ hp hρ => ⟨⟨(hctr ρ hp hρ).1, (hnxt ρ hp hρ).1⟩,
        ⟨(hent ρ hp hρ).1, ⟨(hat ρ hp hρ).1, ⟨(hooo ρ hp hρ).1, (htr ρ hp hρ).1⟩⟩⟩⟩)
      (fun ρ hp hρ => (hnxt ρ hp hρ).2.1)
      (fun ρ hp hρ =>
        (Nat.add_le_add (Nat.add_le_add (hctr ρ hp hρ).2 (hnxt ρ hp hρ).2.2) (Nat.add_le_add (hent ρ hp hρ).2
            (Nat.add_le_add (hat ρ hp hρ).2 (Nat.add_le_add (hooo ρ hp hρ).2 (htr ρ hp hρ).2)))).trans (by omega)))
    ?_
    (by omega)
  -- 2. bind spqrKeyAdvanceComp
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (y : Option (liftTy (Pt := Pt) advT).denote) =>
      ∀ s1, y = some s1 → (sEnc (.bytes 32) s1.2.1).length ≤ 2 ^ 23)
    (B₁ := 25000 * w + 2 ^ 35 + 2 ^ 34) (B₂ := w + 2 ^ 32)
    (SessOK.conseq (lift_spqrKeyAdvanceComp_sessOK hw64 hw192 hPt hℓ A qc hCrypto
        (Γ := argsT :: Γ) (.fst (.fst .v0)) (.snd (.fst .v0)) (.fst (.snd .v0))
        (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0))))
        (Bctr := 0) (Bnxt := 0) (Bent := 0) (Bat := 0) (Booo := 0)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with (_ | ⟨_, _⟩)
          simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero]
          exact ⟨trivial, hp1.2, le_rfl⟩)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        rfl rfl rfl rfl rfl)
      (fun _ hp => hp) (fun _ _ _ h => h) (by omega))
    ?_
    (by omega)
  -- 3. caseOpt s1
  refine liftSessReC_caseOpt_qFree_sessOK (by omega)
    (Qa := fun _ (s1 : (liftTy (Pt := Pt) advT).denote) =>
      (sEnc (.bytes 32) s1.2.1).length ≤ 2 ^ 23)
    (Be := 0) (Bn := w + 2 ^ 32) rfl
    (fun ρ2 hp2 _ => by
      rcases ρ2 with (_ | ⟨_, _⟩)
      exact ⟨trivial, le_rfl, fun s1 hs1 => by
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hs1
        exact hp2.2 s1 hs1⟩)
    ret_none_sessOK
    ?_
    (by omega)
  -- 4. caseOpt spqrPrevGcExpr
  refine liftSessReC_caseOpt_qFree_sessOK (by omega)
    (Qa := fun _ (esGc : List (BitVec 32 × BitVec 256)) => esGc.length ≤ 4201)
    (Be := 2 ^ 31) (Bn := w + 2 ^ 31) rfl
    (fun ρ3 _ _ => by
      have hgc := lift_spqrPrevGcExpr_ok hw64 hw192 qc (Γ := advT :: .opt advT :: argsT :: Γ)
        (.snd (.snd .v0)) (.fst .v0) (.fst (.snd (.snd (.snd .v2))))
        (.snd (.snd (.snd (.snd .v2)))) ρ3
        (Bent := 0) (Bcur := 0) (Booo := 0) (Btr := 0)
        ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
      exact ⟨hgc.1, by have := hgc.2.2; omega, hgc.2.1⟩)
    ret_none_sessOK
    ?_
    (by omega)
  -- 5. bind spqrChainNextKeyC
  dsimp only [spqrChainNextKeyC]
  rw [hlcBind, hlcOpt, hlcRet, hlcRet]
  let Γ4 : List (Ty (e2eSig ℓ)) := .list EPrevEntryT :: advT :: .opt advT :: argsT :: Γ
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (res : Bool × Option (Bytes × BitVec 32 × BitVec 256)) =>
      ∀ out, res.2 = some out → out.1.length ≤ 120)
    (B₁ := w + 2 ^ 30) (B₂ := 2 ^ 20)
    ?_
    ?_
    (by omega)
  · have ha : SOKw A WD
        (fun ρ4 : Env (liftCtx (Pt := Pt) Γ4) =>
          (sEnc (.bytes 32) (envHd (envTl ρ4)).2.1).length ≤ 2 ^ 23)
        ((lReEM (by omega)) (liftExpr (.pair (.fst (.snd .v1)) (.fst .v1) : Expr _ Γ4 (.prod (EB 32) EU32))))
        (fun _ va =>
          (layEnc (sEnc) (sLayPt ℓ Pt (AtomicSpqrKemOp.spqrChainNextKey.dom ℓ Pt) (noTbl_of_check _ rfl))
            va).length ≤ 2 ^ 23 + 32) 0 := by
      rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) _ rfl]
      refine SessOK.ret A WD (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ4 hp4 _ => ?_) (fun _ _ _ => le_rfl)
      rcases ρ4 with (_ | ⟨esGc, _ | ⟨⟨c1, n1, es1⟩, _⟩⟩)
      have hn1 := hp4
      simp only [envHd, envTl] at hn1
      have hc1 : (sEnc .u32 c1).length = 32 := encode_bv_length c1
      simp only [liftExpr, Expr.v1, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
      rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
        layEnc_sLayPt_base, layEnc_sLayPt_base, List.length_append, hc1]
      omega
    let K0 := sLayPtK (AtomicSpqrKemOp.spqrChainNextKey.cod ℓ Pt)
    have hK0 : K0 ≤ 800 := by dsimp only [K0, AtomicSpqrKemOp.cod, U32, BV256, B, sLayPtK]; norm_num
    have hcapNk : sessOpAnsCap ℓ (.spqr .spqrChainNextKey) = 1024 := rfl
    have hbd : 0 + 97 * (24 + (2 ^ 23 + 32)) +
        (K0 + 2) * sessOpAnsCap ℓ (.spqr .spqrChainNextKey) + K0 + w + 33000 ≤
        w + 2 ^ 30 := by
      rw [hcapNk]
      have hm : (K0 + 2) * 1024 ≤ 802 * 1024 := Nat.mul_le_mul_right 1024 (by omega)
      have h23 : (2 ^ 23 : ℕ) = 8388608 := by norm_num
      have h30 : (2 ^ 30 : ℕ) = 1073741824 := by norm_num
      omega
    change SOKw A WD _
      ((lReEM (by omega)) (sessSpqrKemOp .spqrChainNextKey
          (liftExpr (.pair (.fst (.snd .v1)) (.fst .v1) : Expr _ Γ4 (.prod (EB 32) EU32)))))
      _ (w + 2 ^ 30)
    exact SessOK.conseq
      (liftSessReE_spqrOp_lay_crypto_sessOK hw64 hPt hℓ A qc hCrypto .spqrChainNextKey (2 ^ 23 + 32) ha)
      (fun _ hp => hp.1.1.2)
      (fun _ res _ hres out hout => by
        have hlay := hres.2.1
        rcases res with ⟨okB, out?⟩
        dsimp only at hout; subst hout
        rcases out with ⟨nxt2, idx2, mk2⟩
        have hb : (sEnc (.bytes 32) nxt2).length = 9 * nxt2.length + 1 := aEnc_bytes_length ℓ Pt 32 nxt2
        have hi2 : (sEnc .u32 idx2).length = 32 := encode_bv_length idx2
        have hm2 : (sEnc .bv256 mk2).length = 256 := encode_bv_length mk2
        rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_bool, layEnc_sLayPt_opt_some _ (noTbl_of_check _ rfl),
          layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_base, layEnc_sLayPt_base, layEnc_sLayPt_base, hcapNk] at hlay
        simp only [List.length_append, List.length_singleton, List.length_cons, hb, hi2, hm2] at hlay
        dsimp only
        omega)
      (by simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact hbd)
  · refine liftSessReC_caseOpt_qFree_sessOK (by omega)
      (Qa := fun _ (out : Bytes × BitVec 32 × BitVec 256) => out.1.length ≤ 120)
      (Be := 0) (Bn := 2 ^ 20) rfl
      (fun ρ5 hp5 _ => by
        rcases ρ5 with (_ | ⟨res, _⟩)
        exact ⟨trivial, le_rfl, fun out hout => by
          simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hout
          exact hp5.2 out hout⟩)
      ret_none_sessOK
      (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl
        (fun ρ6 _ _ => by
          have hp35 : ((35 : ℕ+) : ℕ) = 35 := rfl
          have hlit35 := sessPureScalar_ok hw64 hw192 qc (.bytesLit 35 []) .unit ρ6 (Ba := 0)
            ⟨trivial, le_rfl⟩ (valFitsW_bytes_of_le hw64 35 [] (Nat.zero_le _))
            (by scalar_io)
            (by simp only [atomicPureOps, AtomicPureOp.cost, hp35]; norm_num)
          exact ⟨⟨trivial, trivial, trivial, hlit35.1⟩, trivial⟩)
        (fun ρ6 hp6 _ out hout => by
          rcases ρ6 with (_ | ⟨⟨nxt2, ctr2, mk2⟩, _ | ⟨res, _ | ⟨esGc, _⟩⟩⟩)
          have hesGcLen : esGc.length ≤ 4201 := hp6.1.1.1.2
          have hnxt2Len : nxt2.length ≤ 120 := hp6.2
          simp only [liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, Expr.v0, Expr.v2, liftVar,
            Expr.eval, eval_sessPureOp, AtomicPureOp.eval, Env.get_cons_zero,
            Env.get_cons_succ] at hout
          injection hout with hout'; subst hout'
          have hsum : (esGc.map (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io).sum ≤ 3 * 4201 := by
            have hle : ∀ xs : List (BitVec 32 × BitVec 256),
                (xs.map (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io).sum ≤ 3 * xs.length := by
              intro xs
              induction xs with
              | nil => simp
              | cons x tl ih =>
                  rcases x with ⟨i0, k0⟩
                  simp only [List.map_cons, List.sum_cons, List.length_cons]
                  change (Ty.prod U32 BV256).io (i0, k0) + _ ≤ _
                  rw [ty_io_prod, ty_io_u32, ty_io_bv256]
                  omega
            exact (hle esGc).trans (Nat.mul_le_mul_left 3 hesGcLen)
          change (Ty.prod U32 (.prod (B 32) (.prod (.list spqrPrevEntryT) (B 35)))).io
            (ctr2, (nxt2, (esGc, []))) ≤ 50000
          rw [ty_io_prod, ty_io_u32, ty_io_prod, ty_io_bytes, ty_io_prod, ty_io_list, ty_io_bytes]
          simp only [List.length_nil]
          omega)
        (fun ρ6 _ _ => by
          have hp35 : ((35 : ℕ+) : ℕ) = 35 := rfl
          have hlit35 := (sessPureScalar_ok hw64 hw192 qc (.bytesLit 35 []) .unit ρ6 (Ba := 0)
            ⟨trivial, le_rfl⟩ (valFitsW_bytes_of_le hw64 35 [] (Nat.zero_le _))
            (by scalar_io)
            (by simp only [atomicPureOps, AtomicPureOp.cost, hp35]; norm_num)).2
          exact (Nat.add_le_add (Nat.add_le_add (Nat.zero_le 0) (Nat.add_le_add (Nat.zero_le 0)
                (Nat.add_le_add (Nat.zero_le 0) hlit35)))
            (Nat.zero_le 0)).trans (by norm_num)))
      (by omega)

/-- Polymorphic `SessOK` for `liftCompEmpty (spqrDirKeyComp …)`: outputs `d'.io ≤ 50000` on
`some (d', mk)`. -/
theorem lift_spqrDirKeyComp_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseIM) (sReFnM (by omega)))) (qc : QueryCode (sBaseIM))
 (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
 (recvDir : Expr ((csE2eOps)) Γ EDirT)
 (atIdx maxJump maxOoo : Expr ((csE2eOps)) Γ EU32)
 (trimSize : Expr ((csE2eOps)) Γ .nat)
 {Bdir Bat Bmj Booo Btr : ℕ}
 (hdir : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) recvDir
 exprFitsW w (sEnc) e ρ ∧
 (sEnc (.bytes 32) (e.eval ρ).2.1).length ≤ 2 ^ 23 ∧
 (e.eval ρ).2.2.2.length ≤ 1000000 ∧
 exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bdir)
 (hat : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) atIdx
 exprFitsW w (sEnc) e ρ ∧ exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bat)
 (hmj : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) maxJump
 exprFitsW w (sEnc) e ρ ∧ exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bmj)
 (hooo : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) maxOoo
 exprFitsW w (sEnc) e ρ ∧ exprWork ((WD16 (by omega) qc)).f e ρ ≤ Booo)
 (htr : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) trimSize
 exprFitsW w (sEnc) e ρ ∧ exprWork ((WD16 (by omega) qc)).f e ρ ≤ Btr)
 (hqdir : qFree (sTblLM) ((csLiftE) recvDir) = true)
 (hqat : qFree (sTblLM) ((csLiftE) atIdx) = true)
 (hqmj : qFree (sTblLM) ((csLiftE) maxJump) = true)
 (hqooo : qFree (sTblLM) ((csLiftE) maxOoo) = true)
 (hqtr : qFree (sTblLM) ((csLiftE) trimSize) = true) :
    SOKw A (WD16 (by omega) qc) P
      ((lReCM (by omega)) ((csLiftCE) (spqrDirKeyComp (emptyE2EIface (withAtomicSmp I))
            recvDir atIdx maxJump maxOoo trimSize)))
      (fun _ y => ∀ out, y = some out → (spqrDirT (ℓ := ℓ) (Pt := Pt)).io out.1 ≤ 50000)
      (Bdir + Bat + Bmj + Booo + Btr + 25001 * w + 2 ^ 36 + 2 ^ 31) := by
  let WD := (WD16 (by omega) qc)
  let argsT : Ty (e2eSig ℓ) := .prod EDirT (.prod EU32 (.prod EU32 (.prod EU32 .nat)))
  unfold spqrDirKeyComp
  rw [hlcBind, hlcRet, hlcIte, hlcOpt, hlcRet, hlcRet, hlcIte, hlcRet, hlcIte, hlcRet, hlcIte, hlcRet]
  have hqargs : qFree ((sTblLM)) ((csLiftE)
        (.pair recvDir (.pair atIdx (.pair maxJump (.pair maxOoo trimSize))))) = true := by
    simp only [liftExpr, qFree, hqdir, hqat, hqmj, hqooo, hqtr, Bool.and_self]
  -- 1. bind args
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (p : (liftTy (Pt := Pt) argsT).denote) =>
      (sEnc (.bytes 32) p.1.2.1).length ≤ 2 ^ 23 ∧ p.1.2.2.2.length ≤ 1000000)
    (B₁ := Bdir + Bat + Bmj + Booo + Btr)
    (B₂ := 25001 * w + 2 ^ 36 + 2 ^ 31)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD hqargs (fun ρ hp hρ => ⟨(hdir ρ hp hρ).1, ⟨(hat ρ hp hρ).1,
        ⟨(hmj ρ hp hρ).1, ⟨(hooo ρ hp hρ).1, (htr ρ hp hρ).1⟩⟩⟩⟩)
      (fun ρ hp hρ => ⟨(hdir ρ hp hρ).2.1, (hdir ρ hp hρ).2.2.1⟩)
      (fun ρ hp hρ =>
        (Nat.add_le_add (hdir ρ hp hρ).2.2.2 (Nat.add_le_add (hat ρ hp hρ).2 (Nat.add_le_add (hmj ρ hp hρ).2
              (Nat.add_le_add (hooo ρ hp hρ).2 (htr ρ hp hρ).2)))).trans (by omega)))
    ?_
    (by omega)
  -- 2. ite (atIdx < ctr0)
  refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 250000) (Bt := 25001 * w + 2 ^ 36 + 2 ^ 30) rfl
    (fun ρ1 _ _ => by
      have hc := sessPureScalar_ok hw64 hw192 qc .u32Lt
        (liftExpr (.pair (.fst (.snd .v0)) (.fst (.fst .v0)) : Expr _ (argsT :: Γ) (.prod EU32 EU32))) ρ1 (Ba := 0)
        ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
      exact ⟨hc.1, hc.2⟩)
    ?_
    ?_
    (by omega)
  · -- True branch: spqrPrevGetExpr
    refine liftSessReC_caseOpt_qFree_sessOK (by omega)
      (Qa := fun _ (pg : List (BitVec 32 × BitVec 256) × BitVec 256) => pg.1.length ≤ 2201)
      (Be := 2 ^ 30) (Bn := 250000) rfl
      (fun ρ1 hp1 _ => by
        rcases ρ1 with (_ | ⟨⟨⟨ctr0, nxt0, es0, tl0⟩, rArgs⟩, ρ0⟩)
        let ρ1' : Env (liftCtx (Pt := Pt) (argsT :: Γ)) := .cons ((ctr0, (nxt0, (es0, tl0))), rArgs) ρ0
        have hpg := lift_spqrPrevGetExpr_ok hw64 hw192 qc (Γ := argsT :: Γ)
          (.fst (.snd (.snd (.fst .v0)))) (.snd (.snd (.snd (.fst .v0))))
          (.fst (.snd .v0)) (.fst (.fst .v0)) (.fst (.snd (.snd (.snd .v0)))) ρ1'
          (Bent := 0) (Btl := 0) (Bat := 0) (Bcur := 0) (Booo := 0)
          ⟨trivial, le_rfl⟩ ⟨trivial, hp1.1.2.2, le_rfl⟩ ⟨trivial, le_rfl⟩
          ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
        exact ⟨hpg.1, by have := hpg.2.2; omega, hpg.2.1⟩)
      ret_none_sessOK
      (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl
        (fun ρ2 _ _ => by
          have hp35 : ((35 : ℕ+) : ℕ) = 35 := rfl
          have hlit35 := sessPureScalar_ok hw64 hw192 qc (.bytesLit 35 []) .unit ρ2 (Ba := 0)
            ⟨trivial, le_rfl⟩ (valFitsW_bytes_of_le hw64 35 [] (Nat.zero_le _))
            (by scalar_io)
            (by simp only [atomicPureOps, AtomicPureOp.cost, hp35]; norm_num)
          exact ⟨⟨trivial, trivial, trivial, hlit35.1⟩, trivial⟩)
        (fun ρ2 hp2 _ out hout => by
          rcases ρ2 with (_ | ⟨⟨es', mk'⟩, _ | ⟨⟨⟨ctr0, nxt0, es0, tl0⟩, rArgs⟩, ρ0⟩⟩)
          have hes'Len : es'.length ≤ 2201 := hp2.2
          have hnxt0Enc : (sEnc (.bytes 32) nxt0).length ≤ 2 ^ 23 := hp2.1.1.1.2.1
          rw [aEnc_bytes_length] at hnxt0Enc
          have h23 : (2 ^ 23 : ℕ) = 8388608 := by norm_num
          have hnxt0Len : nxt0.length ≤ 932100 := by omega
          simp only [liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, Expr.v0, Expr.v1, liftVar,
            Expr.eval, eval_sessPureOp, AtomicPureOp.eval, Env.get_cons_zero,
            Env.get_cons_succ] at hout
          injection hout with hout'; subst hout'
          have hsum : (es'.map (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io).sum ≤ 3 * 2201 := by
            have hle : ∀ xs : List (BitVec 32 × BitVec 256),
                (xs.map (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io).sum ≤ 3 * xs.length := by
              intro xs
              induction xs with
              | nil => simp
              | cons x tl ih =>
                  rcases x with ⟨i0, k0⟩
                  simp only [List.map_cons, List.sum_cons, List.length_cons]
                  change (Ty.prod U32 BV256).io (i0, k0) + _ ≤ _
                  rw [ty_io_prod, ty_io_u32, ty_io_bv256]
                  omega
            exact (hle es').trans (Nat.mul_le_mul_left 3 hes'Len)
          change (Ty.prod U32 (.prod (B 32) (.prod (.list spqrPrevEntryT) (B 35)))).io
            (ctr0, (nxt0, (es', []))) ≤ 50000
          rw [ty_io_prod, ty_io_u32, ty_io_prod, ty_io_bytes, ty_io_prod, ty_io_list, ty_io_bytes]
          simp only [List.length_nil]
          omega)
        (fun ρ2 _ _ => by
          have hp35 : ((35 : ℕ+) : ℕ) = 35 := rfl
          have hlit35 := (sessPureScalar_ok hw64 hw192 qc (.bytesLit 35 []) .unit ρ2 (Ba := 0)
            ⟨trivial, le_rfl⟩ (valFitsW_bytes_of_le hw64 35 [] (Nat.zero_le _))
            (by scalar_io)
            (by simp only [atomicPureOps, AtomicPureOp.cost, hp35]; norm_num)).2
          exact (Nat.add_le_add (Nat.add_le_add (Nat.zero_le 0) (Nat.add_le_add (Nat.zero_le 0)
                (Nat.add_le_add (Nat.zero_le 0) hlit35)))
            (Nat.zero_le 0)).trans (by norm_num)))
      (by omega)
  · -- False branch: 3 scalar guards then spqrDirKeyFwdComp
    refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 250000) (Bt := 25001 * w + 2 ^ 36 + 2 ^ 29) rfl
      (fun ρ1 _ _ => by
        have hc := sessPureScalar_ok hw64 hw192 qc .u32Eq
          (liftExpr (.pair (.fst (.snd .v0)) (.fst (.fst .v0)) :
            Expr _ (argsT :: Γ) (.prod EU32 EU32))) ρ1 (Ba := 0)
          ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
        exact ⟨hc.1, hc.2⟩)
      ret_none_sessOK
      ?_
      (by omega)
    refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 500000) (Bt := 25001 * w + 2 ^ 36 + 2 ^ 28) rfl
      (fun ρ1 _ _ => by
        have hsub := sessPureScalar_ok hw64 hw192 qc .u32Sub
          (liftExpr (.pair (.fst (.snd .v0)) (.fst (.fst .v0)) :
            Expr _ (argsT :: Γ) (.prod EU32 EU32))) ρ1 (Ba := 0)
          ⟨⟨trivial, trivial⟩, le_rfl⟩ (valFitsW_bv32 hw64 _)
        have hc := sessPureScalar_ok hw64 hw192 qc .u32Lt
          (.pair (liftExpr (.fst (.snd (.snd .v0)) : Expr _ (argsT :: Γ) EU32))
            (sessPureOp .u32Sub (liftExpr (.pair (.fst (.snd .v0)) (.fst (.fst .v0)) :
              Expr _ (argsT :: Γ) (.prod EU32 EU32))))) ρ1 (Ba := 250000)
          ⟨⟨trivial, hsub.1⟩, by change 0 + exprWork _ _ ρ1 ≤ 250000; have := hsub.2; omega⟩
          trivial
        exact ⟨hc.1, hc.2⟩)
      ret_none_sessOK
      ?_
      (by omega)
    refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 750000) (Bt := 25001 * w + 2 ^ 36 + 500000) rfl
      (fun ρ1 _ _ => by
        have hlMax := sessPureScalar_ok hw64 hw192 qc (.u32Lit 0xffffffff#32) .unit ρ1 (Ba := 0)
          ⟨trivial, le_rfl⟩ (valFitsW_bv32 hw64 _)
        have hsub := sessPureScalar_ok hw64 hw192 qc .u32Sub
          (.pair (sessPureOp (.u32Lit 0xffffffff#32) .unit)
            (liftExpr (.fst (.snd (.snd (.snd .v0))) : Expr _ (argsT :: Γ) EU32))) ρ1 (Ba := 250000)
          ⟨⟨hlMax.1, trivial⟩, by change exprWork _ _ ρ1 + 0 ≤ 250000; have := hlMax.2; omega⟩
          (valFitsW_bv32 hw64 _)
        have hc := sessPureScalar_ok hw64 hw192 qc .u32Lt
          (.pair (sessPureOp .u32Sub (.pair (sessPureOp (.u32Lit 0xffffffff#32) .unit)
              (liftExpr (.fst (.snd (.snd (.snd .v0))) : Expr _ (argsT :: Γ) EU32))))
            (liftExpr (.fst (.fst .v0) : Expr _ (argsT :: Γ) EU32))) ρ1 (Ba := 500000)
          ⟨⟨hsub.1, trivial⟩, by change exprWork _ _ ρ1 + 0 ≤ 500000; have := hsub.2; omega⟩
          trivial
        exact ⟨hc.1, hc.2⟩)
      ret_none_sessOK
      ?_
      (by omega)
    exact SessOK.conseq (lift_spqrDirKeyFwdComp_sessOK hw64 hw192 hPt hℓ A qc hCrypto
        (Γ := argsT :: Γ) (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))
        (.ite (e2ePureOp .u32Lt (.pair (e2ePureOp .u32Add
            (.pair (.fst (.fst .v0)) (.fst (.snd (.snd (.snd .v0)))))) (.fst (.snd .v0))))
          .nil (.fst (.snd (.snd (.fst .v0)))))
        (.fst (.snd .v0)) (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd .v0))))
        (Bctr := 0) (Bnxt := 0) (Bent := 500000) (Bat := 0) (Booo := 0) (Btr := 0)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with (_ | ⟨_, _⟩)
          simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero]
          exact ⟨trivial, hp1.1.1.1.1.2.1, le_rfl⟩)
        (fun ρ1 _ _ => by
          have hadd := sessPureScalar_ok hw64 hw192 qc .u32Add
            (liftExpr (.pair (.fst (.fst .v0)) (.fst (.snd (.snd (.snd .v0)))) :
              Expr _ (argsT :: Γ) (.prod EU32 EU32))) ρ1 (Ba := 0)
            ⟨⟨trivial, trivial⟩, le_rfl⟩ (valFitsW_bv32 hw64 _)
          have hlt := sessPureScalar_ok hw64 hw192 qc .u32Lt
            (.pair (sessPureOp .u32Add (liftExpr (.pair (.fst (.fst .v0)) (.fst (.snd (.snd (.snd .v0)))) :
                  Expr _ (argsT :: Γ) (.prod EU32 EU32))))
              (liftExpr (.fst (.snd .v0) : Expr _ (argsT :: Γ) EU32))) ρ1 (Ba := 250000)
            ⟨⟨hadd.1, trivial⟩, by change exprWork _ _ ρ1 + 0 ≤ 250000; have := hadd.2; omega⟩
            trivial
          exact ⟨exprFitsW_ite hlt.1 (fun _ => trivial) (fun _ => trivial),
            (exprWork_ite_le hlt.2 (Nat.zero_le 0) (Nat.zero_le 0)).trans (by omega)⟩)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        rfl rfl rfl rfl rfl rfl)
      (fun _ hp => hp) (fun _ _ _ h => h) (by omega)

omit [SampleableType Pt] in
private theorem lift_spqrChainRecvKeyTail_some_post
 {Γ : List (Ty (e2eSig ℓ))}
 {P5 : Env (liftCtx (Pt := Pt)
 (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrParamsT ::
 EDirT :: ELinkT :: .nat :: .prod EChainT (.prod EU64 EU32) :: Γ)) → Prop}
 (hP5 : ∀ par dv lk eidx (args : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × BitVec 64 × BitVec 32) ρ0,
 P5 (.cons par (.cons dv (.cons lk (.cons eidx (.cons args ρ0))))) →
 PreChainWF ℓ w Pt args.1 ∧ lk ∈ args.1.2.2.1 ∧
 (sEnc (.bytes 32) dv.2.1).length ≤ 2 ^ 23 ∧ dv.2.2.2.length ≤ 1000000)
 (setE : Expr ((csE2eOps)) (.prod EDirT EBV256 :: .opt (.prod EDirT EBV256) :: .prod EU32 (.prod EU32 .nat) ::
 Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrParamsT ::
 EDirT :: ELinkT :: .nat :: .prod EChainT (.prod EU64 EU32) :: Γ)
 (.list ELinkT))
 (ρ8 : Env (liftCtx (Pt := Pt) (.prod EDirT EBV256 :: .opt (.prod EDirT EBV256) :: .prod EU32 (.prod EU32 .nat) ::
 Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrParamsT ::
 EDirT :: ELinkT :: .nat :: .prod EChainT (.prod EU64 EU32) :: Γ)))
 (hp5 : P5 (envTl (envTl (envTl ρ8))))
 (hd'Io0 : (spqrDirT (ℓ := ℓ) (Pt := Pt)).io (envHd ρ8).1 ≤ 50000)
 (hlks'Fit : ValFitsW w (sEnc) (.list spqrEpochLinkT)
 ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
 (encT := encT) (decT := decT) (lam := lam) setE).eval ρ8))
 (hlks'Io : (((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
 (encT := encT) (decT := decT) (lam := lam) setE).eval ρ8).map
 (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum ≤
 ((((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
 (encT := encT) (decT := decT) (lam := lam)
 (.fst (.snd (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))).eval
 ρ8).take 4).map (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io).sum +
 (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io
 ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
 (encT := encT) (decT := decT) (lam := lam) (.pair (.fst .v5) (.some (.fst .v0)))).eval ρ8))
 (out : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256))
 (hout : (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
 (encT := encT) (decT := decT) (lam := lam)
 (.some (.pair (.pair (.fst (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
 (.pair (.fst (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (.pair setE
 (.snd (.snd (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
 (.some (.snd .v0))))).eval ρ8 = some out) :
    PostChainWF ℓ w Pt out.1 := by
  let EParamsT : Ty (e2eSig ℓ) :=
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrParamsT
  let Γ8 : List (Ty (e2eSig ℓ)) :=
    .prod EDirT EBV256 :: .opt (.prod EDirT EBV256) :: .prod EU32 (.prod EU32 .nat) ::
      EParamsT :: EDirT :: ELinkT :: .nat :: .prod EChainT (.prod EU64 EU32) :: Γ
  rw [lift_some_chain4_eval_eq] at hout
  rcases ρ8 with (_ | ⟨⟨d', mk'⟩, _ | ⟨rOpt, _ | ⟨cfg, _ | ⟨par, _ | ⟨dv,
    _ | ⟨⟨s?, r?⟩, _ | ⟨eidx, _ | ⟨⟨⟨dir0, curEp0, lks0, nr0, se0, par0?⟩, epv, idxv⟩, ρ0⟩⟩⟩⟩⟩⟩⟩⟩)
  let ρ8' : Env (liftCtx (Pt := Pt) Γ8) :=
    .cons (d', mk') (.cons rOpt (.cons cfg (.cons par (.cons dv
      (.cons (s?, r?) (.cons eidx (.cons ((dir0, curEp0, lks0, nr0, se0, par0?), (epv, idxv)) ρ0)))))))
  have h5 := hP5 par dv (s?, r?) eidx ((dir0, curEp0, lks0, nr0, se0, par0?), (epv, idxv)) ρ0 hp5
  have hchWF : PreChainWF ℓ w Pt (dir0, curEp0, lks0, nr0, se0, par0?) := h5.1
  have hlkMem : (s?, r?) ∈ lks0 := h5.2.1
  have hd'Io : (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d' ≤ 50000 := hd'Io0
  have hlks0Ev : (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (.fst (.snd (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) :
        Expr _ Γ8 (.list ELinkT))).eval ρ8' = lks0 := rfl
  have hvalEv : (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (.pair (.fst .v5) (.some (.fst .v0)) : Expr _ Γ8 ELinkT)).eval ρ8' =
      (s?, some d') := rfl
  have he1 : (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (.fst (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) :
        Expr _ Γ8 EU32)).eval ρ8' = dir0 := rfl
  have he2 : (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (.fst (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) :
        Expr _ Γ8 EU64)).eval ρ8' = curEp0 := rfl
  have he4 : (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (.snd (.snd (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) :
        Expr _ Γ8 (.prod (EB 32) (.prod EU64 (.opt EParamsT))))).eval ρ8' =
      (nr0, (se0, par0?)) := rfl
  have heb : (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (.some (.snd .v0) : Expr _ Γ8 (.opt EBV256))).eval ρ8' = some mk' := rfl
  rw [hlks0Ev, hvalEv] at hlks'Io
  rw [he1, he2, he4, heb] at hout
  have hout1 : out.1 = (dir0, (curEp0, ((liftExpr setE).eval ρ8', (nr0, (se0, par0?))))) :=
    (congrArg Prod.fst (Option.some.inj hout)).symm
  rw [hout1]
  have htkSum := list_sum_take_le (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io 4 lks0
  have hlkSum := list_mem_sum_le (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io lks0 hlkMem
  have hnewLkIo : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (s?, some d') ≤
      (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).io (s?, r?) + 50005 := by
    change (Ty.prod (.opt spqrDirT) (.opt spqrDirT)).io (s?, some d') ≤
      (Ty.prod (.opt spqrDirT) (.opt spqrDirT)).io (s?, r?) + 50005
    rw [ty_io_prod, ty_io_prod, ty_io_opt_some]
    omega
  have hchFit0 := hchWF.1
  have hchIo0 := hchWF.2.2
  change (Ty.prod U32 (.prod U64 (.prod (.list spqrEpochLinkT) (.prod (B 32) (.prod U64 (.opt spqrParamsT)))))).io
      (dir0, curEp0, lks0, nr0, se0, par0?) ≤ 34000000 at hchIo0
  rw [ty_io_prod, ty_io_prod, ty_io_prod, ty_io_list] at hchIo0
  refine ⟨⟨hchFit0.1, hchFit0.2.1, hlks'Fit, hchFit0.2.2.2⟩, ?_⟩
  change (Ty.prod U32 (.prod U64 (.prod (.list spqrEpochLinkT) (.prod (B 32) (.prod U64 (.opt spqrParamsT)))))).io
      (dir0, (curEp0, ((liftExpr setE).eval ρ8', (nr0, (se0, par0?))))) ≤ 70000000
  rw [ty_io_prod, ty_io_prod, ty_io_prod, ty_io_list]
  dsimp only [ρ8'] at hlks'Io ⊢
  omega

private theorem lift_spqrChainRecvKeyTail_fin_sessOK
 (hw64 : 64 ≤ w)
 (A : AnsPred (reSampI (sBaseIM) (sReFnM (by omega)))) (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (e2eSig ℓ))}
 {P5 : Env (liftCtx (Pt := Pt)
 (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrParamsT ::
 EDirT :: ELinkT :: .nat :: .prod EChainT (.prod EU64 EU32) :: Γ)) → Prop}
 (hP5 : ∀ par dv lk eidx (args : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × BitVec 64 × BitVec 32) ρ0,
 P5 (.cons par (.cons dv (.cons lk (.cons eidx (.cons args ρ0))))) →
 PreChainWF ℓ w Pt args.1 ∧ lk ∈ args.1.2.2.1 ∧
 (sEnc (.bytes 32) dv.2.1).length ≤ 2 ^ 23 ∧ dv.2.2.2.length ≤ 1000000) :
    let EParamsT : Ty (e2eSig ℓ) :=
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrParamsT
    let argsT : Ty (e2eSig ℓ) := .prod EChainT (.prod EU64 EU32)
    let Γ6 : List (Ty (e2eSig ℓ)) :=
      .prod EU32 (.prod EU32 .nat) :: EParamsT :: EDirT :: ELinkT :: .nat :: argsT :: Γ
    let Γ7 : List (Ty (e2eSig ℓ)) := .opt (.prod EDirT EBV256) :: Γ6
    SOKw A ((WD16 (by omega) qc))
      (fun ρ7 : Env (liftCtx (Pt := Pt) Γ7) =>
        (P5 (envTl (envTl ρ7)) ∧ True) ∧
          ∀ out, envHd ρ7 = some out → (spqrDirT (ℓ := ℓ) (Pt := Pt)).io out.1 ≤ 50000)
      ((lReCM (by omega)) (.caseOpt (liftExpr (.v0 : Expr ((csE2eOps)) Γ7 _))
          (.ret (liftExpr (.none : Expr ((csE2eOps)) Γ7 _)))
          (.ret (liftExpr (.some (.pair
            (.pair (.fst (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
              (.pair (.fst (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
                (.pair (listSetExpr 4 .v6 (.pair (.fst .v5) (.some (.fst .v0)))
                    (.fst (.snd (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
                  (.snd (.snd (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
            (.some (.snd .v0))) :
            Expr ((csE2eOps)) (.prod EDirT EBV256 :: Γ7)
              (.opt (.prod EChainT (.opt EBV256))))))))
      (fun _ y => ∀ out, y = some out → PostChainWF ℓ w Pt out.1)
      (2 ^ 20) := by
  intro EParamsT argsT Γ6 Γ7
  let WD := (WD16 (by omega) qc)
  refine liftSessReC_caseOpt_qFree_sessOK (by omega)
    (Qa := fun _ (out : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote × BitVec 256) =>
      (spqrDirT (ℓ := ℓ) (Pt := Pt)).io out.1 ≤ 50000)
    (Be := 0) (Bn := 2 ^ 20) rfl
    (fun ρ7 hp7 _ => by
      rcases ρ7 with (_ | ⟨_, _⟩)
      exact ⟨trivial, le_rfl, fun out hout => by
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hout
        exact hp7.2 out hout⟩)
    ret_none_sessOK
    (liftSessReC_ret_qFree_sessOK (by omega) A WD (by
        dsimp only [liftExpr, qFree]
        simp only [listSetExpr, liftExpr, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v5, Expr.v6, Bool.and_self])
      (fun ρ8 _ _ => by
        let Γ8 : List (Ty (e2eSig ℓ)) := .prod EDirT EBV256 :: Γ7
        have hset := lift_listSetExpr_ok hw64 qc 4 (by norm_num)
          (.v6 : Expr _ Γ8 .nat) (.pair (.fst .v5) (.some (.fst .v0)))
          (.fst (.snd (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
          ρ8 (Bi := 0) (Bv := 0) (Bl := 0)
          ⟨trivial, le_rfl⟩ ⟨⟨trivial, trivial⟩, le_rfl⟩ ⟨trivial, le_rfl⟩
        exact ⟨⟨trivial, trivial, hset.1, trivial⟩, trivial⟩)
      (fun ρ8 hp8 hρ8 out hout => by
        let Γ8 : List (Ty (e2eSig ℓ)) := .prod EDirT EBV256 :: Γ7
        have hset := lift_listSetExpr_ok hw64 qc 4 (by norm_num)
          (.v6 : Expr _ Γ8 .nat) (.pair (.fst .v5) (.some (.fst .v0)))
          (.fst (.snd (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
          ρ8 (Bi := 0) (Bv := 0) (Bl := 0)
          ⟨trivial, le_rfl⟩ ⟨⟨trivial, trivial⟩, le_rfl⟩ ⟨trivial, le_rfl⟩
        exact lift_spqrChainRecvKeyTail_some_post hP5
          (listSetExpr 4 (.v6 : Expr _ Γ8 .nat) (.pair (.fst .v5) (.some (.fst .v0)))
            (.fst (.snd (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
          ρ8 hp8.1.1.1.1 hp8.2 (exprFitsW_val w (sEnc) _ ρ8 hρ8 hset.1) hset.2.2.2.1 out hout)
      (fun ρ8 _ _ => by
        let Γ8 : List (Ty (e2eSig ℓ)) := .prod EDirT EBV256 :: Γ7
        rw [lift_some_chain4_work_eq]
        have hset := (lift_listSetExpr_ok hw64 qc 4 (by norm_num)
          (.v6 : Expr _ Γ8 .nat) (.pair (.fst .v5) (.some (.fst .v0)))
          (.fst (.snd (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
          ρ8 (Bi := 0) (Bv := 0) (Bl := 0)
          ⟨trivial, le_rfl⟩ ⟨⟨trivial, trivial⟩, le_rfl⟩ ⟨trivial, le_rfl⟩).2.2.2.2
        have hw1 : exprWork WD.f (liftExpr (.fst (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) : Expr _ Γ8 EU32)) ρ8 = 0 := rfl
        have hw2 : exprWork WD.f (liftExpr (.fst (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))) : Expr _ Γ8 EU64)) ρ8 = 0 := rfl
        have hw4 : exprWork WD.f (liftExpr (.snd (.snd (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) : Expr _ Γ8 (.prod (EB 32) (.prod EU64 (.opt EParamsT))))) ρ8 = 0 := rfl
        have hwb : exprWork WD.f (liftExpr (.snd .v0 : Expr _ Γ8 EBV256)) ρ8 = 0 := rfl
        rw [hw1, hw2, hw4, hwb]
        exact (Nat.add_le_add (Nat.add_le_add (Nat.zero_le 0) (Nat.add_le_add (Nat.zero_le 0)
              (Nat.add_le_add hset (Nat.zero_le 0))))
          (Nat.zero_le 0)).trans (by norm_num)))
    (by omega)

private theorem spqrRecvCfgBody_ok
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (e2eSig ℓ))}
 (oooV : BitVec 32)
 (ρ5 : Env (liftCtx (Pt := Pt)
 (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrParamsT ::
 EDirT :: ELinkT :: .nat :: .prod EChainT (.prod EU64 EU32) :: Γ))) :
    let EParamsT : Ty (e2eSig ℓ) :=
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrParamsT
    let Γ5 : List (Ty (e2eSig ℓ)) := EParamsT :: EDirT :: ELinkT :: .nat :: .prod EChainT (.prod EU64 EU32) :: Γ
    let bodyE : Expr ((csE2eOps)) (EU32 :: Γ5) (.prod EU32 (.prod EU32 .nat)) :=
      .pair
        (.ite (e2ePureOp .u32Lt (.pair (e2ePureOp (.u32Lit 0#32) .unit) (.fst .v1))) (.fst .v1)
          (e2ePureOp (.u32Lit 25000#32) .unit))
        (.pair .v0 (.add (.divK 10 (.mulK 11 (e2ePureOp .u32ToNat .v0))) (.nat 1)))
    let bodyA := liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) bodyE
    exprFitsW w (sEnc) bodyA (.cons oooV ρ5) ∧
      exprWork ((WD16 (by omega) qc)).f bodyA (.cons oooV ρ5) ≤ 1500000 := by
  intro EParamsT Γ5 bodyE bodyA
  have h1 : Fits w 1 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h10 : Fits w 10 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h11 : Fits w 11 := fits_of_lt_2pow64 hw64 (by norm_num)
  let ρ5a : Env (liftCtx (Pt := Pt) (EU32 :: Γ5)) := .cons oooV ρ5
  let liftE2E {Δ : List (Ty (e2eSig ℓ))} {τ : Ty (e2eSig ℓ)} (x : Expr ((csE2eOps)) Δ τ) :
      Expr ((aSessOpsM)) (liftCtx (Pt := Pt) Δ) (liftTy (Pt := Pt) τ) :=
    liftExpr x
  have hl0' := sessPureScalar_ok hw64 hw192 qc (.u32Lit 0#32) .unit ρ5a (Ba := 0)
    ⟨trivial, le_rfl⟩ (valFitsW_bv32 hw64 _)
  have hl25000 := sessPureScalar_ok hw64 hw192 qc (.u32Lit 25000#32) .unit ρ5a (Ba := 0)
    ⟨trivial, le_rfl⟩ (valFitsW_bv32 hw64 _)
  have hltMj := sessPureScalar_ok hw64 hw192 qc .u32Lt
    (.pair (sessPureOp (.u32Lit 0#32) .unit) (liftE2E (.fst .v1 : Expr _ (EU32 :: Γ5) EU32))) ρ5a (Ba := 250000)
    ⟨⟨hl0'.1, trivial⟩, (Nat.add_le_add hl0'.2 (Nat.zero_le 0)).trans (by norm_num)⟩
    trivial
  have huNat := sessPureScalar_ok hw64 hw192 qc .u32ToNat (liftE2E (.v0 : Expr _ (EU32 :: Γ5) EU32)) ρ5a (Ba := 0)
    ⟨trivial, le_rfl⟩ (fits_of_lt_2pow32 hw64 (BitVec.isLt oooV))
    (by
      change Ty.io U32 oooV + (bits oooV.toNat / 256 + 1) ≤ 50
      rw [ty_io_u32]
      have := bits_le_64_of_lt (lt_trans (BitVec.isLt oooV) (by norm_num : 2 ^ 32 < 2 ^ 64))
      omega)
  have hoooLt : oooV.toNat < 2 ^ 32 := oooV.isLt
  have huNatEv : (liftE2E (e2ePureOp .u32ToNat (.v0 : Expr _ (EU32 :: Γ5) EU32))).eval ρ5a = oooV.toNat := by
    dsimp only [liftE2E, e2ePureOp, liftExpr, liftOpExpr, liftPureOpExpr, sessPureOp, ρ5a]
    simp only [eval_sessPureOp, Expr.v0, liftVar, Expr.eval, atomicSessionOps, atomicFig8Ops,
      ReductionDsl.atomicFsOps, Ops.sum, atomicPureOps, AtomicPureOp.eval, Env.get]; rfl
  have hfitMul : Fits w (11 * (liftE2E (e2ePureOp .u32ToNat (.v0 : Expr _ (EU32 :: Γ5) EU32))).eval ρ5a) := by
    rw [huNatEv]
    exact fits_of_lt_2pow64 hw64 (lt_trans (Nat.mul_lt_mul_of_pos_left hoooLt (by norm_num)) (by norm_num))
  have hfitAdd : Fits w
      (11 * (liftE2E (e2ePureOp .u32ToNat (.v0 : Expr _ (EU32 :: Γ5) EU32))).eval ρ5a / 10 + 1) := by
    rw [huNatEv]
    have hd : 11 * oooV.toNat / 10 ≤ 11 * oooV.toNat := Nat.div_le_self _ 10
    have hm : 11 * oooV.toNat < 11 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left hoooLt (by norm_num)
    exact fits_of_lt_2pow64 hw64 (lt_of_le_of_lt (Nat.add_le_add_right hd 1)
      (lt_trans (Nat.add_lt_add_right hm 1) (by norm_num)))
  have hwMjIte := exprWork_ite_le (B := 250000) (a := liftE2E (.fst .v1 : Expr _ (EU32 :: Γ5) EU32))
    hltMj.2 (Nat.zero_le 250000) (hl25000.2.trans (by norm_num))
  exact ⟨⟨exprFitsW_ite hltMj.1 (fun _ => trivial) (fun _ => hl25000.1),
      trivial, ⟨⟨h10, ⟨h11, huNat.1, hfitMul⟩⟩, h1, hfitAdd⟩⟩,
    (Nat.add_le_add hwMjIte (Nat.add_le_add (Nat.zero_le 0)
        (Nat.add_le_add huNat.2 (Nat.zero_le 0)))).trans (by norm_num)⟩

private theorem lift_spqrChainRecvKeyTail_cfg_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseIM) (sReFnM (by omega)))) (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (e2eSig ℓ))}
 {P5 : Env (liftCtx (Pt := Pt)
 (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrParamsT ::
 EDirT :: ELinkT :: .nat :: .prod EChainT (.prod EU64 EU32) :: Γ)) → Prop} :
    let EParamsT : Ty (e2eSig ℓ) :=
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrParamsT
    let argsT : Ty (e2eSig ℓ) := .prod EChainT (.prod EU64 EU32)
    let Γ5 : List (Ty (e2eSig ℓ)) := EParamsT :: EDirT :: ELinkT :: .nat :: argsT :: Γ
    let cfgE : Expr ((csE2eOps)) Γ5 (.prod EU32 (.prod EU32 .nat)) :=
      .letE
        (.ite (e2ePureOp .u32Lt (.pair (e2ePureOp (.u32Lit 0#32) .unit) (.snd .v0))) (.snd .v0)
          (e2ePureOp (.u32Lit 2000#32) .unit))
        (.pair (.ite (e2ePureOp .u32Lt (.pair (e2ePureOp (.u32Lit 0#32) .unit) (.fst .v1))) (.fst .v1)
            (e2ePureOp (.u32Lit 25000#32) .unit))
          (.pair .v0 (.add (.divK 10 (.mulK 11 (e2ePureOp .u32ToNat .v0))) (.nat 1))))
    SOKw A (WD16 (by omega) qc) P5 ((lReCM (by omega)) (.ret ((csLiftE) cfgE))) (fun _ _ => True)
      3000000 := by
  intro EParamsT argsT Γ5 cfgE
  let WD := (WD16 (by omega) qc)
  let liftE2E {Δ : List (Ty (e2eSig ℓ))} {τ : Ty (e2eSig ℓ)} (x : Expr ((csE2eOps)) Δ τ) :
      Expr ((aSessOpsM)) (liftCtx (Pt := Pt) Δ) (liftTy (Pt := Pt) τ) :=
    liftExpr x
  let oooE : Expr ((csE2eOps)) Γ5 EU32 :=
    .ite (e2ePureOp .u32Lt (.pair (e2ePureOp (.u32Lit 0#32) .unit) (.snd .v0)))
      (.snd .v0) (e2ePureOp (.u32Lit 2000#32) .unit)
  have hoooOk : ∀ ρ5 : Env (liftCtx (Pt := Pt) Γ5),
      exprFitsW w (sEnc) (liftE2E oooE) ρ5 ∧
        exprWork WD.f (liftE2E oooE) ρ5 ≤ 1000000 := fun ρ5 => by
    have hl0 := sessPureScalar_ok hw64 hw192 qc (.u32Lit 0#32) .unit ρ5 (Ba := 0)
      ⟨trivial, le_rfl⟩ (valFitsW_bv32 hw64 _)
    have hl2000 := sessPureScalar_ok hw64 hw192 qc (.u32Lit 2000#32) .unit ρ5 (Ba := 0)
      ⟨trivial, le_rfl⟩ (valFitsW_bv32 hw64 _)
    have hltOoo := sessPureScalar_ok hw64 hw192 qc .u32Lt
      (.pair (sessPureOp (.u32Lit 0#32) .unit) (liftE2E (.snd .v0 : Expr _ Γ5 EU32))) ρ5 (Ba := 250000)
      ⟨⟨hl0.1, trivial⟩, (Nat.add_le_add hl0.2 (Nat.zero_le 0)).trans (by norm_num)⟩
      trivial
    exact ⟨exprFitsW_ite hltOoo.1 (fun _ => trivial) (fun _ => hl2000.1),
      (exprWork_ite_le hltOoo.2 (Nat.zero_le _) hl2000.2).trans (by norm_num)⟩
  exact liftSessReC_ret_qFree_sessOK (by omega) A WD rfl
    (fun ρ5 _ _ => ⟨(hoooOk ρ5).1, (spqrRecvCfgBody_ok hw64 hw192 qc ((liftE2E oooE).eval ρ5) ρ5).1⟩)
    (fun _ _ _ => trivial) (fun ρ5 _ _ =>
      (Nat.add_le_add (hoooOk ρ5).2
        (spqrRecvCfgBody_ok hw64 hw192 qc ((liftE2E oooE).eval ρ5) ρ5).2).trans (by norm_num))

private theorem lift_spqrChainRecvKeyTail_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseIM) (sReFnM (by omega)))) (qc : QueryCode (sBaseIM))
 (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (e2eSig ℓ))}
 {P5 : Env (liftCtx (Pt := Pt)
 (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrParamsT ::
 EDirT :: ELinkT :: .nat :: .prod EChainT (.prod EU64 EU32) :: Γ)) → Prop}
 (hP5 : ∀ par dv lk eidx (args : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × BitVec 64 × BitVec 32) ρ0,
 P5 (.cons par (.cons dv (.cons lk (.cons eidx (.cons args ρ0))))) →
 PreChainWF ℓ w Pt args.1 ∧ lk ∈ args.1.2.2.1 ∧
 (sEnc (.bytes 32) dv.2.1).length ≤ 2 ^ 23 ∧ dv.2.2.2.length ≤ 1000000) :
    let EParamsT : Ty (e2eSig ℓ) :=
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.spqrParamsT
    let argsT : Ty (e2eSig ℓ) := .prod EChainT (.prod EU64 EU32)
    let Γ5 : List (Ty (e2eSig ℓ)) := EParamsT :: EDirT :: ELinkT :: .nat :: argsT :: Γ
    let tailComp : Comp ((csE2eOps)) (emptyE2EIface (withAtomicSmp I)) Γ5 (.opt (.prod EChainT (.opt EBV256))) :=
      .bind (.ret (.letE (.ite (e2ePureOp .u32Lt (.pair (e2ePureOp (.u32Lit 0#32) .unit) (.snd .v0))) (.snd .v0)
              (e2ePureOp (.u32Lit 2000#32) .unit))
            (.pair (.ite (e2ePureOp .u32Lt (.pair (e2ePureOp (.u32Lit 0#32) .unit) (.fst .v1))) (.fst .v1)
                (e2ePureOp (.u32Lit 25000#32) .unit))
              (.pair .v0 (.add (.divK 10 (.mulK 11 (e2ePureOp .u32ToNat .v0))) (.nat 1))))))
        (.bind (spqrDirKeyComp (emptyE2EIface (withAtomicSmp I)) .v2
            (.snd (.snd .v5)) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
          (.caseOpt .v0 (.ret .none) (.ret (.some (.pair
              (.pair (.fst (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
                (.pair (.fst (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
                  (.pair (listSetExpr 4 .v6 (.pair (.fst .v5) (.some (.fst .v0)))
                      (.fst (.snd (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
                    (.snd (.snd (.snd (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
              (.some (.snd .v0)))))))
    SOKw A (WD16 (by omega) qc) P5 ((lReCM (by omega)) ((csLiftCE) tailComp))
      (fun _ y => ∀ out, y = some out → PostChainWF ℓ w Pt out.1)
      (25001 * w + 2 ^ 36 + 2 ^ 31 + 2 ^ 29) := by
  intro EParamsT argsT Γ5 tailComp
  let cfgT : Ty (e2eSig ℓ) := .prod EU32 (.prod EU32 .nat)
  let Γ6 : List (Ty (e2eSig ℓ)) := cfgT :: Γ5
  exact liftSessReC_bind_sessOK (by omega) (R := fun _ _ => True)
    (B₁ := 3000000) (B₂ := 25001 * w + 2 ^ 36 + 2 ^ 31 + 2 ^ 28)
    (lift_spqrChainRecvKeyTail_cfg_sessOK hw64 hw192 A qc) (liftSessReC_bind_sessOK (by omega)
      (R := fun _ (y : Option ((spqrDirT (ℓ := ℓ) (Pt := Pt)).denote × BitVec 256)) =>
        ∀ out, y = some out → (spqrDirT (ℓ := ℓ) (Pt := Pt)).io out.1 ≤ 50000)
      (B₁ := 25001 * w + 2 ^ 36 + 2 ^ 31) (B₂ := 2 ^ 20)
      (SessOK.conseq (lift_spqrDirKeyComp_sessOK hw64 hw192 hPt hℓ A qc hCrypto
          (Γ := Γ6) .v2 (.snd (.snd .v5)) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
          (Bdir := 0) (Bat := 0) (Bmj := 0) (Booo := 0) (Btr := 0)
          (fun ρ6 hp6 _ => by
            rcases ρ6 with (_ | ⟨_, _ | ⟨par, _ | ⟨dv, _ | ⟨lk, _ | ⟨eidx, _ | ⟨args, ρ0⟩⟩⟩⟩⟩⟩)
            have h5 := hP5 par dv lk eidx args ρ0 hp6.1
            simp only [liftExpr, Expr.v2, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
            exact ⟨trivial, h5.2.2.1, h5.2.2.2, le_rfl⟩)
          (fun _ _ _ => ⟨trivial, le_rfl⟩)
          (fun _ _ _ => ⟨trivial, le_rfl⟩)
          (fun _ _ _ => ⟨trivial, le_rfl⟩)
          (fun _ _ _ => ⟨trivial, le_rfl⟩)
          rfl rfl rfl rfl rfl)
        (fun _ hp => hp) (fun _ _ _ h => h)
        (by
          have h36 : (2 ^ 36 : ℕ) = 68719476736 := by norm_num
          have h31 : (2 ^ 31 : ℕ) = 2147483648 := by norm_num
          rw [h36, h31]; linarith))
      (lift_spqrChainRecvKeyTail_fin_sessOK hw64 A qc hP5)
      (by
        have h36 : (2 ^ 36 : ℕ) = 68719476736 := by norm_num
        have h31 : (2 ^ 31 : ℕ) = 2147483648 := by norm_num
        have h28 : (2 ^ 28 : ℕ) = 268435456 := by norm_num
        have h20 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
        rw [h36, h31, h28, h20]; linarith))
    (by
      have h36 : (2 ^ 36 : ℕ) = 68719476736 := by norm_num
      have h31 : (2 ^ 31 : ℕ) = 2147483648 := by norm_num
      have h29 : (2 ^ 29 : ℕ) = 536870912 := by norm_num
      have h28 : (2 ^ 28 : ℕ) = 268435456 := by norm_num
      rw [h36, h31, h29, h28]; linarith)

/-- Polymorphic `SessOK` for `liftCompEmpty (spqrChainRecvKeyComp … ch epoch index)`: takes
`PreChainWF` and outputs `PostChainWF` on `some (ch', _)`. -/
theorem lift_spqrChainRecvKeyComp_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseIM) (sReFnM (by omega)))) (qc : QueryCode (sBaseIM))
 (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
 (ch : Expr ((csE2eOps)) Γ EChainT)
 (epoch : Expr ((csE2eOps)) Γ EU64)
 (index : Expr ((csE2eOps)) Γ EU32)
 {Bch Bep Bidx : ℕ}
 (hch : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) ch
 exprFitsW w (sEnc) e ρ ∧ PreChainWF ℓ w Pt (e.eval ρ) ∧
 exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bch)
 (hep : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) epoch
 exprFitsW w (sEnc) e ρ ∧ exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bep)
 (hidx : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
 let e := (csLiftE) index
 exprFitsW w (sEnc) e ρ ∧ exprWork ((WD16 (by omega) qc)).f e ρ ≤ Bidx)
 (hqch : qFree (sTblLM) ((csLiftE) ch) = true)
 (hqep : qFree (sTblLM) ((csLiftE) epoch) = true)
 (hqidx : qFree (sTblLM) ((csLiftE) index) = true) :
    SOKw A (WD16 (by omega) qc) P
      ((lReCM (by omega)) ((csLiftCE) (spqrChainRecvKeyComp (emptyE2EIface (withAtomicSmp I)) ch epoch index)))
      (fun _ y => ∀ out, y = some out → PostChainWF ℓ w Pt out.1)
      (Bch + Bep + Bidx + 25001 * w + 2 ^ 36 + 2 ^ 32) := by
  let WD := (WD16 (by omega) qc)
  have h1 : Fits w 1 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h10 : Fits w 10 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h11 : Fits w 11 := fits_of_lt_2pow64 hw64 (by norm_num)
  let argsT : Ty (e2eSig ℓ) := .prod EChainT (.prod EU64 EU32)
  unfold spqrChainRecvKeyComp
  rw [hlcBind, hlcRet, hlcIte, hlcRet, hlcOpt, hlcRet, hlcOpt, hlcRet, hlcOpt, hlcRet, hlcOpt, hlcRet]
  have hqargs : qFree (sTblLM) ((csLiftE) (.pair ch (.pair epoch index))) = true := by
    simp only [liftExpr, qFree, hqch, hqep, hqidx, Bool.and_self]
  -- 1. bind args
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (p : (liftTy (Pt := Pt) argsT).denote) => PreChainWF ℓ w Pt p.1)
    (B₁ := Bch + Bep + Bidx) (B₂ := 25001 * w + 2 ^ 36 + 2 ^ 32)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD hqargs
      (fun ρ hp hρ => ⟨(hch ρ hp hρ).1, ⟨(hep ρ hp hρ).1, (hidx ρ hp hρ).1⟩⟩)
      (fun ρ hp hρ => (hch ρ hp hρ).2.1)
      (fun ρ hp hρ =>
        (Nat.add_le_add (hch ρ hp hρ).2.2 (Nat.add_le_add (hep ρ hp hρ).2 (hidx ρ hp hρ).2)).trans (by omega)))
    ?_
    (by omega)
  -- 2. ite (epoch == 0 && index == 0)
  refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 1000000) (Bt := 25001 * w + 2 ^ 36 + 2 ^ 31 + 2 ^ 30) rfl
    (fun ρ1 _ _ => by
      have hl64 := sessPureScalar_ok hw64 hw192 qc (.u64Lit 0#64) .unit ρ1 (Ba := 0)
        ⟨trivial, le_rfl⟩ (valFitsW_bv64 hw64 _)
      have he64 := sessPureScalar_ok hw64 hw192 qc .u64Eq
        (.pair (liftExpr (.fst (.snd .v0) : Expr _ (argsT :: Γ) EU64))
          (sessPureOp (.u64Lit 0#64) .unit)) ρ1 (Ba := 250000)
        ⟨⟨trivial, hl64.1⟩, by change 0 + exprWork _ _ ρ1 ≤ 250000; have := hl64.2; omega⟩
        trivial
      have hl32 := sessPureScalar_ok hw64 hw192 qc (.u32Lit 0#32) .unit ρ1 (Ba := 0)
        ⟨trivial, le_rfl⟩ (valFitsW_bv32 hw64 _)
      have he32 := sessPureScalar_ok hw64 hw192 qc .u32Eq
        (.pair (liftExpr (.snd (.snd .v0) : Expr _ (argsT :: Γ) EU32))
          (sessPureOp (.u32Lit 0#32) .unit)) ρ1 (Ba := 250000)
        ⟨⟨trivial, hl32.1⟩, by change 0 + exprWork _ _ ρ1 ≤ 250000; have := hl32.2; omega⟩
        trivial
      exact ⟨⟨he64.1, he32.1⟩, (Nat.add_le_add he64.2 he32.2).trans (by norm_num)⟩)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 _ out hout => by
        rcases ρ1 with (_ | ⟨⟨chv, _⟩, _⟩)
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hout
        injection hout with hout'; subst hout'
        exact ⟨hp1.1.2.1, hp1.1.2.2.2.trans (by norm_num)⟩)
      (fun _ _ _ => Nat.zero_le _))
    ?_
    (by omega)
  -- 3. caseOpt spqrEpochIdxExpr
  refine liftSessReC_caseOpt_qFree_sessOK (by omega) (Qa := fun _ _ => True)
    (Be := 2 ^ 20) (Bn := 25001 * w + 2 ^ 36 + 2 ^ 31 + 2 ^ 29) rfl
    (fun ρ1 _ _ => by
      rcases ρ1 with (_ | ⟨⟨chv, epv, idxv⟩, ρ0⟩)
      have heidx := lift_spqrEpochIdxExpr_ok hw64 hw192 qc (Γ := argsT :: Γ)
        (.fst (.snd (.fst .v0))) (.len (.fst (.snd (.snd (.fst .v0))))) (.fst (.snd .v0))
        (.cons (chv, (epv, idxv)) ρ0) (Bc := 0) (Bl := 0) (Be := 0)
        ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
      exact ⟨heidx.1, heidx.2, fun _ _ => trivial⟩)
    ret_none_sessOK
    ?_
    (by omega)
  -- 4. caseOpt (listGetExpr 4 .v0 links)
  refine liftSessReC_caseOpt_qFree_sessOK (by omega)
    (Qa := fun (ρ2 : Env (liftCtx (Pt := Pt) (.nat :: argsT :: Γ)))
        (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) =>
      lk ∈ (envHd (envTl ρ2)).1.2.2.1)
    (Be := 0) (Bn := 25001 * w + 2 ^ 36 + 2 ^ 31 + 2 ^ 29) rfl
    (fun ρ2 _ _ => by
      rcases ρ2 with (_ | ⟨eidx, _ | ⟨⟨chv, epv, idxv⟩, ρ0⟩⟩)
      let ρ2' : Env (liftCtx (Pt := Pt) (.nat :: argsT :: Γ)) := .cons eidx (.cons (chv, (epv, idxv)) ρ0)
      have hget := lift_listGetExpr_ok hw64 qc 4 (by norm_num)
        (.v0 : Expr _ (.nat :: argsT :: Γ) .nat) (.fst (.snd (.snd (.fst .v1)))) ρ2'
        (Bi := 0) (Bl := 0) ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
      exact ⟨hget.1, hget.2.2, fun lk hlk => List.mem_of_mem_take (hget.2.1 lk hlk)⟩)
    ret_none_sessOK
    ?_
    (by omega)
  -- 5. caseOpt (.snd .v0) (`recvDir?`)
  refine liftSessReC_caseOpt_qFree_sessOK (by omega)
    (Qa := fun _ (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) =>
      (sEnc (.bytes 32) d.2.1).length ≤ 2 ^ 23 ∧ d.2.2.2.length ≤ 1000000)
    (Be := 0) (Bn := 25001 * w + 2 ^ 36 + 2 ^ 31 + 2 ^ 29) rfl
    (fun ρ3 hp3 _ => by
      rcases ρ3 with (_ | ⟨lk, _ | ⟨_, _ | ⟨⟨chv, _⟩, _⟩⟩⟩)
      have hchWF : PreChainWF ℓ w Pt chv := hp3.1.1.1.1.1.2
      have hlkMem : lk ∈ chv.2.2.1 := hp3.2
      refine ⟨trivial, le_rfl, fun d hd => ?_⟩
      simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hd
      have hwf := recvLink_wf_of_preChain hchWF hlkMem hd
      exact ⟨hwf.1, hwf.2.1⟩)
    ret_none_sessOK
    ?_
    (by omega)
  -- 6. caseOpt params? -> delegate Steps 7-8 to lift_spqrChainRecvKeyTail_sessOK
  exact liftSessReC_caseOpt_qFree_sessOK (by omega) (Qa := fun _ _ => True)
    (Be := 0) (Bn := 25001 * w + 2 ^ 36 + 2 ^ 31 + 2 ^ 29) rfl
    (fun _ _ _ => ⟨trivial, le_rfl, fun _ _ => trivial⟩) ret_none_sessOK
    (lift_spqrChainRecvKeyTail_sessOK hw64 hw192 hPt hℓ A qc hCrypto (fun _ _ _ _ _ _ hp5 =>
        ⟨hp5.1.1.1.1.1.1.1.1.1.2, hp5.1.1.1.1.2, hp5.1.1.2.1, hp5.1.1.2.2⟩))
    (by omega)

end AutoVars

/-- Relaxed `StatePartsWF` after `spqrRecvPrepStateComp` (`v1.length ≤ 2 ^ 20`, covering both
`StatePartsWF`'s `64000` and `spqrNegotiateInit`'s `layEnc ≤ 8388608`). -/
@[expose] def PrepPartsWF (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (parts : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  (∀ v1, parts.1 = some v1 → v1.length ≤ 2 ^ 20) ∧
    Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnConstShp parts.2.1 ∧
    (∀ ch, parts.2.2 = some ch → PreChainWF ℓ w Pt ch)

private theorem prepPartsWF_of_statePartsWF {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {parts : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote}
    (hp : StatePartsWF ℓ w Pt parts) : PrepPartsWF ℓ w Pt parts :=
  ⟨fun v1 hv1 => (hp.1 v1 hv1).trans (by norm_num), hp.2.1, hp.2.2⟩

/-- Polymorphic `SessOK` for `liftCompEmpty (spqrRecvGreaterComp … parts msgIdx)`. -/
theorem lift_spqrRecvGreaterComp_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (parts : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ EPartsT)
    (msgIdx : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ EU32) {Bprt Bidx : ℕ}
    (hprt : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) parts
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ StatePartsWF ℓ w Pt (e.eval ρ) ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bprt)
    (hidx : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) msgIdx
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bidx)
    (hqprt : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) parts) = true)
    (hqidx : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) msgIdx) = true) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega))
        ((liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)) (spqrRecvGreaterComp (emptyE2EIface (withAtomicSmp I)) parts msgIdx)))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000)
      (Bprt + Bidx + 25002 * w + 2 ^ 38 + 2 ^ 34) := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  let argsT : Ty (e2eSig ℓ) := .prod EPartsT EU32
  unfold spqrRecvGreaterComp
  rw [hlcBind, hlcRet, hlcBind, hlcOpt, hlcRet, hlcBind, hlcOpt, hlcRet, hlcRet]
  have hqargs : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (.pair parts msgIdx)) = true :=
    Bool.and_eq_true_iff.mpr ⟨hqprt, hqidx⟩
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (p : (liftTy (Pt := Pt) argsT).denote) => StatePartsWF ℓ w Pt p.1)
    (B₁ := Bprt + Bidx) (B₂ := 25002 * w + 2 ^ 38 + 2 ^ 34)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD hqargs (fun ρ hp hρ => ⟨(hprt ρ hp hρ).1, (hidx ρ hp hρ).1⟩)
      (fun ρ hp hρ => (hprt ρ hp hρ).2.1)
      (fun ρ hp hρ => Nat.add_le_add (hprt ρ hp hρ).2.2 (hidx ρ hp hρ).2))
    ?_
    (by omega)
  refine liftSessReC_bind_sessOK (by omega) (R := fun _ y => ∀ ch, y = some ch → PreChainWF ℓ w Pt ch)
    (B₁ := w + 2 ^ 36) (B₂ := 25001 * w + 2 ^ 37 + 2 ^ 36 + 2 ^ 33)
    (SessOK.conseq (lift_spqrResolveChainComp_sessOK hw64 hPt hℓ A qc hCrypto
        (Γ := argsT :: Γ) (.fst (.snd (.fst .v0))) (.snd (.snd (.fst .v0)))
        (Bvn := 0) (Bch := 0)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with (_ | ⟨_, _⟩)
          simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero]
          exact ⟨trivial, hp1.2.2.1, le_rfl⟩)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with (_ | ⟨_, _⟩)
          simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero]
          exact ⟨trivial, hp1.2.2.2, le_rfl⟩)
        rfl rfl)
      (fun _ hp => hp) (fun _ _ _ h => h) (by omega))
    ?_
    (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK (by omega) (Qa := fun _ ch => PreChainWF ℓ w Pt ch)
    (Be := 0) (Bn := 25001 * w + 2 ^ 37 + 2 ^ 36 + 2 ^ 33) rfl
    (fun ρ2 hp2 _ => by
      rcases ρ2 with (_ | ⟨_, _⟩)
      exact ⟨trivial, le_rfl, fun ch hch => by
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hch
        exact hp2.2 ch hch⟩)
    ret_none_sessOK
    ?_
    (by omega)
  refine liftSessReC_bind_sessOK (by omega) (R := fun _ y => ∀ out, y = some out → PostChainWF ℓ w Pt out.1)
    (B₁ := 25001 * w + 2 ^ 36 + 2 ^ 32 + 250000) (B₂ := 2 ^ 37 + 2 ^ 20)
    (SessOK.conseq (lift_spqrChainRecvKeyComp_sessOK hw64 hw192 hPt hℓ A qc hCrypto
        (Γ := EChainT :: .opt EChainT :: argsT :: Γ)
        .v0 (e2ePureOp (.u64Lit 0#64) .unit) (.snd .v2)
        (Bch := 0) (Bep := 250000) (Bidx := 0)
        (fun ρ3 hp3 _ => by
          rcases ρ3 with (_ | ⟨_, _⟩)
          simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero]
          exact ⟨trivial, hp3.2, le_rfl⟩)
        (fun ρ3 _ _ => by
          have hl64 := sessPureScalar_ok hw64 hw192 qc (.u64Lit 0#64) .unit ρ3 (Ba := 0)
            ⟨trivial, le_rfl⟩ (valFitsW_bv64 hw64 _)
          exact ⟨hl64.1, hl64.2⟩)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        rfl rfl rfl)
      (fun _ hp => hp) (fun _ _ _ h => h) (by omega))
    ?_
    (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK (by omega)
    (Qa := fun _ (out : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256)) =>
      PostChainWF ℓ w Pt out.1)
    (Be := 0) (Bn := 2 ^ 37 + 2 ^ 20) rfl
    (fun ρ4 hp4 _ => by
      rcases ρ4 with (_ | ⟨_, _⟩)
      exact ⟨trivial, le_rfl, fun out hout => by
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hout
        exact hp4.2 out hout⟩)
    ret_none_sessOK
    (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl (fun ρ5 hp5 _ => by
        rcases ρ5 with (_ | ⟨⟨ch', mk?⟩, _ | ⟨r1, _ | ⟨ch0, _ | ⟨r0, _ | ⟨⟨prts, midx⟩, ρ0⟩⟩⟩⟩⟩)
        let Γ5 : List (Ty (e2eSig ℓ)) :=
          .prod EChainT (.opt EBV256) :: .opt (.prod EChainT (.opt EBV256)) ::
            EChainT :: .opt EChainT :: argsT :: Γ
        let ρ5' : Env (liftCtx (Pt := Pt) Γ5) :=
          .cons (ch', mk?) (.cons r1 (.cons ch0 (.cons r0 (.cons (prts, midx) ρ0))))
        have hprtWF : StatePartsWF ℓ w Pt prts := hp5.1.1.1.1.1.1.2
        have hch'WF : PostChainWF ℓ w Pt ch' := hp5.2
        have hj := sessPureOp_spqrStateJoin_ok hw64 hw192 qc
          (liftExpr (.pair (.fst (.fst .v4)) (.pair (.fst (.snd (.fst .v4))) (.some (.fst .v0))) :
            Expr _ Γ5 EPartsT)) ρ5' (Ba := 0)
          ⟨⟨trivial, trivial, trivial⟩, fun v1 hv1 => (hprtWF.1 v1 hv1).trans (by norm_num), hprtWF.2.1,
           fun chx hchx => by
             dsimp only [ρ5', liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hchx
             cases hchx; exact hch'WF,
           le_rfl⟩
        exact ⟨hj.1, trivial⟩)
      (fun _ _ _ out hout => by
        simp only [liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, Expr.eval,
          eval_sessPureOp, AtomicPureOp.eval] at hout
        injection hout with hout'; subst hout'
        exact List.length_take_le (32 * 11000) _)
      (fun ρ5 hp5 _ => by
        rcases ρ5 with (_ | ⟨⟨ch', mk?⟩, _ | ⟨r1, _ | ⟨ch0, _ | ⟨r0, _ | ⟨⟨prts, midx⟩, ρ0⟩⟩⟩⟩⟩)
        let Γ5 : List (Ty (e2eSig ℓ)) :=
          .prod EChainT (.opt EBV256) :: .opt (.prod EChainT (.opt EBV256)) ::
            EChainT :: .opt EChainT :: argsT :: Γ
        let ρ5' : Env (liftCtx (Pt := Pt) Γ5) :=
          .cons (ch', mk?) (.cons r1 (.cons ch0 (.cons r0 (.cons (prts, midx) ρ0))))
        have hprtWF : StatePartsWF ℓ w Pt prts := hp5.1.1.1.1.1.1.2
        have hch'WF : PostChainWF ℓ w Pt ch' := hp5.2
        have hj := (sessPureOp_spqrStateJoin_ok hw64 hw192 qc
          (liftExpr (.pair (.fst (.fst .v4)) (.pair (.fst (.snd (.fst .v4))) (.some (.fst .v0))) :
            Expr _ Γ5 EPartsT)) ρ5' (Ba := 0)
          ⟨⟨trivial, trivial, trivial⟩, fun v1 hv1 => (hprtWF.1 v1 hv1).trans (by norm_num), hprtWF.2.1,
           fun chx hchx => by
             dsimp only [ρ5', liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hchx
             cases hchx; exact hch'WF,
           le_rfl⟩).2.2
        exact (Nat.add_le_add hj (Nat.zero_le 0)).trans (by norm_num)))
    (by omega)

/-- Polymorphic `SessOK` for `liftCompEmpty (spqrRecvPrepStateComp …)`: outputs `PrepPartsWF` on
`some parts'`. -/
theorem lift_spqrRecvPrepStateComp_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (parts : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ EPartsT)
    (msgVer curVer : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ EU8)
    (stillNeg : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ .bool) {Bprt Bmv Bcv Bsn : ℕ}
    (hprt : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) parts
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ StatePartsWF ℓ w Pt (e.eval ρ) ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bprt)
    (hmv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) msgVer
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bmv)
    (hcv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) curVer
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bcv)
    (hsn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) stillNeg
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bsn)
    (hqprt : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) parts) = true)
    (hqmv : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) msgVer) = true)
    (hqcv : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) curVer) = true)
    (hqsn : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) stillNeg) = true) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega))
        ((liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)) (spqrRecvPrepStateComp (emptyE2EIface (withAtomicSmp I)) parts msgVer curVer stillNeg)))
      (fun _ y => ∀ parts', y = some parts' → PrepPartsWF ℓ w Pt parts')
      (Bprt + Bmv + Bcv + Bsn + 2 * w + 2 ^ 37) := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  let argsT : Ty (e2eSig ℓ) := .prod EPartsT (.prod EU8 (.prod EU8 .bool))
  dsimp only [spqrRecvPrepStateComp, spqrNegotiateInitC]
  rw [hlcBind, hlcRet, hlcIte, hlcRet, hlcIte, hlcRet, hlcOpt, hlcRet, hlcBind, hlcOpt,
    hlcRet, hlcBind, hlcOpt, hlcRet, hlcRet]
  have hqargs : qFree ((sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam))
      ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (.pair parts (.pair msgVer (.pair curVer stillNeg)))) = true := by
    simp only [liftExpr, qFree, hqprt, hqmv, hqcv, hqsn, Bool.and_self]
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (p : (liftTy (Pt := Pt) argsT).denote) => StatePartsWF ℓ w Pt p.1)
    (B₁ := Bprt + Bmv + Bcv + Bsn) (B₂ := 2 * w + 2 ^ 37)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD hqargs
      (fun ρ hp hρ => ⟨(hprt ρ hp hρ).1, ⟨(hmv ρ hp hρ).1, ⟨(hcv ρ hp hρ).1, (hsn ρ hp hρ).1⟩⟩⟩)
      (fun ρ hp hρ => (hprt ρ hp hρ).2.1)
      (fun ρ hp hρ =>
        (Nat.add_le_add (hprt ρ hp hρ).2.2 (Nat.add_le_add (hmv ρ hp hρ).2
            (Nat.add_le_add (hcv ρ hp hρ).2 (hsn ρ hp hρ).2))).trans (by omega)))
    ?_
    (by omega)
  refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 250000) (Bt := 2 * w + 2 ^ 36 + 2 ^ 35) rfl
    (fun ρ1 _ _ => by
      have hc := sessPureScalar_ok hw64 hw192 qc .u8Eq
        (liftExpr (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) :
          Expr _ (argsT :: Γ) (.prod EU8 EU8))) ρ1 (Ba := 0)
        ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
      exact ⟨hc.1, hc.2⟩)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl (fun _ _ _ => trivial) (fun ρ1 hp1 _ parts' hp' => by
        rcases ρ1 with (_ | ⟨⟨prts, _⟩, _⟩)
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hp'
        injection hp' with hp''; subst hp''
        exact prepPartsWF_of_statePartsWF hp1.1.2)
      (fun _ _ _ => Nat.zero_le _))
    ?_
    (by omega)
  refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 500000) (Bt := 2 * w + 2 ^ 36 + 2 ^ 34) rfl
    (fun ρ1 _ _ => by
      have hl8 := sessPureScalar_ok hw64 hw192 qc (.u8Lit 0#8) .unit ρ1 (Ba := 0)
        ⟨trivial, le_rfl⟩ (valFitsW_bv8 hw64 _)
      have hlt8 := sessPureScalar_ok hw64 hw192 qc .u8Lt
        (.pair (sessPureOp (.u8Lit 0#8) .unit)
          (liftExpr (.fst (.snd (.snd .v0)) : Expr _ (argsT :: Γ) EU8))) ρ1 (Ba := 250000)
        ⟨⟨hl8.1, trivial⟩, by change exprWork _ _ ρ1 + 0 ≤ 250000; have := hl8.2; omega⟩
        trivial
      exact ⟨⟨hlt8.1, trivial⟩, (Nat.add_le_add hlt8.2 (Nat.zero_le 0)).trans (by norm_num)⟩)
    ret_none_sessOK
    ?_
    (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK (by omega)
    (Qa := fun _ vn => Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnConstShp (some vn))
    (Be := 0) (Bn := 2 * w + 2 ^ 36 + 2 ^ 34) rfl
    (fun ρ1 hp1 _ => by
      rcases ρ1 with (_ | ⟨⟨prts, _⟩, _⟩)
      have hvnSat : Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnConstShp prts.2.1 := hp1.1.1.2.2.1
      exact ⟨trivial, le_rfl, fun vn hvn => by
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hvn
        rw [hvn] at hvnSat; exact hvnSat⟩)
    ret_none_sessOK
    ?_
    (by omega)
  -- bind spqrNegotiateInit
  let negResT : Ty (e2eSig ℓ) := .prod .bool (.opt (.opt (EB 32)))
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (res : Bool × Option (Option Bytes)) =>
      ∀ v1?, res.2 = some v1? → ∀ v1, v1? = some v1 → v1.length ≤ 2 ^ 20)
    (B₁ := w + 2 ^ 34) (B₂ := w + 2 ^ 36)
    ?_
    ?_
    (by omega)
  · have ha : SessOK w (aEnc ℓ Pt) A WD
        (fun ρ2 : Env (liftCtx (Pt := Pt) (EVnT :: argsT :: Γ)) =>
          Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnConstShp (some (envHd ρ2)))
        ((liftSessReE C K_ml Dh encPt encT decT lam I (by
            omega)) (liftExpr (.pair (.fst (.snd .v1)) (.pair (.fst (.snd .v0)) (.fst .v0)) :
            Expr _ (EVnT :: argsT :: Γ) (.prod EU8 (.prod EU32 (EB 32))))))
        (fun _ va =>
          (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (AtomicSpqrKemOp.spqrNegotiateInit.dom ℓ Pt) (noTbl_of_check _ rfl))
            va).length ≤ 1024) 0 := by
      rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) _ rfl]
      refine SessOK.ret A WD (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ2 hp2 _ => ?_) (fun _ _ _ => le_rfl)
      rcases ρ2 with (_ | ⟨⟨auth, dirI, _⟩, _ | ⟨⟨_, mv, _⟩, _⟩⟩)
      have hauth : (aEnc ℓ Pt (.bytes 32) auth).length ≤ 577 := hp2.1.2
      have hmv8 : (aEnc ℓ Pt .u8 mv).length = 8 := encode_bv_length mv
      have hdir32 : (aEnc ℓ Pt .u32 dirI).length = 32 := encode_bv_length dirI
      simp only [liftExpr, Expr.v0, Expr.v1, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
      rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
        layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
        layEnc_sLayPt_base, layEnc_sLayPt_base, layEnc_sLayPt_base,
        List.length_append, List.length_append, hmv8, hdir32]
      omega
    let K0 := sLayPtK (AtomicSpqrKemOp.spqrNegotiateInit.cod ℓ Pt)
    have hK0 : K0 ≤ 800 := by dsimp only [K0, AtomicSpqrKemOp.cod, B, sLayPtK]; norm_num
    have hcapNi : sessOpAnsCap ℓ (.spqr .spqrNegotiateInit) = 8388608 := by dsimp only [sessOpAnsCap]; norm_num
    have hbd : 0 + 97 * (24 + 1024) + (K0 + 2) * sessOpAnsCap ℓ (.spqr .spqrNegotiateInit) + K0 + w + 33000 ≤
        w + 2 ^ 34 := by
      rw [hcapNi]
      have hm : (K0 + 2) * 8388608 ≤ 802 * 8388608 := Nat.mul_le_mul_right 8388608 (by omega)
      have h34 : (2 ^ 34 : ℕ) = 17179869184 := by norm_num
      omega
    change SessOK w (aEnc ℓ Pt) A WD _
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (sessSpqrKemOp .spqrNegotiateInit
          (liftExpr (.pair (.fst (.snd .v1)) (.pair (.fst (.snd .v0)) (.fst .v0)) :
            Expr _ (EVnT :: argsT :: Γ) (.prod EU8 (.prod EU32 (EB 32)))))))
      _ (w + 2 ^ 34)
    exact SessOK.conseq (liftSessReE_spqrOp_lay_crypto_sessOK hw64 hPt hℓ A qc hCrypto .spqrNegotiateInit 1024 ha)
      (fun _ hp => hp.2)
      (fun _ res _ hres v1? hv1? v1 hv1 => by
        have hlay := hres.2.1
        rcases res with ⟨okB, out?⟩
        dsimp only at hv1?; subst hv1?; subst hv1
        have hb : (aEnc ℓ Pt (.bytes 32) v1).length = 9 * v1.length + 1 := aEnc_bytes_length ℓ Pt 32 v1
        have h20 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
        rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_bool, layEnc_sLayPt_opt_some _ (noTbl_of_check _ rfl),
          layEnc_sLayPt_opt_some _ (noTbl_of_check _ rfl),
          layEnc_sLayPt_base (b := .bytes 32), hcapNi,
          List.length_append, List.length_singleton, List.length_cons,
          List.length_cons, hb] at hlay
        omega)
      (by simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact hbd)
  · refine liftSessReC_caseOpt_qFree_sessOK (by omega)
      (Qa := fun _ (v1? : Option Bytes) => ∀ v1, v1? = some v1 → v1.length ≤ 2 ^ 20)
      (Be := 0) (Bn := w + 2 ^ 36) rfl
      (fun ρ3 hp3 _ => by
        rcases ρ3 with (_ | ⟨res, _⟩)
        exact ⟨trivial, le_rfl, fun v1? hv1? => by
          simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hv1?
          exact hp3.2 v1? hv1?⟩)
      ret_none_sessOK
      ?_
      (by omega)
    let Γ4 : List (Ty (e2eSig ℓ)) := .opt (EB 32) :: negResT :: EVnT :: argsT :: Γ
    refine liftSessReC_bind_sessOK (by omega) (R := fun _ y => ∀ ch, y = some ch → PreChainWF ℓ w Pt ch)
      (B₁ := w + 2 ^ 36) (B₂ := 0)
      (SessOK.conseq (lift_spqrResolveChainComp_sessOK hw64 hPt hℓ A qc hCrypto
          (Γ := Γ4) (.some .v2) (.snd (.snd (.fst .v3)))
          (Bvn := 0) (Bch := 0)
          (fun ρ4 hp4 _ => by
            rcases ρ4 with (_ | ⟨_, _ | ⟨_, _ | ⟨vn, _⟩⟩⟩)
            simp only [liftExpr, Expr.v2, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
            exact ⟨trivial, hp4.1.1.1.2, le_rfl⟩)
          (fun ρ4 hp4 _ => by
            rcases ρ4 with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨prts, _⟩, _⟩⟩⟩⟩)
            simp only [liftExpr, Expr.v3, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
            exact ⟨trivial, hp4.1.1.1.1.1.1.1.2.2.2, le_rfl⟩)
          rfl rfl)
        (fun _ hp => hp) (fun _ _ _ h => h) (by omega))
      (liftSessReC_caseOpt_qFree_sessOK (by omega) (Qa := fun _ ch => PreChainWF ℓ w Pt ch) (Be := 0) (Bn := 0) rfl
        (fun ρ5 hp5 _ => by
          rcases ρ5 with (_ | ⟨_, _⟩)
          exact ⟨trivial, le_rfl, fun ch hch => by
            simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hch
            exact hp5.2 ch hch⟩)
        ret_none_sessOK
        (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ6 hp6 _ parts' hp' => by
            rcases ρ6 with (_ | ⟨ch0, _ | ⟨r0, _ | ⟨v1?, _⟩⟩⟩)
            have hv1Prop : ∀ v1, v1? = some v1 → v1.length ≤ 2 ^ 20 := hp6.1.1.1.2
            have hch0WF : PreChainWF ℓ w Pt ch0 := hp6.2
            simp only [liftExpr, Expr.v0, Expr.v2, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hp'
            injection hp' with hp''; subst hp''
            exact ⟨hv1Prop, trivial, fun chx hchx => by
              dsimp only at hchx; cases hchx; exact hch0WF⟩)
          (fun _ _ _ => le_rfl))
        (by omega))
      (by omega)

/-- Polymorphic `SessOK` for `liftCompEmpty (spqrRunRecvChainComp …)`: outputs `PostChainWF` on
`some (ch', _)`. -/
theorem lift_spqrRunRecvChainComp_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (vn? : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ (.opt EVnT))
    (ch? : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ (.opt EChainT))
    (epSec? : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ (.opt (.prod EU64 EBV256)))
    (msgEpoch : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ EU64)
    (msgIdx : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ EU32) {Bvn Bch Bep Bme Bmi : ℕ}
    (hvn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) vn?
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnConstShp (e.eval ρ) ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bvn)
    (hch : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) ch?
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ (∀ ch, e.eval ρ = some ch → PreChainWF ℓ w Pt ch) ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bch)
    (hep : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) epSec?
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bep)
    (hme : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) msgEpoch
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bme)
    (hmi : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) msgIdx
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bmi)
    (hqvn : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) vn?) = true)
    (hqch : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) ch?) = true)
    (hqep : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) epSec?) = true)
    (hqme : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) msgEpoch) = true)
    (hqmi : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) msgIdx) = true) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega))
        ((liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)) (spqrRunRecvChainComp (emptyE2EIface (withAtomicSmp I))
            vn? ch? epSec? msgEpoch msgIdx)))
      (fun _ y => ∀ out, y = some out → PostChainWF ℓ w Pt out.1)
      (Bvn + Bch + Bep + Bme + Bmi + 25003 * w + 2 ^ 38 + 2 ^ 36) := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  let argsT : Ty (e2eSig ℓ) :=
    .prod (.prod (.opt EVnT) (.opt EChainT)) (.prod (.opt (.prod EU64 EBV256)) (.prod EU64 EU32))
  unfold spqrRunRecvChainComp
  rw [hlcBind, hlcRet, hlcIte, hlcRet, hlcBind, hlcOpt, hlcRet, hlcBind, hlcOpt, hlcRet]
  have hqargs : qFree ((sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam))
      ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (.pair (.pair vn? ch?) (.pair epSec? (.pair msgEpoch msgIdx)))) = true := by
    simp only [liftExpr, qFree, hqvn, hqch, hqep, hqme, hqmi, Bool.and_self]
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (p : (liftTy (Pt := Pt) argsT).denote) =>
      Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnConstShp p.1.1 ∧
        ∀ ch, p.1.2 = some ch → PreChainWF ℓ w Pt ch)
    (B₁ := Bvn + Bch + Bep + Bme + Bmi) (B₂ := 25003 * w + 2 ^ 38 + 2 ^ 36)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD hqargs (fun ρ hp hρ => ⟨⟨(hvn ρ hp hρ).1, (hch ρ hp hρ).1⟩,
        ⟨(hep ρ hp hρ).1, ⟨(hme ρ hp hρ).1, (hmi ρ hp hρ).1⟩⟩⟩)
      (fun ρ hp hρ => ⟨(hvn ρ hp hρ).2.1, (hch ρ hp hρ).2.1⟩)
      (fun ρ hp hρ =>
        (Nat.add_le_add (Nat.add_le_add (hvn ρ hp hρ).2.2 (hch ρ hp hρ).2.2) (Nat.add_le_add (hep ρ hp hρ).2
            (Nat.add_le_add (hme ρ hp hρ).2 (hmi ρ hp hρ).2))).trans (by omega)))
    ?_
    (by omega)
  refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 500000) (Bt := 25003 * w + 2 ^ 38 + 2 ^ 35) rfl
    (fun ρ1 _ _ => by
      have hl64 := sessPureScalar_ok hw64 hw192 qc (.u64Lit 0#64) .unit ρ1 (Ba := 0)
        ⟨trivial, le_rfl⟩ (valFitsW_bv64 hw64 _)
      have he64 := sessPureScalar_ok hw64 hw192 qc .u64Eq
        (.pair (liftExpr (.fst (.snd (.snd .v0)) : Expr _ (argsT :: Γ) EU64))
          (sessPureOp (.u64Lit 0#64) .unit)) ρ1 (Ba := 250000)
        ⟨⟨trivial, hl64.1⟩, by change 0 + exprWork _ _ ρ1 ≤ 250000; have := hl64.2; omega⟩
        trivial
      exact ⟨he64.1, he64.2⟩)
    ret_none_sessOK
    ?_
    (by omega)
  refine liftSessReC_bind_sessOK (by omega) (R := fun _ y => ∀ ch, y = some ch → PreChainWF ℓ w Pt ch)
    (B₁ := w + 2 ^ 36) (B₂ := 25002 * w + 2 ^ 37 + 2 ^ 36 + 2 ^ 33)
    (SessOK.conseq (lift_spqrResolveChainComp_sessOK hw64 hPt hℓ A qc hCrypto
        (Γ := argsT :: Γ) (.fst (.fst .v0)) (.snd (.fst .v0)) (Bvn := 0) (Bch := 0)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with (_ | ⟨_, _⟩)
          simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero]
          exact ⟨trivial, hp1.1.2.1, le_rfl⟩)
        (fun ρ1 hp1 _ => by
          rcases ρ1 with (_ | ⟨_, _⟩)
          simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero]
          exact ⟨trivial, hp1.1.2.2, le_rfl⟩)
        rfl rfl)
      (fun _ hp => hp) (fun _ _ _ h => h) (by omega))
    ?_
    (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK (by omega) (Qa := fun _ ch => PreChainWF ℓ w Pt ch)
    (Be := 0) (Bn := 25002 * w + 2 ^ 37 + 2 ^ 36 + 2 ^ 33) rfl
    (fun ρ2 hp2 _ => by
      rcases ρ2 with (_ | ⟨_, _⟩)
      exact ⟨trivial, le_rfl, fun ch hch => by
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hch
        exact hp2.2 ch hch⟩)
    ret_none_sessOK
    ?_
    (by omega)
  refine liftSessReC_bind_sessOK (by omega) (R := fun _ y => ∀ ch1, y = some ch1 → PreChainWF ℓ w Pt ch1)
    (B₁ := w + 2 ^ 37) (B₂ := 25001 * w + 2 ^ 36 + 2 ^ 33)
    (SessOK.conseq (lift_spqrAddEpochOptComp_sessOK hw64 hPt hℓ A qc hCrypto
        (Γ := EChainT :: .opt EChainT :: argsT :: Γ) .v0 (.fst (.snd .v2)) (Bch := 0) (Bep := 0)
        (fun ρ3 hp3 _ => by
          rcases ρ3 with (_ | ⟨_, _⟩)
          simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero]
          exact ⟨trivial, hp3.2, le_rfl⟩)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        rfl rfl)
      (fun _ hp => hp) (fun _ _ _ h => h) (by omega))
    ?_
    (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK (by omega) (Qa := fun _ ch1 => PreChainWF ℓ w Pt ch1)
    (Be := 0) (Bn := 25001 * w + 2 ^ 36 + 2 ^ 33) rfl
    (fun ρ4 hp4 _ => by
      rcases ρ4 with (_ | ⟨_, _⟩)
      exact ⟨trivial, le_rfl, fun ch1 hch1 => by
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hch1
        exact hp4.2 ch1 hch1⟩)
    ret_none_sessOK
    (SessOK.conseq (lift_spqrChainRecvKeyComp_sessOK hw64 hw192 hPt hℓ A qc hCrypto
        (Γ := EChainT :: .opt EChainT :: EChainT :: .opt EChainT :: argsT :: Γ)
        .v0 (e2ePureOp .u64Sub (.pair (.fst (.snd (.snd .v4))) (e2ePureOp (.u64Lit 1#64) .unit)))
        (.snd (.snd (.snd .v4))) (Bch := 0) (Bep := 500000) (Bidx := 0)
        (fun ρ5 hp5 _ => by
          rcases ρ5 with (_ | ⟨_, _⟩)
          simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero]
          exact ⟨trivial, hp5.2, le_rfl⟩)
        (fun ρ5 _ _ => by
          have hl64 := sessPureScalar_ok hw64 hw192 qc (.u64Lit 1#64) .unit ρ5 (Ba := 0)
            ⟨trivial, le_rfl⟩ (valFitsW_bv64 hw64 _)
          have hsub64 := sessPureScalar_ok hw64 hw192 qc .u64Sub
            (.pair (liftExpr (.fst (.snd (.snd .v4)) :
              Expr _ (EChainT :: .opt EChainT :: EChainT :: .opt EChainT :: argsT :: Γ) EU64))
              (sessPureOp (.u64Lit 1#64) .unit)) ρ5 (Ba := 250000)
            ⟨⟨trivial, hl64.1⟩, by change 0 + exprWork _ _ ρ5 ≤ 250000; have := hl64.2; omega⟩
            (valFitsW_bv64 hw64 _)
          exact ⟨hsub64.1, hsub64.2⟩)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        rfl rfl rfl)
      (fun _ hp => hp) (fun _ _ _ h => h) (by omega))
    (by omega)

/-- Polymorphic `SessOK` for `liftCompEmpty (spqrRecvV1BodyComp …)`: linear `873 * bW` slope on
`msgRem.length ≤ bW`. -/
theorem lift_spqrRecvV1BodyComp_sessOK {ℓ w bW : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (stateParts : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ EPartsT)
    (msgEp : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ EU64)
    (msgIdx : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ EU32)
    (msgRem : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ (EB 32)) {Bprt Bme Bmi Bmr : ℕ}
    (hprt : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) stateParts
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ PrepPartsWF ℓ w Pt (e.eval ρ) ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bprt)
    (hme : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) msgEp
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bme)
    (hmi : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) msgIdx
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bmi)
    (hmr : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let e := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) msgRem
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ (e.eval ρ).length ≤ bW ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bmr)
    (hqprt : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) stateParts) = true)
    (hqme : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) msgEp) = true)
    (hqmi : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) msgIdx) = true)
    (hqmr : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) msgRem) = true) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega))
        ((liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)) (spqrRecvV1BodyComp (emptyE2EIface (withAtomicSmp I))
            stateParts msgEp msgIdx msgRem)))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000)
      (Bprt + Bme + Bmi + Bmr + 873 * bW + 25004 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35) := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  let argsT : Ty (e2eSig ℓ) := .prod EPartsT (.prod EU64 (.prod EU32 (EB 32)))
  let braidOutT : Ty (e2eSig ℓ) := .prod (.opt (.prod EU64 EBV256)) (EB 32)
  let braidResT : Ty (e2eSig ℓ) := .prod .bool (.prod .bool (.opt braidOutT))
  dsimp only [spqrRecvV1BodyComp, spqrBraidRecvC]
  rw [hlcBind, hlcRet, hlcOpt, hlcRet, hlcBind, hlcOpt, hlcRet, hlcBind, hlcOpt, hlcRet, hlcRet]
  have hqargs : qFree ((sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam))
      ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) (.pair stateParts (.pair msgEp (.pair msgIdx msgRem)))) = true := by
    simp only [liftExpr, qFree, hqprt, hqme, hqmi, hqmr, Bool.and_self]
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (p : (liftTy (Pt := Pt) argsT).denote) =>
      PrepPartsWF ℓ w Pt p.1 ∧ p.2.2.2.length ≤ bW)
    (B₁ := Bprt + Bme + Bmi + Bmr)
    (B₂ := 873 * bW + 25004 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD hqargs
      (fun ρ hp hρ => ⟨(hprt ρ hp hρ).1, ⟨(hme ρ hp hρ).1, ⟨(hmi ρ hp hρ).1, (hmr ρ hp hρ).1⟩⟩⟩)
      (fun ρ hp hρ => ⟨(hprt ρ hp hρ).2.1, (hmr ρ hp hρ).2.1⟩)
      (fun ρ hp hρ =>
        (Nat.add_le_add (hprt ρ hp hρ).2.2 (Nat.add_le_add (hme ρ hp hρ).2
            (Nat.add_le_add (hmi ρ hp hρ).2 (hmr ρ hp hρ).2.2))).trans (by omega)))
    ?_
    (by omega)
  refine liftSessReC_caseOpt_qFree_sessOK (by omega) (Qa := fun _ (v1 : Bytes) => v1.length ≤ 2 ^ 20)
    (Be := 0) (Bn := 873 * bW + 25004 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35) rfl
    (fun ρ1 hp1 _ => by
      rcases ρ1 with (_ | ⟨⟨prts, _⟩, _⟩)
      exact ⟨trivial, le_rfl, fun v1 hv1 => by
        simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hv1
        exact hp1.2.1.1 v1 hv1⟩)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl (fun ρ1 _ _ => by
        have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
        have hnil := sessPureScalar_ok hw64 hw192 qc (.bytesLit 32 []) .unit ρ1 (Ba := 0)
          ⟨trivial, le_rfl⟩ (valFitsW_bytes_of_le hw64 32 [] (Nat.zero_le _))
          (by scalar_io)
          (by simp only [atomicPureOps, AtomicPureOp.cost, hp32]; norm_num)
        exact ⟨hnil.1, trivial⟩)
      (fun _ _ _ out hout => by
        simp only [liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, Expr.eval, eval_sessPureOp,
          AtomicPureOp.eval] at hout
        injection hout with hout'; subst hout'; exact Nat.zero_le _)
      (fun ρ1 _ _ => by
        have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
        have hnil := (sessPureScalar_ok hw64 hw192 qc (.bytesLit 32 []) .unit ρ1 (Ba := 0)
          ⟨trivial, le_rfl⟩ (valFitsW_bytes_of_le hw64 32 [] (Nat.zero_le _))
          (by scalar_io)
          (by simp only [atomicPureOps, AtomicPureOp.cost, hp32]; norm_num)).2
        exact (Nat.add_le_add hnil (Nat.zero_le 0)).trans (by omega)))
    ?_
    (by omega)
  -- bind spqrBraidRecv
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (res : (liftTy (Pt := Pt) braidResT).denote) =>
      ∀ bo, res.2.2 = some bo → bo.2.length ≤ 2 ^ 20)
    (B₁ := 873 * bW + w + 2 ^ 34 + 2 ^ 33)
    (B₂ := 25003 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 20)
    ?_
    ?_
    (by omega)
  · have ha : SessOK w (aEnc ℓ Pt) A WD
        (fun ρ2 : Env (liftCtx (Pt := Pt) (EB 32 :: argsT :: Γ)) =>
          (envHd (envTl ρ2)).2.2.2.length ≤ bW ∧ (envHd ρ2).length ≤ 2 ^ 20)
        ((liftSessReE C K_ml Dh encPt encT decT lam I (by
            omega)) (liftExpr (.pair .v0 (.pair (.fst (.snd .v1)) (.snd (.snd (.snd .v1)))) :
            Expr _ (EB 32 :: argsT :: Γ) (.prod (EB 32) (.prod EU64 (EB 32))))))
        (fun _ va =>
          (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (AtomicSpqrKemOp.spqrBraidRecv.dom ℓ Pt) (noTbl_of_check _ rfl))
            va).length ≤ 9500000 + 9 * bW) 0 := by
      rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) _ rfl]
      refine SessOK.ret A WD (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ2 hp2 _ => ?_) (fun _ _ _ => le_rfl)
      rcases ρ2 with (_ | ⟨v1, _ | ⟨⟨_, mep, _, mrem⟩, _⟩⟩)
      have hmrem := hp2.1
      have hv1 := hp2.2
      simp only [envHd, envTl] at hv1 hmrem
      have hb1 : (aEnc ℓ Pt (.bytes 32) v1).length = 9 * v1.length + 1 := aEnc_bytes_length ℓ Pt 32 v1
      have hb2 : (aEnc ℓ Pt (.bytes 32) mrem).length = 9 * mrem.length + 1 := aEnc_bytes_length ℓ Pt 32 mrem
      have hep64 : (aEnc ℓ Pt .u64 mep).length = 64 := encode_bv_length mep
      have h20 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
      simp only [liftExpr, Expr.v0, Expr.v1, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
      rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
        layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
        layEnc_sLayPt_base, layEnc_sLayPt_base, layEnc_sLayPt_base,
        List.length_append, List.length_append, hb1, hb2, hep64]
      omega
    let K0 := sLayPtK (AtomicSpqrKemOp.spqrBraidRecv.cod ℓ Pt)
    have hK0 : K0 ≤ 2000 := by dsimp only [K0, AtomicSpqrKemOp.cod, U64, BV256, B, sLayPtK]; norm_num
    have hcapBr : sessOpAnsCap ℓ (.spqr .spqrBraidRecv) = 8388608 := by dsimp only [sessOpAnsCap]; norm_num
    have hbd : 0 + 97 * (24 + (9500000 + 9 * bW)) +
        (K0 + 2) * sessOpAnsCap ℓ (.spqr .spqrBraidRecv) + K0 + w + 33000 ≤
        873 * bW + w + 2 ^ 34 + 2 ^ 33 := by
      rw [hcapBr]
      have hm : (K0 + 2) * 8388608 ≤ 2002 * 8388608 := Nat.mul_le_mul_right 8388608 (by omega)
      have h34 : (2 ^ 34 + 2 ^ 33 : ℕ) = 25769803776 := by norm_num
      omega
    change SessOK w (aEnc ℓ Pt) A WD _
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (sessSpqrKemOp .spqrBraidRecv
          (liftExpr (.pair .v0 (.pair (.fst (.snd .v1)) (.snd (.snd (.snd .v1)))) :
            Expr _ (EB 32 :: argsT :: Γ) (.prod (EB 32) (.prod EU64 (EB 32)))))))
      _ (873 * bW + w + 2 ^ 34 + 2 ^ 33)
    exact SessOK.conseq
      (liftSessReE_spqrOp_lay_crypto_sessOK hw64 hPt hℓ A qc hCrypto .spqrBraidRecv (9500000 + 9 * bW) ha)
      (fun _ hp => ⟨hp.1.1.2.2, hp.2⟩)
      (fun _ res _ hres bo hbo => by
        have hlay := hres.2.1
        rcases res with ⟨ok1, ok2, bo?⟩
        dsimp only at hbo; subst hbo
        rcases bo with ⟨epSec?, v1'⟩
        have hb : (aEnc ℓ Pt (.bytes 32) v1').length = 9 * v1'.length + 1 := aEnc_bytes_length ℓ Pt 32 v1'
        have h20 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
        rw [layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_bool, layEnc_sLayPt_bool,
          layEnc_sLayPt_opt_some _ (noTbl_of_check _ rfl),
          layEnc_sLayPt_prod _ (noTbl_of_check _ rfl) (noTbl_of_check _ rfl),
          layEnc_sLayPt_base (b := .bytes 32), hcapBr] at hlay
        simp only [List.length_append, List.length_singleton, List.length_cons, hb] at hlay
        dsimp only
        omega)
      (by simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact hbd)
  · refine liftSessReC_caseOpt_qFree_sessOK (by omega)
      (Qa := fun _ (bo : Option (BitVec 64 × BitVec 256) × Bytes) => bo.2.length ≤ 2 ^ 20)
      (Be := 0) (Bn := 25003 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 20) rfl
      (fun ρ3 hp3 _ => by
        rcases ρ3 with (_ | ⟨res, _⟩)
        exact ⟨trivial, le_rfl, fun bo hbo => by
          simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hbo
          exact hp3.2 bo hbo⟩)
      ret_none_sessOK
      ?_
      (by omega)
    let Γ4 : List (Ty (e2eSig ℓ)) := braidOutT :: braidResT :: EB 32 :: argsT :: Γ
    refine liftSessReC_bind_sessOK (by omega) (R := fun _ y => ∀ out, y = some out → PostChainWF ℓ w Pt out.1)
      (B₁ := 25003 * w + 2 ^ 38 + 2 ^ 36) (B₂ := 2 ^ 37 + 2 ^ 20)
      (SessOK.conseq (lift_spqrRunRecvChainComp_sessOK hw64 hw192 hPt hℓ A qc hCrypto
          (Γ := Γ4) (.fst (.snd (.fst .v3))) (.snd (.snd (.fst .v3))) (.fst .v0)
          (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))
          (Bvn := 0) (Bch := 0) (Bep := 0) (Bme := 0) (Bmi := 0)
          (fun ρ4 hp4 _ => by
            rcases ρ4 with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨prts, _⟩, _⟩⟩⟩⟩)
            simp only [liftExpr, Expr.v3, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
            exact ⟨trivial, hp4.1.1.1.1.1.2.1.2.1, le_rfl⟩)
          (fun ρ4 hp4 _ => by
            rcases ρ4 with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨prts, _⟩, _⟩⟩⟩⟩)
            simp only [liftExpr, Expr.v3, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
            exact ⟨trivial, hp4.1.1.1.1.1.2.1.2.2, le_rfl⟩)
          (fun _ _ _ => ⟨trivial, le_rfl⟩)
          (fun _ _ _ => ⟨trivial, le_rfl⟩)
          (fun _ _ _ => ⟨trivial, le_rfl⟩)
          rfl rfl rfl rfl rfl)
        (fun _ hp => hp) (fun _ _ _ h => h) (by omega))
      ?_
      (by omega)
    refine liftSessReC_caseOpt_qFree_sessOK (by omega)
      (Qa := fun _ (out : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote × Option (BitVec 256)) =>
        PostChainWF ℓ w Pt out.1)
      (Be := 0) (Bn := 2 ^ 37 + 2 ^ 20) rfl
      (fun ρ5 hp5 _ => by
        rcases ρ5 with (_ | ⟨_, _⟩)
        exact ⟨trivial, le_rfl, fun out hout => by
          simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hout
          exact hp5.2 out hout⟩)
      ret_none_sessOK
      (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl
        (fun ρ6 hp6 _ => by
          rcases ρ6 with (_ | ⟨⟨ch', mk?⟩, _ | ⟨r1, _ | ⟨⟨epSec?, v1'⟩, ρTail⟩⟩⟩)
          let Γ6 : List (Ty (e2eSig ℓ)) := .prod EChainT (.opt EBV256) :: .opt (.prod EChainT (.opt EBV256)) :: Γ4
          let ρ6' : Env (liftCtx (Pt := Pt) Γ6) := .cons (ch', mk?) (.cons r1 (.cons (epSec?, v1') ρTail))
          have hv1' : v1'.length ≤ 2 ^ 20 := hp6.1.1.1.2
          have hch'WF : PostChainWF ℓ w Pt ch' := hp6.2
          have hj := sessPureOp_spqrStateJoin_ok hw64 hw192 qc
            (liftExpr (.pair (.some (.snd .v2)) (.pair .none (.some (.fst .v0))) :
              Expr _ Γ6 EPartsT)) ρ6' (Ba := 0)
            ⟨⟨trivial, trivial, trivial⟩,
             fun vx hvx => by
               dsimp only [ρ6', liftExpr, Expr.v2, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hvx
               cases hvx; exact hv1',
             trivial,
             fun chx hchx => by
               dsimp only [ρ6', liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hchx
               cases hchx; exact hch'WF,
             le_rfl⟩
          exact ⟨hj.1, trivial⟩)
        (fun _ _ _ out hout => by
          simp only [liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, Expr.eval,
            eval_sessPureOp, AtomicPureOp.eval] at hout
          injection hout with hout'; subst hout'
          exact List.length_take_le (32 * 11000) _)
        (fun ρ6 hp6 _ => by
          rcases ρ6 with (_ | ⟨⟨ch', mk?⟩, _ | ⟨r1, _ | ⟨⟨epSec?, v1'⟩, ρTail⟩⟩⟩)
          let Γ6 : List (Ty (e2eSig ℓ)) := .prod EChainT (.opt EBV256) :: .opt (.prod EChainT (.opt EBV256)) :: Γ4
          let ρ6' : Env (liftCtx (Pt := Pt) Γ6) := .cons (ch', mk?) (.cons r1 (.cons (epSec?, v1') ρTail))
          have hv1' : v1'.length ≤ 2 ^ 20 := hp6.1.1.1.2
          have hch'WF : PostChainWF ℓ w Pt ch' := hp6.2
          have hj := (sessPureOp_spqrStateJoin_ok hw64 hw192 qc
            (liftExpr (.pair (.some (.snd .v2)) (.pair .none (.some (.fst .v0))) :
              Expr _ Γ6 EPartsT)) ρ6' (Ba := 0)
            ⟨⟨trivial, trivial, trivial⟩,
             fun vx hvx => by
               dsimp only [ρ6', liftExpr, Expr.v2, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hvx
               cases hvx; exact hv1',
             trivial,
             fun chx hchx => by
               dsimp only [ρ6', liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hchx
               cases hchx; exact hch'WF,
             le_rfl⟩).2.2
          exact (Nat.add_le_add hj (Nat.zero_le 0)).trans (by norm_num)))
      (by omega)

/-- Direct `exprFitsW ∧ rem.length ≤ bW ∧ exprWork` for `sessPureOp .spqrParsePreamble a`
(`Fits w (400 * bW + 2 ^ 31)`). -/
private theorem sessPureOp_spqrParsePreamble_ok {ℓ w bW : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hbW : Fits w (400 * bW + 2 ^ 31)) {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (B 32)) (ρ : Env Γ) {Ba : ℕ}
    (ha : exprFitsW w (aEnc ℓ Pt) a ρ ∧ (a.eval ρ).length ≤ bW ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f a ρ ≤ Ba) :
    let e := sessPureOp .spqrParsePreamble a
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ (∀ pre, e.eval ρ = some pre → pre.2.2.2.length ≤ bW) ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Ba + 100 * bW + 50000 := by
  intro e
  have haLen := ha.2.1
  have hpre : ∀ pre, AtomicPureOp.eval ℓ Pt .spqrParsePreamble (a.eval ρ) = some pre → pre.2.2.2.length ≤ bW := by
    intro pre hp
    dsimp only [AtomicPureOp.eval] at hp
    rcases hm : CryptoVerification.LibsignalSpqrV1.msgPreamble (a.eval ρ) with _ | p <;>
      rw [hm] at hp
    · cases hp
    · dsimp only [Option.map] at hp
      injection hp with hp'; subst hp'
      exact (List.length_take_le (a.eval ρ).length _).trans haLen
  have hvf : ValFitsW w (aEnc ℓ Pt) (.opt (.prod U8 (.prod U64 (.prod U32 (B 32)))))
      (AtomicPureOp.eval ℓ Pt .spqrParsePreamble (a.eval ρ)) := by
    cases hp : AtomicPureOp.eval ℓ Pt .spqrParsePreamble (a.eval ρ) with
    | none => exact trivial
    | some pre =>
        have hrem := hpre pre hp
        rcases pre with ⟨ver, ep, idx, rem⟩
        exact ⟨valFitsW_bv8 hw64 ver, valFitsW_bv64 hw64 ep, valFitsW_bv32 hw64 idx,
          valFitsW_bytes_of_fits hbW 32 rem (hrem.trans (by omega))⟩
  have hio : (atomicPureOps ℓ Pt).ioW .spqrParsePreamble (a.eval ρ) ≤ 2 * (bW / 32) + 15 := by
    have hinIo : (B (ℓ := ℓ) (Pt := Pt) 32).io (a.eval ρ) ≤ bW / 32 + 2 := by rw [ty_io_bytes]; omega
    have houtIo : (Ty.opt (.prod U8 (.prod U64 (.prod U32 (B (ℓ := ℓ) (Pt := Pt) 32))))).io
        (AtomicPureOp.eval ℓ Pt .spqrParsePreamble (a.eval ρ)) ≤ bW / 32 + 12 := by
      cases hp : AtomicPureOp.eval ℓ Pt .spqrParsePreamble (a.eval ρ) with
      | none => rw [ty_io_opt_none]; omega
      | some pre =>
          have hrem := hpre pre hp
          rcases pre with ⟨ver, ep, idx, rem⟩
          dsimp only at hrem
          rw [ty_io_opt_some, ty_io_prod, ty_io_prod, ty_io_prod, ty_io_u64, ty_io_u32, ty_io_bytes]
          have hu8 : (U8 (ℓ := ℓ) (Pt := Pt)).io ver = 1 := rfl
          rw [hu8]; omega
    exact (Nat.add_le_add hinIo houtIo).trans (by omega)
  have hd := sessPureOp_fits_ok hw64 hw192 qc .spqrParsePreamble a ρ
    (Bio := 2 * (bW / 32) + 15) (bio_fits_of_fits400 hbW (by omega)) ⟨ha.1, ha.2.2⟩ hvf hio
  have hcost : (atomicPureOps ℓ Pt).cost .spqrParsePreamble = 4 := rfl
  exact ⟨hd.1,
    fun pre hp => by
      dsimp only [e] at hp
      rw [eval_sessPureOp] at hp
      exact hpre pre hp,
    hd.2.trans (by rw [hcost]; omega)⟩

/-- Polymorphic `SessOK` for `liftCompEmpty (spqrRecvComp … e)` (`Fits w (400 * bW + 2 ^ 31)`). -/
theorem lift_spqrRecvComp_sessOK {ℓ w bW : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) (hbW : Fits w (400 * bW + 2 ^ 31))
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Γ (.prod (EB 32) (EB 32))) {Be : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      let eA := (liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) e
      exprFitsW w (aEnc ℓ Pt) eA ρ ∧ (eA.eval ρ).1.length ≤ 3600000 ∧ (eA.eval ρ).2.length ≤ bW ∧
        exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f eA ρ ≤ Be)
    (hqe : qFree (sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam) ((liftExpr (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) e) = true) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega))
        ((liftCompEmpty (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)) (spqrRecvComp (emptyE2EIface (withAtomicSmp I)) e)))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000)
      (Be + 980 * bW + 25006 * w + 2 ^ 39 + 2 ^ 38) := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  let liftE2E {Δ : List (Ty (e2eSig ℓ))} {τ : Ty (e2eSig ℓ)}
      (x : Expr ((e2eOps ℓ zeroPqxdhPrims C K_ml decT encT)) Δ τ) :
      Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) (liftCtx (Pt := Pt) Δ) (liftTy (Pt := Pt) τ) :=
    liftExpr x
  unfold spqrRecvComp
  rw [hlcBind, hlcRet, hlcOpt, hlcRet, hlcOpt, hlcRet, hlcBind, hlcRet, hlcIte, hlcRet,
    hlcIte, hlcRet, hlcIte, hlcRet, hlcIte, hlcBind, hlcOpt, hlcRet]
  -- 1. bind e
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ (p : Bytes × Bytes) => p.1.length ≤ 3600000 ∧ p.2.length ≤ bW)
    (B₁ := Be) (B₂ := 980 * bW + 25006 * w + 2 ^ 39 + 2 ^ 38)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD hqe (fun ρ hp hρ => (he ρ hp hρ).1)
      (fun ρ hp hρ => ⟨(he ρ hp hρ).2.1, (he ρ hp hρ).2.2.1⟩)
      (fun ρ hp hρ => (he ρ hp hρ).2.2.2))
    ?_
    (by omega)
  -- 2. caseOpt spqrParsePreamble
  refine liftSessReC_caseOpt_qFree_sessOK (by omega)
    (Qa := fun _ (pre : BitVec 8 × BitVec 64 × BitVec 32 × Bytes) => pre.2.2.2.length ≤ bW)
    (Be := 100 * bW + 50000) (Bn := 880 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35) rfl
    (fun ρ1 hp1 _ => by
      rcases ρ1 with (_ | ⟨⟨pq0, msg0⟩, ρ0⟩)
      have hpp := sessPureOp_spqrParsePreamble_ok hw64 hw192 hbW qc
        (liftE2E (.snd .v0 : Expr _ (.prod (EB 32) (EB 32) :: Γ) (EB 32)))
        (.cons (pq0, msg0) ρ0) (Ba := 0) ⟨trivial, hp1.2.2, le_rfl⟩
      exact ⟨hpp.1, hpp.2.2.trans (by omega), hpp.2.1⟩)
    ret_none_sessOK
    ?_
    (by omega)
  -- 3. caseOpt spqrStateSplit
  refine liftSessReC_caseOpt_qFree_sessOK (by omega) (Qa := fun _ parts => StatePartsWF ℓ w Pt parts)
    (Be := 2 ^ 36) (Bn := 880 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 35) rfl
    (fun ρ2 hp2 _ => by
      rcases ρ2 with (_ | ⟨pre0, _ | ⟨⟨pq0, msg0⟩, ρ0⟩⟩)
      have hsp := sessPureOp_spqrStateSplit_ok hw64 hw192 hℓ hPt qc
        (liftE2E (.fst .v1 : Expr _ (spqrPreambleT :: .prod (EB 32) (EB 32) :: Γ) (EB 32)))
        (.cons pre0 (.cons (pq0, msg0) ρ0)) (Ba := 0) ⟨trivial, hp2.1.1.2.1, le_rfl⟩
      exact ⟨hsp.1, hsp.2.2, hsp.2.1⟩)
    ret_none_sessOK
    ?_
    (by omega)
  -- 4. bind hdr = (curVer, (minVer, stillNeg))
  let Γ3 : List (Ty (e2eSig ℓ)) := EPartsT :: spqrPreambleT :: .prod (EB 32) (EB 32) :: Γ
  refine liftSessReC_bind_sessOK (by omega) (R := fun _ _ => True)
    (B₁ := 2000000) (B₂ := 880 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 33)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl (fun ρ3 _ _ => by
        have hl0 := sessPureScalar_ok hw64 hw192 qc (.u8Lit 0#8) .unit ρ3 (Ba := 0)
          ⟨trivial, le_rfl⟩ (valFitsW_bv8 hw64 _)
        have hcvFit : exprFitsW w (aEnc ℓ Pt) (liftE2E (.caseOpt (.fst .v0) (e2ePureOp (.u8Lit 0#8) .unit)
              (e2ePureOp (.u8Lit 1#8) .unit) : Expr _ Γ3 EU8)) ρ3 :=
          exprFitsW_caseOpt (w := w) (enc := aEnc ℓ Pt)
            (e := liftE2E (.fst .v0 : Expr _ Γ3 (.opt (EB 32)))) (ρ := ρ3) trivial
            (fun _ => hl0.1) fun v1 _ =>
              (sessPureScalar_ok hw64 hw192 qc (.u8Lit 1#8) .unit (.cons v1 ρ3) (Ba := 0)
                ⟨trivial, le_rfl⟩ (valFitsW_bv8 hw64 _)).1
        let cvVal := (liftE2E (.caseOpt (.fst .v0) (e2ePureOp (.u8Lit 0#8) .unit)
          (e2ePureOp (.u8Lit 1#8) .unit) : Expr _ Γ3 EU8)).eval ρ3
        let ρ3a : Env (liftCtx (Pt := Pt) (EU8 :: Γ3)) := .cons cvVal ρ3
        have hl0a := sessPureScalar_ok hw64 hw192 qc (.u8Lit 0#8) .unit ρ3a (Ba := 0)
          ⟨trivial, le_rfl⟩ (valFitsW_bv8 hw64 _)
        have heq0 := sessPureScalar_ok hw64 hw192 qc .u8Eq
          (.pair (liftE2E (.v0 : Expr _ (EU8 :: Γ3) EU8)) (sessPureOp (.u8Lit 0#8) .unit)) ρ3a
          (Ba := 250000)
          ⟨⟨trivial, hl0a.1⟩, by change 0 + exprWork _ _ ρ3a ≤ 250000; have := hl0a.2; omega⟩ trivial
        exact ⟨hcvFit, trivial, exprFitsW_caseOpt (w := w) (enc := aEnc ℓ Pt)
          (e := liftE2E (.fst (.snd .v1) : Expr _ (EU8 :: Γ3) (.opt EVnT))) (ρ := ρ3a) trivial
          (fun _ => ⟨trivial, heq0.1⟩)
          (fun vn _ => by
            let ρvn : Env (liftCtx (Pt := Pt) (EVnT :: EU8 :: Γ3)) := .cons vn ρ3a
            have hu32 := sessPureU32ToNat_ok hw64 hw192 qc
              (liftE2E (.fst (.snd (.snd .v0)) : Expr _ (EVnT :: EU8 :: Γ3) EU32)) ρvn (Ba := 0)
              ⟨trivial, le_rfl⟩
            have hu8 := sessPureScalar_ok hw64 hw192 qc .u8OfNat
              (sessPureOp .u32ToNat (liftE2E (.fst (.snd (.snd .v0)) : Expr _ (EVnT :: EU8 :: Γ3) EU32))) ρvn
              (Ba := 250000) ⟨hu32.1, hu32.2⟩ (valFitsW_bv8 hw64 _)
              (by
                let bv := (liftE2E (.fst (.snd (.snd .v0)) : Expr _ (EVnT :: EU8 :: Γ3) EU32)).eval ρvn
                change (bits bv.toNat / 256 + 1) + (U8 (ℓ := ℓ) (Pt := Pt)).io _ ≤ 50
                have := bits_le_64_of_lt (lt_trans (BitVec.isLt bv) (by norm_num : 2 ^ 32 < 2 ^ 64))
                have hu8io : ∀ x, (U8 (ℓ := ℓ) (Pt := Pt)).io x = 1 := fun _ => rfl
                rw [hu8io]; omega)
            exact ⟨hu8.1, trivial⟩)⟩)
      (fun _ _ _ => trivial)
      (fun ρ3 _ _ => by
        have hl0 := (sessPureScalar_ok hw64 hw192 qc (.u8Lit 0#8) .unit ρ3 (Ba := 0)
          ⟨trivial, le_rfl⟩ (valFitsW_bv8 hw64 _)).2
        have hwCv : exprWork WD.f (liftE2E (.caseOpt (.fst .v0) (e2ePureOp (.u8Lit 0#8) .unit)
              (e2ePureOp (.u8Lit 1#8) .unit) : Expr _ Γ3 EU8)) ρ3 ≤ 250000 :=
          (exprWork_caseOpt_le (wf := WD.f) (e := liftE2E (.fst .v0 : Expr _ Γ3 (.opt (EB 32)))) (ρ := ρ3)
            (Nat.zero_le 0) (fun _ => hl0) fun v1 _ =>
              (sessPureScalar_ok hw64 hw192 qc (.u8Lit 1#8) .unit (.cons v1 ρ3) (Ba := 0)
                ⟨trivial, le_rfl⟩ (valFitsW_bv8 hw64 _)).2).trans (by norm_num)
        let cvVal := (liftE2E (.caseOpt (.fst .v0) (e2ePureOp (.u8Lit 0#8) .unit)
          (e2ePureOp (.u8Lit 1#8) .unit) : Expr _ Γ3 EU8)).eval ρ3
        let ρ3a : Env (liftCtx (Pt := Pt) (EU8 :: Γ3)) := .cons cvVal ρ3
        have hl0a := sessPureScalar_ok hw64 hw192 qc (.u8Lit 0#8) .unit ρ3a (Ba := 0)
          ⟨trivial, le_rfl⟩ (valFitsW_bv8 hw64 _)
        have heq0 := (sessPureScalar_ok hw64 hw192 qc .u8Eq
          (.pair (liftE2E (.v0 : Expr _ (EU8 :: Γ3) EU8)) (sessPureOp (.u8Lit 0#8) .unit)) ρ3a
          (Ba := 250000)
          ⟨⟨trivial, hl0a.1⟩, (Nat.add_le_add (Nat.zero_le 0) hl0a.2).trans (by norm_num)⟩ trivial).2
        have hwOpt2 : exprWork WD.f (liftE2E (.caseOpt (.fst (.snd .v1))
              (.pair .v0 (e2ePureOp .u8Eq (.pair .v0 (e2ePureOp (.u8Lit 0#8) .unit))))
              (.pair (e2ePureOp .u8OfNat (e2ePureOp .u32ToNat (.fst (.snd (.snd .v0)))))
                (.bool true)) : Expr _ (EU8 :: Γ3) (.prod EU8 .bool))) ρ3a ≤ 750000 :=
          (exprWork_caseOpt_le (B := 500000) (wf := WD.f)
            (e := liftE2E (.fst (.snd .v1) : Expr _ (EU8 :: Γ3) (.opt EVnT))) (ρ := ρ3a)
            (Nat.zero_le 0)
            (fun _ => (Nat.add_le_add (Nat.zero_le 0) heq0).trans (by norm_num))
            (fun vn _ => by
              let ρvn : Env (liftCtx (Pt := Pt) (EVnT :: EU8 :: Γ3)) := .cons vn ρ3a
              have hu32 := sessPureU32ToNat_ok hw64 hw192 qc
                (liftE2E (.fst (.snd (.snd .v0)) : Expr _ (EVnT :: EU8 :: Γ3) EU32)) ρvn (Ba := 0)
                ⟨trivial, le_rfl⟩
              have hu8 := (sessPureScalar_ok hw64 hw192 qc .u8OfNat (sessPureOp .u32ToNat
                  (liftE2E (.fst (.snd (.snd .v0)) : Expr _ (EVnT :: EU8 :: Γ3) EU32))) ρvn
                (Ba := 250000) ⟨hu32.1, hu32.2⟩ (valFitsW_bv8 hw64 _)
                (by
                  let bv := (liftE2E (.fst (.snd (.snd .v0)) : Expr _ (EVnT :: EU8 :: Γ3) EU32)).eval ρvn
                  change (bits bv.toNat / 256 + 1) + (U8 (ℓ := ℓ) (Pt := Pt)).io _ ≤ 50
                  have := bits_le_64_of_lt (lt_trans (BitVec.isLt bv) (by norm_num : 2 ^ 32 < 2 ^ 64))
                  have hu8io : ∀ x, (U8 (ℓ := ℓ) (Pt := Pt)).io x = 1 := fun _ => rfl
                  rw [hu8io]; omega)).2
              exact (Nat.add_le_add hu8 (Nat.zero_le 0)).trans (by norm_num))).trans (by norm_num)
        exact (Nat.add_le_add hwCv (Nat.add_le_add (Nat.zero_le 0) hwOpt2)).trans (by norm_num)))
    ?_
    (by omega)
  -- 5. 4 `.ite`s on `hdr`
  let hdrT' : Ty (e2eSig ℓ) := .prod EU8 (.prod EU8 .bool)
  let Γ4 : List (Ty (e2eSig ℓ)) := hdrT' :: Γ3
  refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 250000)
    (Bt := 880 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 32) rfl
    (fun ρ4 _ _ => by
      have hc := sessPureScalar_ok hw64 hw192 qc .u8Lt
        (liftE2E (.pair (.fst .v2) (.fst (.snd .v0)) : Expr _ Γ4 (.prod EU8 EU8))) ρ4 (Ba := 0)
        ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
      exact ⟨hc.1, hc.2⟩)
    ret_none_sessOK
    ?_
    (by omega)
  refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 250000)
    (Bt := 880 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 31) rfl
    (fun ρ4 _ _ => by
      have hc := sessPureScalar_ok hw64 hw192 qc .u8Eq
        (liftE2E (.pair (.fst .v2) (.fst .v0) : Expr _ Γ4 (.prod EU8 EU8))) ρ4 (Ba := 0)
        ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
      exact ⟨⟨hc.1, trivial⟩, (Nat.add_le_add hc.2 (Nat.zero_le 0)).trans (by norm_num)⟩)
    ret_none_sessOK
    ?_
    (by omega)
  refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 500000)
    (Bt := 880 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 30) rfl
    (fun ρ4 _ _ => by
      have hl0 := sessPureScalar_ok hw64 hw192 qc (.u8Lit 0#8) .unit ρ4 (Ba := 0)
        ⟨trivial, le_rfl⟩ (valFitsW_bv8 hw64 _)
      have hc := sessPureScalar_ok hw64 hw192 qc .u8Eq
        (.pair (liftE2E (.fst .v0 : Expr _ Γ4 EU8)) (sessPureOp (.u8Lit 0#8) .unit)) ρ4
        (Ba := 250000)
        ⟨⟨trivial, hl0.1⟩, by change 0 + exprWork _ _ ρ4 ≤ 250000; have := hl0.2; omega⟩
        trivial
      exact ⟨hc.1, hc.2⟩)
    (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl (fun ρ4 _ _ => by
        have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
        have hnil := sessPureScalar_ok hw64 hw192 qc (.bytesLit 32 []) .unit ρ4 (Ba := 0)
          ⟨trivial, le_rfl⟩ (valFitsW_bytes_of_le hw64 32 [] (Nat.zero_le _))
          (by scalar_io)
          (by simp only [atomicPureOps, AtomicPureOp.cost, hp32]; norm_num)
        exact ⟨hnil.1, trivial⟩)
      (fun _ _ _ out hout => by
        simp only [liftExpr, e2ePureOp, liftOpExpr, liftPureOpExpr, Expr.eval, eval_sessPureOp,
          AtomicPureOp.eval] at hout
        injection hout with hout'; subst hout'; exact Nat.zero_le _)
      (fun ρ4 _ _ => by
        have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
        have hnil := (sessPureScalar_ok hw64 hw192 qc (.bytesLit 32 []) .unit ρ4 (Ba := 0)
          ⟨trivial, le_rfl⟩ (valFitsW_bytes_of_le hw64 32 [] (Nat.zero_le _))
          (by scalar_io)
          (by simp only [atomicPureOps, AtomicPureOp.cost, hp32]; norm_num)).2
        exact (Nat.add_le_add hnil (Nat.zero_le 0)).trans (by omega)))
    ?_
    (by omega)
  refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 250000)
    (Bt := 880 * bW + 25006 * w + 2 ^ 39 + 2 ^ 37 + 2 ^ 34 + 2 ^ 29) rfl
    (fun ρ4 _ _ => by
      have hc := sessPureScalar_ok hw64 hw192 qc .u8Lt
        (liftE2E (.pair (.fst .v0) (.fst .v2) : Expr _ Γ4 (.prod EU8 EU8))) ρ4 (Ba := 0)
        ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
      exact ⟨hc.1, hc.2⟩)
    (SessOK.conseq (lift_spqrRecvGreaterComp_sessOK hw64 hw192 hPt hℓ A qc hCrypto
        (Γ := Γ4) .v1 (.fst (.snd (.snd .v2))) (Bprt := 0) (Bidx := 0)
        (fun ρ4 hp4 _ => by
          rcases ρ4 with (_ | ⟨_, _ | ⟨prts, _⟩⟩)
          simp only [liftExpr, Expr.v1, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
          exact ⟨trivial, hp4.1.1.1.1.1.2, le_rfl⟩)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        rfl rfl)
      (fun _ hp => hp) (fun _ _ _ h => h) (by omega))
    ?_
    (by omega)
  -- Else branch: spqrRecvPrepStateComp -> spqrRecvV1BodyComp
  refine liftSessReC_bind_sessOK (by omega) (R := fun _ y => ∀ parts', y = some parts' → PrepPartsWF ℓ w Pt parts')
    (B₁ := 2 * w + 2 ^ 37) (B₂ := 873 * bW + 25004 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35)
    (SessOK.conseq (lift_spqrRecvPrepStateComp_sessOK hw64 hw192 hPt hℓ A qc hCrypto
        (Γ := Γ4) .v1 (.fst .v2) (.fst .v0) (.snd (.snd .v0))
        (Bprt := 0) (Bmv := 0) (Bcv := 0) (Bsn := 0)
        (fun ρ4 hp4 _ => by
          rcases ρ4 with (_ | ⟨_, _ | ⟨prts, _⟩⟩)
          simp only [liftExpr, Expr.v1, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
          exact ⟨trivial, hp4.1.1.1.1.1.2, le_rfl⟩)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        (fun _ _ _ => ⟨trivial, le_rfl⟩)
        rfl rfl rfl rfl)
      (fun _ hp => hp) (fun _ _ _ h => h) (by omega))
    (liftSessReC_caseOpt_qFree_sessOK (by omega) (Qa := fun _ parts' => PrepPartsWF ℓ w Pt parts')
      (Be := 0) (Bn := 873 * bW + 25004 * w + 2 ^ 38 + 2 ^ 37 + 2 ^ 36 + 2 ^ 35) rfl
      (fun ρ5 hp5 _ => by
        rcases ρ5 with (_ | ⟨_, _⟩)
        exact ⟨trivial, le_rfl, fun p' hp' => by
          simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero] at hp'
          exact hp5.2 p' hp'⟩)
      ret_none_sessOK
      (SessOK.conseq (lift_spqrRecvV1BodyComp_sessOK hw64 hw192 hPt hℓ A qc hCrypto
          (bW := bW) (Γ := EPartsT :: .opt EPartsT :: Γ4)
          .v0 (.fst (.snd .v4)) (.fst (.snd (.snd .v4))) (.snd (.snd (.snd .v4)))
          (Bprt := 0) (Bme := 0) (Bmi := 0) (Bmr := 0)
          (fun ρ6 hp6 _ => by
            rcases ρ6 with (_ | ⟨_, _⟩)
            simp only [liftExpr, Expr.v0, liftVar, Expr.eval, Env.get_cons_zero]
            exact ⟨trivial, hp6.2, le_rfl⟩)
          (fun _ _ _ => ⟨trivial, le_rfl⟩)
          (fun _ _ _ => ⟨trivial, le_rfl⟩)
          (fun ρ6 hp6 _ => by
            rcases ρ6 with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨pre, _⟩⟩⟩⟩⟩)
            simp only [liftExpr, Expr.v4, liftVar, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
            exact ⟨trivial, hp6.1.1.1.1.1.1.1.1.1.1.2, le_rfl⟩)
          rfl rfl rfl rfl)
        (fun _ hp => hp) (fun _ _ _ h => h) (by omega))
      (by omega))
    (by omega)

/-- Polymorphic `SessOK` for `spqrRecvAtomicC (withAtomicSmp I) inpE` (`inpE` may contain oracle
queries; `bW ≤ 2 ^ 25`). -/
theorem spqrRecvAtomicC_sessOK {ℓ w bW : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) (hbW : Fits w (400 * bW + 2 ^ 31))
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    (inpE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (.prod (B 32) (B 32))) {Be : ℕ}
    (he : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) inpE)
      (fun _ p => p.1.length ≤ 3600000 ∧ p.2.length ≤ bW) Be) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega)) (spqrRecvAtomicC (withAtomicSmp I) inpE))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
          Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1)
      (Be + 980 * bW + 25006 * w + 2 ^ 39 + 2 ^ 38) := by
  dsimp only [spqrRecvAtomicC]
  rw [liftSessReC_bind]
  let body := liftCompEmpty (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := withAtomicSmp I)
    (spqrRecvComp (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K_ml) (decT := decT) (encT := encT)
      (emptyE2EIface (withAtomicSmp I))
      (Γ := [.prod (EB 32) (EB 32)]) .v0)
  have hwk : liftSessReC (w := w) C K_ml Dh encPt encT decT lam I (by omega) (wk1Comp (Γ := Γ) body) =
      (liftSessReC (w := w) C K_ml Dh encPt encT decT lam I (by omega) body).renameM
        (fun ⦃_⦄ v => wk1Ren v) := by
    dsimp only [wk1Comp]
    rw [renComp_eq_renameM wk1Ren body, liftSessReC_renameM]
  rw [hwk]
  have hbody0 := lift_spqrRecvComp_sessOK hw64 hw192 hPt hℓ hbW A qc hCrypto (Γ := [.prod (EB 32) (EB 32)])
    (P := fun ρ0 => (envHd ρ0).1.length ≤ 3600000 ∧ (envHd ρ0).2.length ≤ bW)
    .v0 (Be := 0)
    (fun ρ0 hp0 _ => by rcases ρ0 with (_ | ⟨_, _⟩); exact ⟨trivial, hp0.1, hp0.2, le_rfl⟩) rfl
  have hbody : SessOK w (aEnc ℓ Pt) A ((spqrSiteD1600 (w := w) (by omega) qc))
      (fun ρ1 : Env (.prod (B 32) (B 32) :: Γ) =>
        P (envTl ρ1) ∧ ((envHd ρ1).1.length ≤ 3600000 ∧ (envHd ρ1).2.length ≤ bW))
      (((liftSessReC C K_ml Dh encPt encT decT lam I (by omega)) body).renameM (fun ⦃_⦄ v => wk1Ren v))
      (fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
          Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1)
      (980 * bW + 25006 * w + 2 ^ 39 + 2 ^ 38) :=
    SessOK.conseq (hbody0.renameM (fun ⦃_⦄ v => wk1Ren v) fun ρ1 hp1 hρ1 => by
      rcases ρ1 with (_ | ⟨x, _⟩)
      exact ⟨.cons x .nil, hp1.2, ⟨hρ1.1, trivial⟩, fun _ v => by rcases v with _ | v' <;> [rfl; nomatch v'],
        fun _ hy out hout =>
          let h1 := hy out hout
          ⟨h1, sat_pqShp_of_len_le h1⟩⟩)
      (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  exact SessOK.conseq (SessOK.bind he hbody) (fun _ hp => hp) (fun _ _ _ h => h) (by omega)

/-- Direct `exprFitsW ∧ field_lens ≤ bW ∧ exprWork` for `sessPureOp .signalMsgParse a`
(`Fits w (400 * bW + 2 ^ 31)`, `ℓ < 10 ^ 6`). -/
theorem sessPureOp_signalMsgParse_ok {ℓ w bW : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hℓ : ℓ < 10 ^ 6) (hbW : Fits w (400 * bW + 2 ^ 31)) {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (B 32)) (ρ : Env Γ) {Ba : ℕ}
    (ha : exprFitsW w (aEnc ℓ Pt) a ρ ∧ (a.eval ρ).length ≤ bW ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f a ρ ≤ Ba) :
    let e := sessPureOp .signalMsgParse a
    exprFitsW w (aEnc ℓ Pt) e ρ ∧
      (∀ sp, e.eval ρ = some sp → sp.2.1.length ≤ bW ∧ sp.2.2.1.length ≤ bW ∧
          (∀ addr, sp.2.2.2 = some addr → addr.length ≤ bW)) ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Ba + 200 * bW + 52000000 := by
  intro e
  have haLen := ha.2.1
  have hsp : ∀ sp, AtomicPureOp.eval ℓ Pt .signalMsgParse (a.eval ρ) = some sp →
      sp.2.1.length ≤ bW ∧ sp.2.2.1.length ≤ bW ∧
        (∀ addr, sp.2.2.2 = some addr → addr.length ≤ bW) := by
    intro sp hp
    dsimp only [AtomicPureOp.eval] at hp
    rcases hm : CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec (a.eval ρ) with _ | m <;>
      rw [hm] at hp
    · cases hp
    · dsimp only at hp
      injection hp with hp'; subst hp'
      refine ⟨(List.length_take_le _ _).trans haLen, (List.length_take_le _ _).trans haLen, ?_⟩
      intro addr haddr
      rcases had : m.addresses with _ | ad <;> rw [had] at haddr
      · cases haddr
      · dsimp only [Option.map] at haddr
        injection haddr with haddr'; subst haddr'
        exact (List.length_take_le _ _).trans haLen
  have hvf : ValFitsW w (aEnc ℓ Pt) (.opt signalParsedT) (AtomicPureOp.eval ℓ Pt .signalMsgParse (a.eval ρ)) := by
    cases hp : AtomicPureOp.eval ℓ Pt .signalMsgParse (a.eval ρ) with
    | none => exact trivial
    | some sp =>
        obtain ⟨hct, hpq, had⟩ := hsp sp hp
        rcases sp with ⟨⟨ver, rk, ctr, pctr⟩, ct, pqm, ad?⟩
        refine ⟨⟨valFitsW_bv8 hw64 ver, lt_of_le_of_lt (by change (BitCodec.encode rk).length ≤ 256; rw [pk_len])
              (fits_of_lt_2pow64 hw64 (by norm_num)),
            valFitsW_bv32 hw64 ctr, valFitsW_bv32 hw64 pctr⟩,
          valFitsW_bytes_of_fits hbW 32 ct (hct.trans (by omega)),
          valFitsW_bytes_of_fits hbW 32 pqm (hpq.trans (by omega)), ?_⟩
        cases had' : ad? with
        | none => exact trivial
        | some av => exact valFitsW_bytes_of_fits hbW 32 av ((had av had').trans (by omega))
  have hio : (atomicPureOps ℓ Pt).ioW .signalMsgParse (a.eval ρ) ≤ 4 * (bW / 32) + 35 := by
    have hinIo : (B (ℓ := ℓ) (Pt := Pt) 32).io (a.eval ρ) ≤ bW / 32 + 2 := by rw [ty_io_bytes]; omega
    have houtIo : (Ty.opt (signalParsedT (ℓ := ℓ) (Pt := Pt))).io
        (AtomicPureOp.eval ℓ Pt .signalMsgParse (a.eval ρ)) ≤ 3 * (bW / 32) + 30 := by
      cases hp : AtomicPureOp.eval ℓ Pt .signalMsgParse (a.eval ρ) with
      | none => rw [ty_io_opt_none]; omega
      | some sp =>
          obtain ⟨hct, hpq, had⟩ := hsp sp hp
          rcases sp with ⟨⟨ver, rk, ctr, pctr⟩, ct, pqm, ad?⟩
          dsimp only at hct hpq had
          have hadIo : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io ad? ≤ bW / 32 + 3 := by
            cases had' : ad? with
            | none => rw [ty_io_opt_none]; omega
            | some av =>
                have hl := had av had'
                rw [ty_io_opt_some, ty_io_bytes]; omega
          have hu8 : (U8 (ℓ := ℓ) (Pt := Pt)).io ver = 1 := rfl
          have hpk : (PK (ℓ := ℓ) (Pt := Pt)).io rk = 2 := rfl
          change (Ty.opt (.prod (.prod U8 (.prod PK (.prod U32 U32)))
              (.prod (B 32) (.prod (B 32) (.opt (B 32)))))).io
              (some ((ver, rk, ctr, pctr), ct, pqm, ad?)) ≤ 3 * (bW / 32) + 30
          rw [ty_io_opt_some, ty_io_prod, ty_io_prod, ty_io_prod, ty_io_prod, ty_io_prod,
            ty_io_prod, hu8, hpk, ty_io_u32, ty_io_u32, ty_io_bytes, ty_io_bytes]
          omega
    exact (Nat.add_le_add hinIo houtIo).trans (by omega)
  have hd := sessPureOp_fits_ok hw64 hw192 qc .signalMsgParse a ρ
    (Bio := 4 * (bW / 32) + 35) (bio_fits_of_fits400 hbW (by omega)) ⟨ha.1, ha.2.2⟩ hvf hio
  have hcost : (atomicPureOps ℓ Pt).cost .signalMsgParse = ℓ / 32 + 18 := rfl
  exact ⟨hd.1,
    fun sp hp => by
      dsimp only [e] at hp
      rw [eval_sessPureOp] at hp
      exact hsp sp hp,
    hd.2.trans (by rw [hcost]; omega)⟩

private theorem addrCheckE_ok {ℓ w bW : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hbW : Fits w (400 * bW + 2 ^ 31))
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qBE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .bool)
    (addrs : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (.opt (B 32))) (ρ : Env Γ) {Bq Ba : ℕ}
    (hq : exprFitsW w (aEnc ℓ Pt) qBE ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f qBE ρ ≤ Bq)
    (had : exprFitsW w (aEnc ℓ Pt) addrs ρ ∧ (∀ addr, addrs.eval ρ = some addr → addr.length ≤ bW) ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f addrs ρ ≤ Ba) :
    exprFitsW w (aEnc ℓ Pt) (addrCheckE idA idB qBE addrs) ρ ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f (addrCheckE idA idB qBE addrs) ρ ≤
        Bq + Ba + 50 * bW + 750000 := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  have hoptLit : ∀ (o : Option Bytes), (∀ bs, o = some bs → bs.length ≤ 36) → exprFitsW w (aEnc ℓ Pt)
        (optBytesLitE (Γ := Γ) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) o) ρ ∧
      (∀ bs, (optBytesLitE (Γ := Γ) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) o).eval ρ = some bs → bs.length ≤ 36) ∧
      exprWork WD.f
        (optBytesLitE (Γ := Γ) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) o) ρ ≤ 250000 := by
    intro o ho
    cases ho' : o with
    | none =>
        exact ⟨trivial, (fun _ h => by simp only [optBytesLitE, Expr.eval] at h; cases h), Nat.zero_le _⟩
    | some bs =>
        have hbs36 := ho bs ho'
        have hlit := sessPureScalar_ok hw64 hw192 qc (.bytesLit 32 bs) .unit ρ (Ba := 0)
          ⟨trivial, le_rfl⟩ (valFitsW_bytes_of_le hw64 32 bs (hbs36.trans (by norm_num)))
          (by
            simp only [atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
              Ops.ioW, B, Ty.io, atomicSig, AtomicSort.io]
            change 1 + ((bs.length + 31) / 32 + 1) ≤ 50
            omega)
          (by simp only [atomicPureOps, AtomicPureOp.cost, hp32]; omega)
        exact ⟨hlit.1,
          (fun addr h => by
            dsimp only [optBytesLitE, sOpPure] at h
            rw [Expr.eval, eval_sessPureOp, AtomicPureOp.eval] at h
            injection h with h'; subst h'; exact hbs36),
          hlit.2⟩
  have hab := hoptLit (paramsV1 C K_ml idA idB).addrAB (serializedPartyAddresses_len_le_36 .A .B)
  have hba := hoptLit (paramsV1 C K_ml idA idB).addrBA (serializedPartyAddresses_len_le_36 .B .A)
  let expE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (.opt (B 32)) :=
    .ite qBE (optBytesLitE (paramsV1 C K_ml idA idB).addrAB) (optBytesLitE (paramsV1 C K_ml idA idB).addrBA)
  have hexpLen : ∀ bs, expE.eval ρ = some bs → bs.length ≤ 36 :=
    expr_ite_eval_cases (t := .opt (B (ℓ := ℓ) (Pt := Pt) 32)) qBE _ _ ρ
      (fun v : Option Bytes => ∀ bs, v = some bs → bs.length ≤ 36)
      (fun _ => hab.2.1) (fun _ => hba.2.1)
  have hexpWork : exprWork WD.f expE ρ ≤ Bq + 250000 := exprWork_ite_le hq.2 hab.2.2 hba.2.2
  let ρ1 : Env (.prod (.opt (B 32)) (.opt (B 32)) :: Γ) := .cons (addrs.eval ρ, expE.eval ρ) ρ
  let bodyChk : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
      (.prod (.opt (B 32)) (.opt (B 32)) :: Γ) .bool :=
    .caseOpt (.fst .v0) (.bool true) (.caseOpt (.snd .v1) (.bool false) (sOpPure (.bytesEq 32 32) (.pair .v1 .v0)))
  have hbody : exprFitsW w (aEnc ℓ Pt) bodyChk ρ1 ∧ exprWork WD.f bodyChk ρ1 ≤ 50 * bW + 500000 := by
    refine ⟨exprFitsW_caseOpt trivial (fun _ => trivial) (fun ad hadEq =>
        exprFitsW_caseOpt trivial (fun _ => trivial) (fun ex hexEq => ?_)),
      (exprWork_caseOpt_le (B := 50 * bW + 500000) (Nat.zero_le 0) (fun _ => Nat.zero_le _)
        (fun ad hadEq =>
          (exprWork_caseOpt_le (B := 50 * bW + 500000) (Nat.zero_le 0) (fun _ => Nat.zero_le _)
            (fun ex hexEq => ?_)).trans (by omega))).trans (by omega)⟩
    · simp only [ρ1, Expr.v0, Expr.eval, Env.get_cons_zero] at hadEq
      simp only [ρ1, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hexEq
      have hadL := had.2.1 ad hadEq
      have hexL := hexpLen ex hexEq
      exact (sessPureOp_fits_ok hw64 hw192 qc (.bytesEq 32 32) (.pair .v1 .v0)
        (.cons ex (.cons ad ρ1)) (Bio := bW / 32 + 10)
        (bio_fits_of_fits400 hbW (by omega)) ⟨⟨trivial, trivial⟩, le_rfl⟩
        trivial
        (by
          change (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B 32)).io (ad, ex) + Ty.bool.io _ ≤ bW / 32 + 10
          rw [ty_io_prod, ty_io_bytes, ty_io_bytes]
          simp only [Ty.io, hp32]; omega)).1
    · simp only [ρ1, Expr.v0, Expr.eval, Env.get_cons_zero] at hadEq
      simp only [ρ1, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hexEq
      have hadL := had.2.1 ad hadEq
      have hexL := hexpLen ex hexEq
      have hcost : (atomicPureOps ℓ Pt).cost (.bytesEq 32 32) = 64 := rfl
      exact (sessPureOp_fits_ok hw64 hw192 qc (.bytesEq 32 32) (.pair .v1 .v0)
        (.cons ex (.cons ad ρ1)) (Ba := 0) (Bio := bW / 32 + 10)
        (bio_fits_of_fits400 hbW (by omega)) ⟨⟨trivial, trivial⟩, le_rfl⟩
        trivial
        (by
          change (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B 32)).io (ad, ex) + Ty.bool.io _ ≤ bW / 32 + 10
          rw [ty_io_prod, ty_io_bytes, ty_io_bytes]
          simp only [Ty.io, hp32]; omega)).2.trans (by rw [hcost]; omega)
  dsimp only [addrCheckE, eLet]
  exact ⟨⟨⟨had.1, exprFitsW_ite hq.1 (fun _ => hab.1) (fun _ => hba.1)⟩, hbody.1⟩,
    (Nat.add_le_add (Nat.add_le_add had.2.2 hexpWork) hbody.2).trans (by omega)⟩

private theorem qFree_optBytesLitE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} (o : Option Bytes) : qFree ((sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam))
      (optBytesLitE (Γ := Γ) (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) o) = true := by
  cases o <;> rfl

private theorem qFree_addrCheckE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (qBE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .bool)
    (addrs : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (.opt (B 32)))
    (hq : qFree ((sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam)) qBE = true)
    (ha : qFree ((sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam)) addrs = true) :
    qFree ((sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam))
      (addrCheckE idA idB qBE addrs).not = true := by
  dsimp only [addrCheckE, eLet, qFree]
  rw [ha, hq, qFree_optBytesLitE, qFree_optBytesLitE]
  rfl

private theorem parseBodyE_lct_ok {ℓ w bW : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hbW : Fits w (400 * bW + 2 ^ 31))
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) {Γ : List (Ty (atomicSig ℓ Pt))}
    (rv : Bytes × Option (BitVec 256)) (rOpt : Option (Bytes × Option (BitVec 256)))
    (sp : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote)
    (qb : Bool) (pq0 w0 : Bytes) (ρ0 : Env Γ) (hw0Len : w0.length ≤ bW) (hw9 : 9 ≤ w0.length) :
    let Γb : List (Ty (atomicSig ℓ Pt)) :=
      (.prod (B 32) (.opt BV256)) :: (.opt (.prod (B 32) (.opt BV256))) ::
        signalParsedT :: (.prod .bool (.prod (B 32) (B 32))) :: Γ
    let wE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γb (B 32) := .snd (.snd .v3)
    let n8E : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γb .nat :=
      .sub (sOpPure (.bytesLen 32) wE) (.nat 8)
    let ctrNE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γb .nat :=
      .add (sOpPure .u32ToNat (.fst (.snd (.snd (.fst .v2))))) (.nat 1)
    let lctPartE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γb (lctT (ℓ := ℓ) (Pt := Pt)) :=
      .pair ctrNE
        (.pair (.pair (sOpPure (.bytesTake 32) (.pair n8E wE)) (sOpPure .bytesToU64Le
              (sOpPure (.bytesTakeK 32 8) (sOpPure (.bytesDrop 32) (.pair n8E wE)))))
          (effSaltE (.snd .v0)))
    let ρ4' : Env Γb := .cons rv (.cons rOpt (.cons sp (.cons (qb, (pq0, w0)) ρ0)))
    exprFitsW w (aEnc ℓ Pt) lctPartE ρ4' ∧ (lctPartE.eval ρ4').1 ≤ 2 ^ 32 ∧
      (lctPartE.eval ρ4').2.1.1.length + 8 ≤ w0.length ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f lctPartE ρ4' ≤ 360 * bW + 2000000 := by
  intro Γb wE n8E ctrNE lctPartE ρ4'
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  have h1 : Fits w 1 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h8 : Fits w 8 := fits_of_lt_2pow64 hw64 (by norm_num)
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  have hcostBl : (atomicPureOps ℓ Pt).cost (.bytesLen 32) ≤ 20 := by
    have hb32 : bits 32 = 6 := by decide
    simp only [atomicPureOps, AtomicPureOp.cost, hp32, hb32]; omega
  have hdiv : 32 * (bW / 32) ≤ bW := Nat.mul_div_le bW 32
  have h0d : 0 ≤ bW / 32 := Nat.zero_le _
  have hu := sessPureU32ToNat_ok hw64 hw192 qc (.fst (.snd (.snd (.fst .v2)))) ρ4' (Ba := 0) ⟨trivial, le_rfl⟩
  have hlt32 : sp.1.2.2.1.toNat < 2 ^ 32 := sp.1.2.2.1.isLt
  have huEv : (sOpPure .u32ToNat (.fst (.snd (.snd (.fst .v2)))) :
      Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γb .nat).eval ρ4' =
      sp.1.2.2.1.toNat := by
    change (sessPureOp .u32ToNat (.fst (.snd (.snd (.fst .v2))))).eval ρ4' = sp.1.2.2.1.toNat
    rw [eval_sessPureOp]; rfl
  have hctrFit : exprFitsW w (aEnc ℓ Pt) ctrNE ρ4' :=
    ⟨hu.1, h1, fits_of_lt_2pow64 hw64 (by
      change (sOpPure .u32ToNat (.fst (.snd (.snd (.fst .v2)))) :
        Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γb .nat).eval ρ4' + 1 < 2 ^ 64
      rw [huEv]; exact lt_trans (Nat.add_lt_add_right hlt32 1) (by norm_num))⟩
  have hbl := sessPureOp_fits_ok hw64 hw192 qc (.bytesLen 32) wE ρ4'
    (Bio := bW / 32 + 5) (bio_fits_of_fits400 hbW (by omega)) ⟨trivial, le_rfl⟩
    (lt_of_le_of_lt (by omega : w0.length ≤ 400 * bW + 2 ^ 31) hbW) (by
      change (B (ℓ := ℓ) (Pt := Pt) 32).io w0 + (bits w0.length / 256 + 1) ≤ bW / 32 + 5
      rw [ty_io_bytes, bits_div256_zero_of_fits hw192 hbW hw0Len]
      omega)
  have hwBl : exprWork WD.f n8E ρ4' ≤ 50 * bW + 50000 :=
    (Nat.add_le_add_right (hbl.2.trans (Nat.add_le_add_left
          (Nat.mul_le_mul_left 1600 (Nat.add_le_add_right hcostBl (bW / 32 + 5))) 0))
      0).trans (by omega)
  have hn8Fit : exprFitsW w (aEnc ℓ Pt) n8E ρ4' := ⟨hbl.1, h8⟩
  have hn8Ev : n8E.eval ρ4' = w0.length - 8 := by
    change (sessPureOp (.bytesLen 32) wE).eval ρ4' - 8 = w0.length - 8
    rw [eval_sessPureOp]; rfl
  let k8 := n8E.eval ρ4'
  have hk8Le : k8 ≤ bW := by dsimp only [k8]; rw [hn8Ev]; exact (Nat.sub_le _ 8).trans hw0Len
  have htyNat : ∀ m : ℕ, (Ty.nat : Ty (atomicSig ℓ Pt)).io m = bits m / 256 + 1 := fun _ => rfl
  have htake := sessPureOp_fits_ok hw64 hw192 qc (.bytesTake 32) (.pair n8E wE) ρ4'
    (Bio := 2 * (bW / 32) + 10) (bio_fits_of_fits400 hbW (by omega))
    ⟨⟨hn8Fit, trivial⟩, Nat.add_le_add_right hwBl 0⟩
    (valFitsW_bytes_of_fits hbW 32 _ ((List.length_take_le' _ w0).trans (hw0Len.trans (by omega)))) (by
      have htl : (w0.take k8).length ≤ bW := (List.length_take_le' k8 w0).trans hw0Len
      change (Ty.prod .nat (B (ℓ := ℓ) (Pt := Pt) 32)).io (k8, w0) +
        (B (ℓ := ℓ) (Pt := Pt) 32).io (w0.take k8) ≤ 2 * (bW / 32) + 10
      rw [ty_io_prod, htyNat, ty_io_bytes, ty_io_bytes, bits_div256_zero_of_fits hw192 hbW hk8Le]
      omega)
  have hcostTk : (atomicPureOps ℓ Pt).cost (.bytesTake 32) = 33 := rfl
  have hwTake : exprWork WD.f (sOpPure (.bytesTake 32) (.pair n8E wE)) ρ4' ≤ 150 * bW + 200000 :=
    htake.2.trans (by rw [hcostTk]; omega)
  have hdrop := sessPureOp_fits_ok hw64 hw192 qc (.bytesDrop 32) (.pair n8E wE) ρ4'
    (Bio := 2 * (bW / 32) + 10) (bio_fits_of_fits400 hbW (by omega))
    ⟨⟨hn8Fit, trivial⟩, Nat.add_le_add_right hwBl 0⟩
    (valFitsW_bytes_of_fits hbW 32 _ ((by
          simp only [List.length_drop]; exact Nat.sub_le _ _ :
          (w0.drop k8).length ≤ w0.length).trans (hw0Len.trans (by omega))))
    (by
      have hdl : (w0.drop k8).length ≤ bW := by simp only [List.length_drop]; exact (Nat.sub_le _ _).trans hw0Len
      change (Ty.prod .nat (B (ℓ := ℓ) (Pt := Pt) 32)).io (k8, w0) +
        (B (ℓ := ℓ) (Pt := Pt) 32).io (w0.drop k8) ≤ 2 * (bW / 32) + 10
      rw [ty_io_prod, htyNat, ty_io_bytes, ty_io_bytes, bits_div256_zero_of_fits hw192 hbW hk8Le]
      omega)
  have hcostDr : (atomicPureOps ℓ Pt).cost (.bytesDrop 32) = 33 := rfl
  have hwDrop : exprWork WD.f (sOpPure (.bytesDrop 32) (.pair n8E wE)) ρ4' ≤ 150 * bW + 200000 :=
    hdrop.2.trans (by rw [hcostDr]; omega)
  let drBs := (sOpPure (.bytesDrop 32) (.pair n8E wE)).eval ρ4'
  have hdrEv : drBs = w0.drop k8 := by
    change (sessPureOp (.bytesDrop 32) (.pair n8E wE)).eval ρ4' = w0.drop k8
    rw [eval_sessPureOp]; rfl
  have hdrLen : drBs.length ≤ bW := by
    rw [hdrEv]; simp only [List.length_drop]; exact (Nat.sub_le _ _).trans hw0Len
  have htk8 := sessPureOp_fits_ok hw64 hw192 qc (.bytesTakeK 32 8) (sOpPure (.bytesDrop 32) (.pair n8E wE)) ρ4'
    (Bio := bW / 32 + 10) (bio_fits_of_fits400 hbW (by omega)) ⟨hdrop.1, hwDrop⟩
    (valFitsW_bytes_of_le hw64 8 _ ((List.length_take_le 8 _).trans (by norm_num))) (by
      have ht8 : (drBs.take 8).length ≤ 8 := List.length_take_le 8 _
      change (B (ℓ := ℓ) (Pt := Pt) 32).io drBs + (B (ℓ := ℓ) (Pt := Pt) 8).io (drBs.take 8) ≤ bW / 32 + 10
      rw [ty_io_bytes, ty_io_bytes]
      omega)
  have hcostTk8 : (atomicPureOps ℓ Pt).cost (.bytesTakeK 32 8) = 40 := rfl
  have hwTk8 : exprWork WD.f (sOpPure (.bytesTakeK 32 8) (sOpPure (.bytesDrop 32) (.pair n8E wE))) ρ4' ≤
      200 * bW + 300000 :=
    htk8.2.trans (by rw [hcostTk8]; omega)
  let tk8Bs := (sOpPure (.bytesTakeK 32 8) (sOpPure (.bytesDrop 32) (.pair n8E wE))).eval ρ4'
  have htk8Len : tk8Bs.length ≤ 8 := by
    have htk8Ev : tk8Bs = drBs.take 8 := by
      change (sessPureOp (.bytesTakeK 32 8) (sOpPure (.bytesDrop 32) (.pair n8E wE))).eval ρ4' = _
      rw [eval_sessPureOp]; rfl
    rw [htk8Ev]; exact List.length_take_le 8 _
  have hu64 := sessPureScalar_ok hw64 hw192 qc .bytesToU64Le
    (sOpPure (.bytesTakeK 32 8) (sOpPure (.bytesDrop 32) (.pair n8E wE))) ρ4'
    (Ba := 200 * bW + 300000) ⟨htk8.1, hwTk8⟩ (valFitsW_bv64 hw64 _)
    (by
      change (B (ℓ := ℓ) (Pt := Pt) 8).io tk8Bs + (U64 (ℓ := ℓ) (Pt := Pt)).io _ ≤ 50
      rw [ty_io_bytes, ty_io_u64]
      omega)
  have hsalt := effSaltE_ok hw64 hw192 qc (.snd .v0) ρ4' (Bs := 0) ⟨trivial, le_rfl⟩
  have hlct1 : (lctPartE.eval ρ4').1 = sp.1.2.2.1.toNat + 1 := by
    change (sessPureOp .u32ToNat (.fst (.snd (.snd (.fst .v2))))).eval ρ4' + 1 = sp.1.2.2.1.toNat + 1
    rw [eval_sessPureOp]; rfl
  have hlct211 : (lctPartE.eval ρ4').2.1.1 = w0.take (w0.length - 8) := by
    change (sessPureOp (.bytesTake 32) (.pair n8E wE)).eval ρ4' = w0.take (w0.length - 8)
    rw [eval_sessPureOp]
    change w0.take (n8E.eval ρ4') = w0.take (w0.length - 8)
    rw [hn8Ev]
  refine ⟨⟨hctrFit, ⟨htake.1, hu64.1⟩, hsalt.1⟩, ?_, ?_, ?_⟩
  · rw [hlct1]; exact Nat.succ_le_of_lt hlt32
  · rw [hlct211, List.length_take, Nat.min_eq_left (Nat.sub_le _ 8)]; omega
  · exact (Nat.add_le_add (Nat.add_le_add_right hu.2 0)
      (Nat.add_le_add (Nat.add_le_add hwTake hu64.2) hsalt.2)).trans (by omega)

private theorem parseBodyE_some_sessOK {ℓ w bW : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) (hbW : Fits w (400 * bW + 2 ^ 31))
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc) (Bc : ℕ) (hBc : Bc < 2 ^ 64)
    {Γ : List (Ty (atomicSig ℓ Pt))} (Pw : Env Γ → Bytes → Prop) :
    SessOK w (aEnc ℓ Pt) A ((spqrSiteD1600 (w := w) (by omega) qc))
      (fun ρ4 : Env ((.prod (B 32) (.opt BV256)) :: (.opt (.prod (B 32) (.opt BV256))) ::
          signalParsedT :: (.prod .bool (.prod (B 32) (B 32))) :: Γ) =>
        let rv := envHd ρ4
        let inp0 := envHd (envTl (envTl (envTl ρ4)))
        let ρ0 := envTl (envTl (envTl (envTl ρ4)))
        (rv.1.length ≤ 352000 ∧ Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) rv.1) ∧
        inp0.2.2.length ≤ bW ∧ 9 ≤ inp0.2.2.length ∧ Pw ρ0 inp0.2.2)
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (.some (parseBodyE Bc)))
      (fun ρ4 y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
          Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
          out.2.1 ≤ Bc ∧
          Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) out.2.2.2.1 ∧
          out.2.2.2.2.1 ≤ 2 ^ 32 ∧
          (∃ w0, Pw (envTl (envTl (envTl (envTl ρ4)))) w0 ∧
            out.2.2.2.2.2.1.1.length + 8 ≤ w0.length ∧ w0.length ≤ bW))
      (370 * bW + w + 2 ^ 23) := by
  let Γb : List (Ty (atomicSig ℓ Pt)) :=
    (.prod (B 32) (.opt BV256)) :: (.opt (.prod (B 32) (.opt BV256))) ::
      signalParsedT :: (.prod .bool (.prod (B 32) (B 32))) :: Γ
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  have h1 : Fits w 1 := fits_of_lt_2pow64 hw64 (by norm_num)
  have hBcFit : Fits w Bc := fits_of_lt_2pow64 hw64 hBc
  let wE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γb (B 32) := .snd (.snd .v3)
  let n8E : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γb .nat :=
    .sub (sOpPure (.bytesLen 32) wE) (.nat 8)
  let ctrNE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γb .nat :=
    .add (sOpPure .u32ToNat (.fst (.snd (.snd (.fst .v2))))) (.nat 1)
  let rkE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γb PK := .fst (.snd (.fst .v2))
  let lctPartE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γb (lctT (ℓ := ℓ) (Pt := Pt)) :=
    .pair ctrNE
      (.pair (.pair (sOpPure (.bytesTake 32) (.pair n8E wE)) (sOpPure .bytesToU64Le
            (sOpPure (.bytesTakeK 32 8) (sOpPure (.bytesDrop 32) (.pair n8E wE)))))
        (effSaltE (.snd .v0)))
  refine SessOK.conseq
    (liftSessReE_some_sessOK (liftSessReE_pair_sessOK (Qa := fun _ (b : Bytes) =>
          b.length ≤ 352000 ∧ Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) b)
        (Ba := 0)
        (by
          rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) _ rfl]
          exact SessOK.ret A WD (fun _ _ _ => trivial)
            (fun ρ4 hp4 _ => by rcases ρ4 with (_ | ⟨rv, _⟩); exact hp4.1)
            (fun _ _ _ => le_rfl))
        (liftSessReE_pair_sessOK (Qa := fun _ (c : ℕ) => c ≤ Bc) (Ba := 500000)
          (by
            rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) _ rfl]
            refine SessOK.ret A WD
              (fun ρ4 _ _ => by
                rcases ρ4 with (_ | ⟨rv, _ | ⟨rOpt, _ | ⟨sp, tail⟩⟩⟩)
                let ρ4' : Env Γb := .cons rv (.cons rOpt (.cons sp tail))
                have hu := sessPureU32ToNat_ok hw64 hw192 qc
                  (.fst (.snd (.snd (.fst .v2)))) ρ4' (Ba := 0) ⟨trivial, le_rfl⟩
                have hlt32 : sp.1.2.2.1.toNat < 2 ^ 32 := sp.1.2.2.1.isLt
                have huEv : (sOpPure .u32ToNat (.fst (.snd (.snd (.fst .v2)))) :
                    Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γb .nat).eval ρ4' =
                    sp.1.2.2.1.toNat := by
                  change (sessPureOp .u32ToNat (.fst (.snd (.snd (.fst .v2))))).eval ρ4' = sp.1.2.2.1.toNat
                  rw [eval_sessPureOp]; rfl
                have hctrFit : exprFitsW w (aEnc ℓ Pt) ctrNE ρ4' :=
                  ⟨hu.1, h1, fits_of_lt_2pow64 hw64 (by
                    change (sOpPure .u32ToNat (.fst (.snd (.snd (.fst .v2)))) :
                      Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γb .nat).eval ρ4' + 1 < 2 ^ 64
                    rw [huEv]; exact lt_trans (Nat.add_lt_add_right hlt32 1) (by norm_num))⟩
                exact exprFitsW_ite ⟨hctrFit, hBcFit⟩ (fun _ => hctrFit) (fun _ => hBcFit))
              (fun ρ4 _ _ =>
                expr_ite_eval_cases (.lt ctrNE (.nat Bc)) ctrNE (.nat Bc) ρ4 (fun v => v ≤ Bc)
                  (fun hlt => Nat.le_of_lt (of_decide_eq_true hlt))
                  (fun _ => le_rfl))
              (fun ρ4 _ _ => by
                have hu : exprWork WD.f (sOpPure .u32ToNat (.fst (.snd (.snd (.fst .v2))))) ρ4 ≤ 250000 :=
                  (sessPureU32ToNat_ok hw64 hw192 qc
                    (.fst (.snd (.snd (.fst .v2)))) ρ4 (Ba := 0) ⟨trivial, le_rfl⟩).2
                have hwCtr : exprWork WD.f ctrNE ρ4 ≤ 250000 := by
                  change exprWork WD.f _ ρ4 + 0 ≤ 250000
                  exact hu
                exact (exprWork_ite_le (B := 250000) (b := .nat Bc)
                  (by change exprWork WD.f ctrNE ρ4 + 0 ≤ 250000; exact hwCtr)
                  hwCtr (Nat.zero_le 250000)).trans (by norm_num)))
          (liftSessReE_pair_sessOK (Qa := fun _ _ => True) (Ba := 0)
            (by
              rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) _ rfl]
              exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ => trivial)
                (fun _ _ _ => le_rfl))
            (liftSessReE_pair_sessOK (Qa := fun _ pt? => Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) pt?)
              (Ba := w + 800000)
              (SessOK.conseq (liftSessReE_ptDec_crypto_sessOK hw64 hPt hℓ A qc hCrypto (Ba := 0)
                  (by
                    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) rkE rfl]
                    exact SessOK.ret A WD (fun _ _ _ => trivial)
                      (fun _ _ _ =>
                        ⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [pk_len]⟩)
                      (fun _ _ _ => le_rfl)))
                (fun _ hp => hp) (fun _ _ _ h => h) (by omega))
              (Qb := fun ρ4 (lct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
                lct.1 ≤ 2 ^ 32 ∧
                  ∃ w0, Pw (envTl (envTl (envTl (envTl ρ4)))) w0 ∧
                    lct.2.1.1.length + 8 ≤ w0.length ∧ w0.length ≤ bW)
              (Bb := 360 * bW + 2000000)
              (by
                rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) lctPartE rfl]
                refine SessOK.ret A WD
                  (fun ρ4 hp4 _ => by
                    rcases ρ4 with (_ | ⟨rv, _ | ⟨rOpt, _ | ⟨sp, _ | ⟨⟨qb, pq0, w0⟩, ρ0⟩⟩⟩⟩)
                    exact (parseBodyE_lct_ok hw64 hw192 hbW qc rv rOpt sp qb pq0 w0 ρ0 hp4.2.1 hp4.2.2.1).1)
                  (fun ρ4 hp4 _ => by
                    rcases ρ4 with (_ | ⟨rv, _ | ⟨rOpt, _ | ⟨sp, _ | ⟨⟨qb, pq0, w0⟩, ρ0⟩⟩⟩⟩)
                    have hlct := parseBodyE_lct_ok (C := C) (K_ml := K_ml) (Dh := Dh)
                      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
                      hw64 hw192 hbW qc rv rOpt sp qb pq0 w0 ρ0 hp4.2.1 hp4.2.2.1
                    exact ⟨hlct.2.1, w0, hp4.2.2.2, hlct.2.2.1, hp4.2.1⟩)
                  (fun ρ4 hp4 _ => by
                    rcases ρ4 with (_ | ⟨rv, _ | ⟨rOpt, _ | ⟨sp, _ | ⟨⟨qb, pq0, w0⟩, ρ0⟩⟩⟩⟩)
                    exact (parseBodyE_lct_ok hw64 hw192 hbW qc rv rOpt sp qb pq0 w0 ρ0
                      hp4.2.1 hp4.2.2.1).2.2.2)))))))
    (fun _ hp => hp) (fun _ y _ hy out hout => by
      obtain ⟨x, rfl, h1, h2, _, h4, h5, h6⟩ := hy
      injection hout with hout'; subst hout'
      exact ⟨h1.1, h1.2, h2, h4, h5, h6⟩)
    (by omega)

/-- Environment-parametric `SessOK` for `parseRecvRawAtomicC (withAtomicSmp I) idA idB Bc inpE`
(`Bc < 2 ^ 64`, `Fits w (400 * bW + 2 ^ 31)`, tight `1650 * bW` wire slope, tracking `Pw ρ w0`!). -/
theorem parseRecvRawAtomicC_pw_sessOK {ℓ w bW : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) (hbW : Fits w (400 * bW + 2 ^ 31))
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    (idA idB : IdentityKey) (Bc : ℕ) (hBc : Bc < 2 ^ 64) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {Pw : Env Γ → Bytes → Prop} (inpE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ
      (.prod .bool (.prod (B 32) (B 32))))
    {Be : ℕ} (he : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) inpE)
      (fun ρ p => p.2.1.length ≤ 3600000 ∧ p.2.2.length ≤ bW ∧ Pw ρ p.2.2) Be) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega)) (parseRecvRawAtomicC (withAtomicSmp I) idA idB Bc inpE))
      (fun ρ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
          Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
          out.2.1 ≤ Bc ∧
          Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) out.2.2.2.1 ∧
          out.2.2.2.2.1 ≤ 2 ^ 32 ∧
          (∃ w0, Pw ρ w0 ∧ out.2.2.2.2.2.1.1.length + 8 ≤ w0.length ∧ w0.length ≤ bW))
      (Be + 1650 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27) := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  have h9 : Fits w 9 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h31 : (2 ^ 31 : ℕ) = 2147483648 := by norm_num
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  have hcostBl : (atomicPureOps ℓ Pt).cost (.bytesLen 32) ≤ 20 := by
    have hb32 : bits 32 = 6 := by decide
    simp only [atomicPureOps, AtomicPureOp.cost, hp32, hb32]; omega
  dsimp only [parseRecvRawAtomicC]
  rw [liftSessReC_bind]
  refine SessOK.conseq (SessOK.bind (Bk := 1650 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27) he ?_)
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  let t0 : Ty (atomicSig ℓ Pt) := .prod .bool (.prod (B 32) (B 32))
  -- 1. ite (bytesLen w < 9)
  refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 50 * bW + 50000)
    (Bt := 1600 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 26 + 2 ^ 25) rfl
    (fun ρ1 hp1 _ => by
      rcases ρ1 with (_ | ⟨⟨qb, pq0, w0⟩, ρ0⟩)
      have hw0Len : w0.length ≤ bW := hp1.2.2.1
      have hbl := sessPureOp_fits_ok hw64 hw192 qc (.bytesLen 32) (.snd (.snd .v0))
        (.cons (qb, (pq0, w0)) ρ0) (Ba := 0) (Bio := bW / 32 + 5)
        (bio_fits_of_fits400 hbW (by omega)) ⟨trivial, le_rfl⟩
        (lt_of_le_of_lt (by omega : w0.length ≤ 400 * bW + 2 ^ 31) hbW)
        (by
          change (B (ℓ := ℓ) (Pt := Pt) 32).io w0 + (bits w0.length / 256 + 1) ≤ bW / 32 + 5
          rw [ty_io_bytes, bits_div256_zero_of_fits hw192 hbW hw0Len]; omega)
      exact ⟨⟨hbl.1, h9⟩, (Nat.add_le_add hbl.2 (Nat.zero_le 0)).trans (by omega)⟩)
    ret_none_sessOK
    (SessOK.conseq (P := fun ρ1 : Env (t0 :: Γ) =>
        (envHd ρ1).2.1.length ≤ 3600000 ∧ (envHd ρ1).2.2.length ≤ bW ∧
          9 ≤ (envHd ρ1).2.2.length ∧ Pw (envTl ρ1) (envHd ρ1).2.2)
      ?_
      (fun ρ1 hp1 => by
        rcases ρ1 with (_ | ⟨⟨qb, pq0, w0⟩, ρ0⟩)
        have hltEv : (Expr.lt (sOpPure (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (.bytesLen 32) (.snd (.snd .v0)))
            (.nat 9)).eval (.cons (qb, (pq0, w0)) ρ0) = decide (w0.length < 9) := by
          change decide ((sessPureOp (.bytesLen 32) (.snd (.snd .v0))).eval
              (.cons (qb, (pq0, w0)) ρ0) < 9) = decide (w0.length < 9)
          rw [eval_sessPureOp]; rfl
        have hf : decide (w0.length < 9) = false := hltEv ▸ hp1.2
        exact ⟨hp1.1.2.1, hp1.1.2.2.1, Nat.not_lt.mp (of_decide_eq_false hf), hp1.1.2.2.2⟩)
      (fun _ _ _ h => h) le_rfl)
    (by omega)
  -- 2. caseOpt (signalMsgParse w)
  refine liftSessReC_caseOpt_qFree_sessOK (by omega)
    (Qa := fun _ (sp : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote) =>
      sp.2.1.length ≤ bW ∧ sp.2.2.1.length ≤ bW ∧
        (∀ addr, sp.2.2.2 = some addr → addr.length ≤ bW))
    (Be := 200 * bW + 52000000)
    (Bn := 1400 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 25) rfl
    (fun ρ1 hp1 _ => by
      rcases ρ1 with (_ | ⟨⟨qb, pq0, w0⟩, ρ0⟩)
      have hsmp := sessPureOp_signalMsgParse_ok hw64 hw192 hℓ hbW qc
        (.snd (.snd .v0)) (.cons (qb, (pq0, w0)) ρ0) (Ba := 0) ⟨trivial, hp1.2.1, le_rfl⟩
      have hw : exprWork WD.f (sOpPure .signalMsgParse (.snd (.snd .v0)))
          (.cons (qb, (pq0, w0)) ρ0) ≤ _ := hsmp.2.2
      exact ⟨hsmp.1, hw.trans (by omega), hsmp.2.1⟩)
    ret_none_sessOK
    (SessOK.conseq (P := fun ρ2 : Env (signalParsedT (ℓ := ℓ) (Pt := Pt) :: t0 :: Γ) =>
        ((envHd (envTl ρ2)).2.1.length ≤ 3600000 ∧ (envHd (envTl ρ2)).2.2.length ≤ bW ∧
          9 ≤ (envHd (envTl ρ2)).2.2.length ∧ Pw (envTl (envTl ρ2)) (envHd (envTl ρ2)).2.2) ∧
        (envHd ρ2).2.2.1.length ≤ bW ∧
        (∀ addr, (envHd ρ2).2.2.2 = some addr → addr.length ≤ bW))
      ?_
      (fun _ hp2 => ⟨hp2.1.1, hp2.2.2.1, hp2.2.2.2⟩)
      (fun _ _ _ h => h) le_rfl)
    (by omega)
  -- 3. ite (.not (addrCheckE ...))
  refine liftSessReC_ite_qFree_sessOK (by omega) (Bb := 50 * bW + 750000)
    (Bt := 1350 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 24)
    (qFree_addrCheckE idA idB _ _ rfl rfl) (fun ρ2 hp2 _ => by
      rcases ρ2 with (_ | ⟨sp, _ | ⟨inp0, ρ0⟩⟩)
      have hac := addrCheckE_ok hw64 hw192 hbW qc idA idB (.fst .v1) (.snd (.snd (.snd .v0)))
        (.cons sp (.cons inp0 ρ0)) (Bq := 0) (Ba := 0)
        ⟨trivial, le_rfl⟩
        ⟨trivial, fun addr haddr => hp2.2.2 addr haddr, le_rfl⟩
      have hw : exprWork WD.f _ (.cons sp (.cons inp0 ρ0)) ≤ _ := hac.2
      exact ⟨hac.1, hw.trans (by omega)⟩)
    ret_none_sessOK
    (SessOK.conseq (P := fun ρ2 : Env (signalParsedT (ℓ := ℓ) (Pt := Pt) :: t0 :: Γ) =>
        ((envHd (envTl ρ2)).2.1.length ≤ 3600000 ∧ (envHd (envTl ρ2)).2.2.length ≤ bW ∧
          9 ≤ (envHd (envTl ρ2)).2.2.length ∧ Pw (envTl (envTl ρ2)) (envHd (envTl ρ2)).2.2) ∧
        (envHd ρ2).2.2.1.length ≤ bW)
      ?_
      (fun _ hp2 => ⟨hp2.1.1, hp2.1.2.1⟩)
      (fun _ _ _ h => h) le_rfl)
    (by omega)
  -- 4. bind spqrRecvAtomicC -> .ret (.caseOpt .v0 .none (.some (parseBodyE Bc)))
  refine liftSessReC_bind_sessOK (by omega)
    (R := fun _ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
        Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1)
    (B₁ := 0 + 980 * bW + 25006 * w + 2 ^ 39 + 2 ^ 38)
    (B₂ := 370 * bW + w + 2 ^ 23)
    (spqrRecvAtomicC_sessOK hw64 hw192 hPt hℓ hbW A qc hCrypto
      (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v0)))) (Be := 0)
      (by
        let recvArgE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
            (signalParsedT (ℓ := ℓ) (Pt := Pt) :: t0 :: Γ) (.prod (B 32) (B 32)) :=
          .pair (.fst (.snd .v1)) (.fst (.snd (.snd .v0)))
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) recvArgE rfl]
        exact SessOK.ret A WD (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ2 hp2 _ => by
            rcases ρ2 with (_ | ⟨sp, _ | ⟨⟨qb, pq0, w0⟩, _⟩⟩)
            exact ⟨hp2.1.1, hp2.2⟩)
          (fun _ _ _ => le_rfl)))
    ?_
    (by omega)
  -- 5. .ret (.caseOpt .v0 .none (.some (parseBodyE Bc)))
  change SessOK w (aEnc ℓ Pt) A WD _
    ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (.caseOpt .v0 .none (.some (parseBodyE Bc))))
    _ (370 * bW + w + 2 ^ 23)
  exact SessOK.conseq
    (liftSessReE_caseOpt_sessOK (Qa := fun _ (rv : Bytes × Option (BitVec 256)) =>
        rv.1.length ≤ 352000 ∧
          Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) rv.1)
      (Be := 0) (Bbody := 370 * bW + w + 2 ^ 23)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) _ rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial)
          (fun ρ3 hp3 _ rv hrv => by
            rcases ρ3 with (_ | ⟨_, _⟩)
            exact hp3.2 rv hrv)
          (fun _ _ _ => le_rfl))
      ret_none_sessOK
      (SessOK.conseq (parseBodyE_some_sessOK hw64 hw192 hPt hℓ hbW A qc hCrypto Bc hBc Pw)
        (fun ρ4 hp4 => ⟨hp4.2, hp4.1.1.1.2⟩)
        (fun _ _ _ h => h) le_rfl))
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)

/-- Environment-parametric `SessOK` for `parseRecvAtomicC (withAtomicSmp I) idA idB Bc qBE pqE wE`
tracking `Pw ρ w0` (gives `out.2.2.2.2.2.1.1.length + 8 ≤ (wE.eval ρ).length` when `wE` is `qFree`). -/
theorem parseRecvAtomicC_pw_sessOK {ℓ w bW : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) (hbW : Fits w (400 * bW + 2 ^ 31))
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    (idA idB : IdentityKey) (Bc : ℕ) (hBc : Bc < 2 ^ 64) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {Pw : Env Γ → Bytes → Prop} (qBE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .bool)
    (pqE wE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (B 32)) {Bq Bpq Bw : ℕ}
    (hq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) qBE) (fun _ _ => True) Bq)
    (hpq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) pqE)
      (fun _ pq => pq.length ≤ 3600000) Bpq)
    (hw : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) wE)
      (fun ρ w0 => w0.length ≤ bW ∧ Pw ρ w0) Bw) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega)) (parseRecvAtomicC (withAtomicSmp I) idA idB Bc qBE pqE wE))
      (fun ρ y => ∀ out, y = some out → out.1.length ≤ 352000 ∧
          Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
          out.2.1 ≤ Bc ∧
          Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) out.2.2.2.1 ∧
          out.2.2.2.2.1 ≤ 2 ^ 32 ∧
          (∃ w0, Pw ρ w0 ∧ out.2.2.2.2.2.1.1.length + 8 ≤ w0.length ∧ w0.length ≤ bW))
      (Bq + Bpq + Bw + 1650 * bW + 25007 * w + 2 ^ 39 + 2 ^ 38 + 2 ^ 27) := by
  have hinp : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (.pair qBE (.pair pqE wE)))
      (fun ρ p => p.2.1.length ≤ 3600000 ∧ p.2.2.length ≤ bW ∧ Pw ρ p.2.2)
      (Bq + (Bpq + Bw)) :=
    SessOK.conseq (liftSessReE_pair_sessOK hq (liftSessReE_pair_sessOK hpq hw))
      (fun _ hp => hp) (fun _ _ _ h => ⟨h.2.1, h.2.2.1, h.2.2.2⟩)
      (le_refl (Bq + (Bpq + Bw)))
  exact SessOK.conseq
    (parseRecvRawAtomicC_pw_sessOK hw64 hw192 hPt hℓ hbW A qc hCrypto idA idB Bc hBc
      (.pair qBE (.pair pqE wE)) hinp)
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)

end SpqrRecvAndParseRecv

/-! ## §5. Wire/Curve Helpers, `SnapEntryWF`, `knownSeedBAtomicFastC`, & `knownSeedDecryptAtomicFastC` -/

section WireCurveAndKnownSeedDecrypt


abbrev liftSessReE_not_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_not_sessOK


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseIM" => sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I
local notation "sReFnM" => sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w
local notation "lReEM" => liftSessReE C K_ml Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOpsM" => atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam
local notation "sTblLM" => sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- Compositional `SessOK` rule for `liftSessReE … (sessPureOp p a)` (unconditional in `qFree`). -/
theorem liftSessReE_pureOp_direct_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseIM) (sReFnM (by omega)))) (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (sSig))}
 {P : Env Γ → Prop}
 (p : AtomicPureOp)
 {a : Expr ((aSessOpsM)) Γ (p.dom ℓ Pt)}
 {Qa : Env Γ → (p.dom ℓ Pt).denote → Prop}
 {Q : Env Γ → (p.cod ℓ Pt).denote → Prop}
 {Ba Bio : ℕ}
 (hBio : Bio ≤ 80000000)
 (ha : SOKw A (WD16 (by omega) qc) P ((lReEM (by omega)) a) Qa Ba)
 (hvf : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w (sEnc) (p.cod ℓ Pt) (AtomicPureOp.eval ℓ Pt p x))
 (hio : ∀ ρ x, P ρ → Qa ρ x → (atomicPureOps ℓ Pt).ioW p x ≤ Bio)
 (hpost : ∀ ρ x, P ρ → Qa ρ x → Q ρ (AtomicPureOp.eval ℓ Pt p x)) :
    SOKw A (WD16 (by omega) qc) P ((lReEM (by omega)) (sessPureOp p a)) Q
      (Ba + 1600 * ((atomicPureOps ℓ Pt).cost p + Bio + 1)) := by
  let WD := (WD16 (by omega) qc)
  have htblNone : (sTblLM) (.inl (.inl (.inl (.inl p)))) = none := rfl
  have hqEq : qFree ((sTblLM)) (sessPureOp p a) = qFree ((sTblLM)) a := by
    dsimp only [sessPureOp, qFree]; rw [htblNone]; rfl
  by_cases hq : qFree ((sTblLM)) (sessPureOp p a) = true
  · have hqa : qFree ((sTblLM)) a = true := hqEq ▸ hq
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) (sessPureOp p a) hq]
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) a hqa] at ha
    exact SessOK.ret A WD
      (fun ρ hp hρ =>
        let hpa := ha.post ρ hp hρ (a.eval ρ) (pure_mem_gsupp_poly _)
        (sessPureOp_direct_ok hw64 hw192 qc p a ρ hBio ⟨ha.fits ρ hp hρ, ha.dyn ρ hp hρ⟩
          (hvf ρ (a.eval ρ) hp hpa) (hio ρ (a.eval ρ) hp hpa)).1)
      (fun ρ hp hρ => by
        have hpa := ha.post ρ hp hρ (a.eval ρ) (pure_mem_gsupp_poly _)
        rw [eval_sessPureOp]
        exact hpost ρ (a.eval ρ) hp hpa)
      (fun ρ hp hρ => by
        have hpa := ha.post ρ hp hρ (a.eval ρ) (pure_mem_gsupp_poly _)
        have hd : exprWork WD.f (sessPureOp p a) ρ ≤ _ :=
          (sessPureOp_direct_ok hw64 hw192 qc p a ρ hBio ⟨ha.fits ρ hp hρ, ha.dyn ρ hp hρ⟩
            (hvf ρ (a.eval ρ) hp hpa) (hio ρ (a.eval ρ) hp hpa)).2
        exact hd.trans (by omega))
  · have hqf :
        qFree ((sTblLM)) (sessPureOp p a) = false :=
      Bool.eq_false_iff.mpr hq
    have heq : liftSessReE (w := w) C K_ml Dh encPt encT decT lam I (by omega) (sessPureOp p a) =
        .bind (liftSessReE (w := w) C K_ml Dh encPt encT decT lam I (by omega) a)
          (.ret (sessPureOp p (.var .zero))) := by
      dsimp only [liftSessReE, liftSessReC]
      exact congrArg (reSampC _)
        (dropSamplePtC_eq_poly (J := sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (c₂ := .bind
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) ((sTblLM)) (ptStbl ℓ Pt W I) (.ret a))
            (.ret (sessPureOp p (.var .zero))))
          (by
            have hnotSome : ¬ ((sTblLM) (.inl (.inl (.inl (.inl p))))).isSome = true := by
              rw [htblNone]; intro h; cases h
            change liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) ((sTblLM)) (ptStbl ℓ Pt W I)
                (.ret (sessPureOp p a)) = _
            dsimp only [liftC, liftE, sessPureOp]
            rw [dite_eq_right_iff.mpr fun h => (hnotSome h).elim]
            dsimp only [guardQ]
            change (if qFree ((sTblLM)) (sessPureOp p a) = true then _ else _) = _
            rw [hqf]; rfl)
          _
          (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I ((sTblLM)) (.ret a), rfl⟩))
    rw [heq]
    exact (SessOK.bind ha (SessOK.ret A WD (e := sessPureOp p (.var .zero))
        (B := 1600 * ((atomicPureOps ℓ Pt).cost p + Bio + 1))
        (fun ρ' hp' _ => by
          rcases ρ' with (_ | ⟨xv, ρ₀⟩)
          exact (sessPureOp_direct_ok hw64 hw192 qc p (.var .zero) (.cons xv ρ₀) hBio
            ⟨trivial, le_rfl⟩ (hvf ρ₀ xv hp'.1 hp'.2) (hio ρ₀ xv hp'.1 hp'.2)).1)
        (fun ρ' hp' _ => by
          rcases ρ' with (_ | ⟨xv, ρ₀⟩)
          rw [eval_sessPureOp]
          exact hpost ρ₀ xv hp'.1 hp'.2)
        (fun ρ' hp' _ => by
          rcases ρ' with (_ | ⟨xv, ρ₀⟩)
          exact (sessPureOp_direct_ok hw64 hw192 qc p (.var .zero) (.cons xv ρ₀) (Ba := 0) hBio
            ⟨trivial, le_rfl⟩ (hvf ρ₀ xv hp'.1 hp'.2) (hio ρ₀ xv hp'.1 hp'.2)).2.trans
            (by omega)))).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

/-- Compositional `SessOK` rule for `orElseOptE x y = .caseOpt x y (.some .v0)`. -/
theorem orElseOptE_sessOK
 {K : MlKem}
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
 {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
 (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
 {Γ : List (Ty (sSig))} {α : Ty (sSig)}
 {P : Env Γ → Prop}
 {x y : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt α)}
 {Qα : Env Γ → α.denote → Prop} {Bx By : ℕ}
 (hx : SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 x) (fun ρ r => ∀ v, r = some v → Qα ρ v) Bx)
 (hy : SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 y) (fun ρ r => ∀ v, r = some v → Qα ρ v) By) :
    SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 (orElseOptE x y))
      (fun ρ r => ∀ v, r = some v → Qα ρ v) (Bx + By) := by
  dsimp only [orElseOptE]
  refine liftSessReE_caseOpt_sessOK hx hy ?_
  refine SessOK.conseq
    (liftSessReE_some_sessOK (Qa := fun ρ' v => Qα (envTl ρ') v) (Ba := 0)
      (by
        rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 .v0 rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial)
          (fun ρ' hp' _ => by rcases ρ' with (_ | ⟨v, _⟩); exact hp'.2)
          (fun _ _ _ => le_rfl)))
    (fun _ hp => hp) (fun _ _ _ hv v hvEq => by
      obtain ⟨x, rfl, hqx⟩ := hv
      injection hvEq with hv'; subst hv'; exact hqx)
    (Nat.zero_le By)

/-- Polymorphic `SessOK` for `lctSaltEqAtomicE cE saltE` (unconditional in `hc`, `hsalt`). -/
theorem lctSaltEqAtomicE_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseIM) (sReFnM (by omega)))) (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (sSig))}
 {P : Env Γ → Prop}
 (cE : Expr ((aSessOpsM)) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
 (saltE : Expr ((aSessOpsM)) Γ BV256)
 {Qc : Env Γ → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
 {Qs : Env Γ → BitVec 256 → Prop}
 {Bc Bsalt : ℕ}
 (hc : SOKw A (WD16 (by omega) qc) P ((lReEM (by omega)) cE) Qc Bc)
 (hsalt : SOKw A (WD16 (by omega) qc) P ((lReEM (by omega)) saltE) Qs Bsalt) :
    SOKw A (WD16 (by omega) qc) P ((lReEM (by omega)) (lctSaltEqAtomicE cE saltE)) (fun _ _ => True)
      (Bc + Bsalt + 250000) := by
  have hcSalt := liftSessReE_snd_sessOK (Q₂ := fun _ _ => True)
    (liftSessReE_snd_sessOK (Q₂ := fun _ _ => True)
      (liftSessReE_snd_sessOK (Q₂ := fun _ _ => True) hc (fun _ _ _ => trivial))
      (fun _ _ _ => trivial))
    (fun _ _ _ => trivial)
  have hpair := liftSessReE_pair_sessOK hcSalt hsalt
  dsimp only [lctSaltEqAtomicE, sOpPure]
  refine SessOK.conseq
    (liftSessReE_pureOp_direct_sessOK hw64 hw192 A qc .bv256Eq (Bio := 10) (by norm_num) hpair
      (fun _ _ _ _ => trivial)
      (fun _ x _ _ => by
        change (Ty.prod BV256 (BV256 (ℓ := ℓ) (Pt := Pt))).io x + Ty.bool.io _ ≤ 10
        rw [ty_io_prod, ty_io_bv256, ty_io_bv256]
        simp only [Ty.io]; norm_num)
      (fun _ _ _ _ => trivial))
    (fun _ hp => hp) (fun _ _ _ h => h)
    (by have hcost : (atomicPureOps ℓ Pt).cost .bv256Eq = 2 := rfl; rw [hcost]; omega)

/-- Polymorphic `SessOK` for `lctSaltEqOfLctAtomicE cE lctE` (unconditional in `hc`, `hlct`). -/
theorem lctSaltEqOfLctAtomicE_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseIM) (sReFnM (by omega)))) (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (sSig))}
 {P : Env Γ → Prop}
 (cE : Expr ((aSessOpsM)) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
 (lctE : Expr ((aSessOpsM)) Γ (lctT (ℓ := ℓ) (Pt := Pt)))
 {Qc : Env Γ → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
 {Ql : Env Γ → (lctT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
 {Bc Blct : ℕ}
 (hc : SOKw A (WD16 (by omega) qc) P ((lReEM (by omega)) cE) Qc Bc)
 (hlct : SOKw A (WD16 (by omega) qc) P ((lReEM (by omega)) lctE) Ql Blct) :
    SOKw A (WD16 (by omega) qc) P ((lReEM (by omega)) (lctSaltEqOfLctAtomicE cE lctE)) (fun _ _ => True)
      (Bc + Blct + 250000) :=
  lctSaltEqAtomicE_sessOK hw64 hw192 A qc cE (.snd (.snd lctE)) hc
    (liftSessReE_snd_sessOK (Q₂ := fun _ _ => True)
      (liftSessReE_snd_sessOK (Q₂ := fun _ _ => True) hlct (fun _ _ _ => trivial))
      (fun _ _ _ => trivial))

end AutoVars

/-- Per-entry invariant on encoded corruption-snapshot triples `(qB, (ep, g)) : (snapT ℓ Pt).denote`:
`ep ≤ 2 ^ 62` (so `ep + 1` and `ep + 2` never overflow 64 bits) and `GhostSnapWF g`. -/
@[expose] def SnapEntryWF (e : Bool × ℕ × GhostState Bytes) : Prop := e.2.1 ≤ 2 ^ 62 ∧ GhostSnapWF e.2.2

private theorem ckCandNatE_pure_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) {Γ : List (Ty (atomicSig ℓ Pt))}
    (ckKeyE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ BV256)
    (ckIdxNatE nNatE lckNatE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .nat)
    (ρ : Env Γ) {Bk Bi Bn Bl Lck : ℕ} (hk : exprFitsW w (aEnc ℓ Pt) ckKeyE ρ ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f ckKeyE ρ ≤ Bk)
    (hi : exprFitsW w (aEnc ℓ Pt) ckIdxNatE ρ ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f ckIdxNatE ρ ≤ Bi)
    (hn : exprFitsW w (aEnc ℓ Pt) nNatE ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f nNatE ρ ≤ Bn)
    (hl : exprFitsW w (aEnc ℓ Pt) lckNatE ρ ∧ lckNatE.eval ρ ≤ Lck ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f lckNatE ρ ≤ Bl) :
    let e := ckCandNatE ckKeyE ckIdxNatE nNatE lckNatE
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ (∀ k d, e.eval ρ = some (.inr (k, d)) → d ≤ Lck) ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ Bk + Bi + Bn + Bl := by
  intro e
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  let inner : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
      (.prod BV256 (.prod .nat (.prod .nat .nat)) :: Γ) (.opt (candT ℓ Pt)) :=
    .ite (.lt (.fst (.snd (.snd .v0))) (.fst (.snd .v0))) .none
      (.ite (.lt (.snd (.snd (.snd .v0))) (.sub (.fst (.snd (.snd .v0))) (.fst (.snd .v0))))
        .none (.some (.inr (.pair (.fst .v0) (.sub (.fst (.snd (.snd .v0))) (.fst (.snd .v0)))))))
  have hinnerFit : ∀ p, exprFitsW w (aEnc ℓ Pt) inner (.cons p ρ) := fun p =>
    exprFitsW_ite ⟨trivial, trivial⟩ (fun _ => trivial) fun _ =>
      exprFitsW_ite ⟨trivial, trivial, trivial⟩ (fun _ => trivial) fun _ => ⟨trivial, trivial, trivial⟩
  have hinnerWork : ∀ p, exprWork WD.f inner (.cons p ρ) = 0 :=
    fun p => exprWork_of_exprNoOp WD.f inner rfl (.cons p ρ)
  refine ⟨⟨⟨hk.1, hi.1, hn.1, hl.1⟩, hinnerFit _⟩, ?_, ?_⟩
  · intro k d hev
    let p0 : (Ty.prod BV256 (.prod .nat (.prod .nat .nat))).denote :=
      (ckKeyE.eval ρ, (ckIdxNatE.eval ρ, (nNatE.eval ρ, lckNatE.eval ρ)))
    dsimp only [e, ckCandNatE, eLet, Expr.v0, Expr.eval] at hev
    change (if decide (p0.2.2.1 < p0.2.1) = true then none
      else if decide (p0.2.2.2 < p0.2.2.1 - p0.2.1) = true then none
      else some (Sum.inr (p0.1, p0.2.2.1 - p0.2.1))) = some (Sum.inr (k, d)) at hev
    cases h1 : decide (p0.2.2.1 < p0.2.1)
    · rw [h1] at hev; simp only [Bool.false_eq_true, ↓reduceIte] at hev
      cases h2 : decide (p0.2.2.2 < p0.2.2.1 - p0.2.1)
      · rw [h2] at hev; simp only [Bool.false_eq_true, ↓reduceIte] at hev
        have hge : ¬ (lckNatE.eval ρ : ℕ) < (nNatE.eval ρ : ℕ) - (ckIdxNatE.eval ρ : ℕ) := of_decide_eq_false h2
        injection hev with hs1
        injection hs1 with hs2
        have hdEq : (nNatE.eval ρ : ℕ) - (ckIdxNatE.eval ρ : ℕ) = (d : ℕ) := congrArg Prod.snd hs2
        exact (Nat.le_of_eq hdEq.symm).trans ((Nat.not_lt.mp hge).trans hl.2.1)
      · rw [h2] at hev; simp only [↓reduceIte] at hev; cases hev
    · rw [h1] at hev; simp only [↓reduceIte] at hev; cases hev
  · have h1 : exprWork WD.f ckKeyE ρ ≤ Bk := hk.2
    have h2 : exprWork WD.f ckIdxNatE ρ ≤ Bi := hi.2
    have h3 : exprWork WD.f nNatE ρ ≤ Bn := hn.2
    have h4 : exprWork WD.f lckNatE ρ ≤ Bl := hl.2.2
    change (exprWork WD.f ckKeyE ρ +
        (exprWork WD.f ckIdxNatE ρ + (exprWork WD.f nNatE ρ + exprWork WD.f lckNatE ρ))) +
      exprWork WD.f inner (.cons (ckKeyE.eval ρ, (ckIdxNatE.eval ρ, (nNatE.eval ρ, lckNatE.eval ρ))) ρ) ≤
      Bk + Bi + Bn + Bl
    rw [hinnerWork]
    omega

private theorem ghostStateSplit_snap_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (GhostStT (ℓ := ℓ) (Pt := Pt)))
    (ρ : Env Γ) {Ba : ℕ} (ha : exprFitsW w (aEnc ℓ Pt) a ρ ∧ GhostSnapWF (a.eval ρ) ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f a ρ ≤ Ba) :
    exprFitsW w (aEnc ℓ Pt) (sOpPure .ghostStateSplit a) ρ ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f (sOpPure .ghostStateSplit a) ρ ≤
        Ba + 2 ^ 33 := by
  have hvf := ghostSnapWF_valFitsW_parts (ℓ := ℓ) (Pt := Pt) hw64 ha.2.1
  have hio := ghostSnapWF_ioW_split (ℓ := ℓ) (Pt := Pt) hw64 hw192 ha.2.1
  have hd := sessPureOp_direct_ok hw64 hw192 qc .ghostStateSplit a ρ
    (Bio := 2 ^ 22) (by norm_num) ⟨ha.1, ha.2.2⟩ hvf hio.1
  have hcost : (atomicPureOps ℓ Pt).cost .ghostStateSplit = 16 := rfl
  have h33 : 1600 * (16 + 2 ^ 22) ≤ 2 ^ 33 := by norm_num
  exact ⟨hd.1, by rw [hcost] at hd; exact hd.2.trans (by omega)⟩

private theorem getLastOptB_pure_ok {ℓ w : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (wf : (o : O.Op) → (O.dom o).denote → ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {α : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (xs : Expr O Γ (.list α)) (ρ : Env Γ) {Bxs : ℕ} (hK : Fits w K)
    (hxs : exprFitsW w enc xs ρ ∧ exprWork wf xs ρ ≤ Bxs) : exprFitsW w enc (getLastOptB K xs) ρ ∧
      exprWork wf (getLastOptB K xs) ρ ≤ Bxs := by
  have hf := foldrB_pure_ok enc wf K xs .none (.caseOpt .v1 (.some .v0) (.some .v0)) ρ
    (fun _ => True) (fun _ _ => True) Bxs 0 0 hK ⟨hxs.1, fun _ _ => trivial, hxs.2⟩ ⟨trivial, trivial, le_rfl⟩
    (fun _ x acc _ _ _ =>
      ⟨exprFitsW_caseOpt trivial (fun _ => trivial) (fun _ _ => trivial),
       trivial,
       Nat.le_of_eq (exprWork_of_exprNoOp wf (.caseOpt .v1 (.some .v0) (.some .v0)) rfl (.cons x (.cons acc ρ)))⟩)
  exact ⟨hf.1, hf.2.2.trans (by omega)⟩

private theorem candK1EntryE_pure_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) {Γ : List (Ty (atomicSig ℓ Pt))}
    (eE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (snapT ℓ Pt))
    (qBE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .bool)
    (yE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ PK)
    (nE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ U32)
    (nNatE lckNatE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .nat) (ρ : Env Γ) {Lck : ℕ}
    (he : exprFitsW w (aEnc ℓ Pt) eE ρ ∧ SnapEntryWF (eE.eval ρ) ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f eE ρ = 0)
    (hq : exprFitsW w (aEnc ℓ Pt) qBE ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f qBE ρ = 0)
    (hy : exprFitsW w (aEnc ℓ Pt) yE ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f yE ρ = 0)
    (hn : exprFitsW w (aEnc ℓ Pt) nE ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f nE ρ = 0)
    (hnn : exprFitsW w (aEnc ℓ Pt) nNatE ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f nNatE ρ = 0)
    (hlck : exprFitsW w (aEnc ℓ Pt) lckNatE ρ ∧ lckNatE.eval ρ ≤ Lck ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f lckNatE ρ = 0) :
    let outE := candK1EntryE eE qBE yE nE nNatE lckNatE
    exprFitsW w (aEnc ℓ Pt) outE ρ ∧ (∀ k d, outE.eval ρ = some (.inr (k, d)) → d ≤ Lck) ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f outE ρ ≤ 2 ^ 34 := by
  intro outE
  let SOp := (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  have h5 : Fits w 5 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h2000 : Fits w 2000 := fits_of_lt_2pow64 hw64 (by norm_num)
  let tB := Ty.prod (snapT ℓ Pt) (.prod .bool (.prod PK (.prod U32 (.prod .nat .nat))))
  let tupVal : tB.denote := (eE.eval ρ, (qBE.eval ρ, (yE.eval ρ, (nE.eval ρ, (nNatE.eval ρ, lckNatE.eval ρ)))))
  let ρ1 : Env (tB :: Γ) := .cons tupVal ρ
  have hgWF : GhostSnapWF tupVal.1.2.2 := he.2.1.2
  have hgsp := ghostStateSplit_snap_ok hw64 hw192 qc (.snd (.snd (.fst .v0))) ρ1 (Ba := 0) ⟨trivial, hgWF, le_rfl⟩
  let rcsE : Expr SOp (tB :: Γ) (.list (drRecvChainT (ℓ := ℓ) (Pt := Pt))) :=
    gpRecvChains (sOpPure .ghostStateSplit (.snd (.snd (.fst .v0))))
  have hrcsFit : exprFitsW w (aEnc ℓ Pt) rcsE ρ1 := hgsp.1
  have hrcsWk : exprWork WD.f rcsE ρ1 ≤ 2 ^ 33 := hgsp.2
  have hpkPred : ∀ (rc : (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote),
      exprFitsW (O := SOp) w (aEnc ℓ Pt)
        (sOpPure .pkEq (.pair (.fst .v0) (.fst (.snd (.snd .v1))))) (.cons rc ρ1) ∧
      exprWork WD.f
        (sOpPure .pkEq (.pair (.fst .v0) (.fst (.snd (.snd .v1))))) (.cons rc ρ1) ≤ 250000 := by
    intro rc
    exact sessPureScalar_ok hw64 hw192 qc .pkEq (.pair (.fst .v0) (.fst (.snd (.snd .v1)))) (.cons rc ρ1) (Ba := 0)
      ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
      (by
        change (Ty.prod PK (PK (ℓ := ℓ) (Pt := Pt))).io (rc.1, tupVal.2.2.1) + Ty.bool.io _ ≤ 50
        rw [ty_io_prod]
        have hpk : ∀ pk, (PK (ℓ := ℓ) (Pt := Pt)).io pk = 2 := fun _ => rfl
        rw [hpk, hpk]; simp only [Ty.io]; norm_num)
  let findRcE : Expr SOp (tB :: Γ) (.opt (drRecvChainT (ℓ := ℓ) (Pt := Pt))) :=
    Expr.findB 5 rcsE (sOpPure .pkEq (.pair (.fst .v0) (.fst (.snd (.snd .v1)))))
  have hfindRcFit : exprFitsW w (aEnc ℓ Pt) findRcE ρ1 := ⟨h5, hrcsFit, fun rc _ => (hpkPred rc).1⟩
  have hfindRcWk : exprWork WD.f findRcE ρ1 ≤ 2 ^ 33 + 5 * 250000 :=
    Nat.add_le_add hrcsWk (loopX_le_mul 5 250000 _ (fun rc => (hpkPred rc).2))
  have hrcSome : ∀ (rc : (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote),
      let ρ2 : Env (drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) := .cons rc ρ1
      let findMkE : Expr SOp (drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) (.opt (.prod BV256 U32)) :=
        Expr.findB 2000 (.snd (.snd .v0)) (sOpPure .u32Eq (.pair (.snd .v0) (.fst (.snd (.snd (.snd .v2))))))
      let ckFallback : Expr SOp (drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) (.opt (candT ℓ Pt)) :=
        Expr.caseOpt (.fst (.snd .v0)) .none
          (ckCandNatE (.fst .v0) (sOpPure .u32ToNat (.snd .v0))
            (.fst (.snd (.snd (.snd (.snd .v2))))) (.snd (.snd (.snd (.snd (.snd .v2))))))
      let rcBody : Expr SOp (drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) (.opt (candT ℓ Pt)) :=
        Expr.caseOpt findMkE ckFallback (.some (.inl (.fst .v0)))
      exprFitsW w (aEnc ℓ Pt) rcBody ρ2 ∧ (∀ k d, rcBody.eval ρ2 = some (.inr (k, d)) → d ≤ Lck) ∧
        exprWork WD.f rcBody ρ2 ≤ 600000000 := by
    intro rc
    let ρ2 : Env (drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) := .cons rc ρ1
    have hu32Pred : ∀ (mk : (Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) U32).denote),
        exprFitsW (O := SOp) w (aEnc ℓ Pt)
          (sOpPure .u32Eq (.pair (.snd .v0) (.fst (.snd (.snd (.snd .v2)))))) (.cons mk ρ2) ∧
        exprWork WD.f (sOpPure .u32Eq (.pair (.snd .v0) (.fst (.snd (.snd (.snd .v2)))))) (.cons mk ρ2) ≤
          250000 := by
      intro mk
      exact sessPureScalar_ok hw64 hw192 qc .u32Eq
        (.pair (.snd .v0) (.fst (.snd (.snd (.snd .v2))))) (.cons mk ρ2) (Ba := 0)
        ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
        (by
          change (Ty.prod U32 (U32 (ℓ := ℓ) (Pt := Pt))).io _ + Ty.bool.io _ ≤ 50
          rw [ty_io_prod, ty_io_u32, ty_io_u32]; simp only [Ty.io]; norm_num)
    let findMkE : Expr SOp (drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) (.opt (.prod BV256 U32)) :=
      Expr.findB 2000 (.snd (.snd .v0)) (sOpPure .u32Eq (.pair (.snd .v0) (.fst (.snd (.snd (.snd .v2))))))
    have hfindMkFit : exprFitsW w (aEnc ℓ Pt) findMkE ρ2 := ⟨h2000, trivial, fun mk _ => (hu32Pred mk).1⟩
    have hfindMkWk : exprWork WD.f findMkE ρ2 ≤ 2000 * 250000 := by
      have hl := loopX_le_mul 2000 250000 (rc.2.2)
        (f := fun mk => exprWork WD.f
          (sOpPure .u32Eq (.pair (.snd .v0) (.fst (.snd (.snd (.snd .v2)))))) (.cons mk ρ2))
        (fun mk => (hu32Pred mk).2)
      dsimp only [findMkE, exprWork]
      exact (Nat.zero_add _).le.trans hl
    have hckSome : ∀ ck : BitVec 256 × BitVec 32,
        let ρ3 : Env (.prod BV256 U32 :: drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) := .cons ck ρ2
        let ckE : Expr SOp (.prod BV256 U32 :: drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) (.opt (candT ℓ Pt)) :=
          ckCandNatE (.fst .v0) (sOpPure .u32ToNat (.snd .v0))
            (.fst (.snd (.snd (.snd (.snd .v2))))) (.snd (.snd (.snd (.snd (.snd .v2)))))
        exprFitsW w (aEnc ℓ Pt) ckE ρ3 ∧ (∀ k d, ckE.eval ρ3 = some (.inr (k, d)) → d ≤ Lck) ∧
          exprWork WD.f ckE ρ3 ≤ 250000 := by
      intro ck
      let ρ3 : Env (.prod BV256 U32 :: drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) := .cons ck ρ2
      have hu := sessPureU32ToNat_ok hw64 hw192 qc (.snd .v0) ρ3 (Ba := 0) ⟨trivial, le_rfl⟩
      have hck := ckCandNatE_pure_ok hw64 qc (.fst .v0) (sOpPure .u32ToNat (.snd .v0))
        (.fst (.snd (.snd (.snd (.snd .v2))))) (.snd (.snd (.snd (.snd (.snd .v2))))) ρ3
        (Bk := 0) (Bi := 250000) (Bn := 0) (Bl := 0) (Lck := Lck)
        ⟨trivial, le_rfl⟩ hu ⟨trivial, le_rfl⟩
        ⟨trivial, by
          simp only [ρ3, ρ2, ρ1, tupVal, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
          exact hlck.2.1, le_rfl⟩
      exact ⟨hck.1, hck.2.1, hck.2.2.trans (by omega)⟩
    let ckFallback : Expr SOp (drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) (.opt (candT ℓ Pt)) :=
      Expr.caseOpt (.fst (.snd .v0)) .none
        (ckCandNatE (.fst .v0) (sOpPure .u32ToNat (.snd .v0))
          (.fst (.snd (.snd (.snd (.snd .v2))))) (.snd (.snd (.snd (.snd (.snd .v2))))))
    refine ⟨exprFitsW_caseOpt hfindMkFit
        (fun _ => exprFitsW_caseOpt trivial (fun _ => trivial) (fun ck _ => (hckSome ck).1))
        (fun _ _ => trivial),
      expr_caseOpt_eval_cases (b := .opt (candT ℓ Pt)) findMkE ckFallback (.some (.inl (.fst .v0))) ρ2
        (fun v => ∀ k d, v = some (.inr (k, d)) → d ≤ Lck)
        (fun _ => expr_caseOpt_eval_cases (b := .opt (candT ℓ Pt)) (.fst (.snd .v0)) .none _ ρ2
          (fun v => ∀ k d, v = some (.inr (k, d)) → d ≤ Lck)
          (fun _ _ _ h => nomatch h)
          (fun ck _ => (hckSome ck).2.1))
        (fun _ _ _ _ h => by simp only [Expr.eval] at h; cases h),
      (exprWork_caseOpt_le (B := 250000) hfindMkWk
        (fun _ => exprWork_caseOpt_le (B := 250000) (e := .fst (.snd .v0)) (Nat.zero_le 0)
          (fun _ => Nat.zero_le _) (fun ck _ => (hckSome ck).2.2))
        (fun _ _ => Nat.zero_le _)).trans (by omega)⟩
  let rcBodyE : Expr SOp (drRecvChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) (.opt (candT ℓ Pt)) :=
    .caseOpt (.findB 2000 (.snd (.snd .v0)) (sOpPure .u32Eq (.pair (.snd .v0) (.fst (.snd (.snd (.snd .v2)))))))
      (.caseOpt (.fst (.snd .v0)) .none (ckCandNatE (.fst .v0) (sOpPure .u32ToNat (.snd .v0))
          (.fst (.snd (.snd (.snd (.snd .v2))))) (.snd (.snd (.snd (.snd (.snd .v2)))))))
      (.some (.inl (.fst .v0)))
  dsimp only [outE, candK1EntryE, eLet]
  have hcondFit : exprFitsW (O := SOp) w (aEnc ℓ Pt) (boolEq (.fst (.fst .v0)) (.fst (.snd .v0))) ρ1 :=
    exprFitsW_ite trivial (fun _ => trivial) (fun _ => trivial)
  have hcondWk : exprWork WD.f (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)) : Expr SOp _ .bool) ρ1 = 0 :=
    exprWork_of_exprNoOp WD.f (boolEq (.fst (.fst .v0)) (.fst (.snd .v0))) rfl ρ1
  refine ⟨⟨⟨he.1, hq.1, hy.1, hn.1, hnn.1, hlck.1⟩, exprFitsW_ite hcondFit
        (fun _ => exprFitsW_caseOpt hfindRcFit (fun _ => trivial) (fun rc _ => (hrcSome rc).1))
        (fun _ => trivial)⟩,
    expr_ite_eval_cases (t := .opt (candT ℓ Pt))
      (boolEq (.fst (.fst .v0)) (.fst (.snd .v0))) (.caseOpt findRcE .none rcBodyE) .none ρ1
      (fun v => ∀ k d, v = some (.inr (k, d)) → d ≤ Lck)
      (fun _ => expr_caseOpt_eval_cases (b := .opt (candT ℓ Pt)) findRcE .none rcBodyE ρ1
        (fun v => ∀ k d, v = some (.inr (k, d)) → d ≤ Lck)
        (fun _ _ _ h => nomatch h)
        (fun rc _ => (hrcSome rc).2.1))
      (fun _ _ _ h => nomatch h),
    ?_⟩
  have heWk : exprWork WD.f eE ρ = 0 := he.2.2
  have hqWk : exprWork WD.f qBE ρ = 0 := hq.2
  have hyWk : exprWork WD.f yE ρ = 0 := hy.2
  have hnWk : exprWork WD.f nE ρ = 0 := hn.2
  have hnnWk : exprWork WD.f nNatE ρ = 0 := hnn.2
  have hlckWk : exprWork WD.f lckNatE ρ = 0 := hlck.2.2
  have hwBody : exprWork WD.f (.ite (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)))
        (.caseOpt findRcE .none rcBodyE) .none) ρ1 ≤ 2 ^ 34 := by
    have hcase : exprWork WD.f (.caseOpt findRcE .none rcBodyE) ρ1 ≤ (2 ^ 33 + 5 * 250000) + 600000000 :=
      exprWork_caseOpt_le (B := 600000000) hfindRcWk (fun _ => Nat.zero_le 600000000)
        (fun rc _ => (hrcSome rc).2.2)
    have hite : exprWork WD.f (.ite (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)))
          (.caseOpt findRcE .none rcBodyE) .none) ρ1 ≤
        0 + ((2 ^ 33 + 5 * 250000) + 600000000) :=
      exprWork_ite_le (B := (2 ^ 33 + 5 * 250000) + 600000000) (Nat.le_of_eq hcondWk) hcase (Nat.zero_le _)
    exact hite.trans (by norm_num)
  change (exprWork WD.f eE ρ + (exprWork WD.f qBE ρ + (exprWork WD.f yE ρ +
          (exprWork WD.f nE ρ + (exprWork WD.f nNatE ρ + exprWork WD.f lckNatE ρ))))) +
    exprWork WD.f
      (.ite (boolEq (.fst (.fst .v0)) (.fst (.snd .v0))) (.caseOpt findRcE .none rcBodyE) .none) ρ1 ≤ 2 ^ 34
  rw [heWk, hqWk, hyWk, hnWk, hnnWk, hlckWk]
  omega

private theorem gpSenderChain_fits_work {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} (wf : (o : O.Op) → (O.dom o).denote → ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (gp : Expr O Γ (ghostPartsT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt) (gpSenderChain gp) ρ = exprFitsW w (aEnc ℓ Pt) gp ρ ∧
      exprWork wf (gpSenderChain gp) ρ = exprWork wf gp ρ := ⟨rfl, rfl⟩

private theorem let5_work_eq {S : Sig} {O : Ops S} (wf : (o : O.Op) → (O.dom o).denote → ℕ) {Γ : List (Ty S)}
    {α1 α2 α3 α4 α5 τ : Ty S} (e1 : Expr O Γ α1) (e2 : Expr O Γ α2) (e3 : Expr O Γ α3)
    (e4 : Expr O Γ α4) (e5 : Expr O Γ α5) (body : Expr O (.prod α1 (.prod α2 (.prod α3 (.prod α4 α5))) :: Γ) τ)
    (ρ : Env Γ) : exprWork wf (.letE (.pair e1 (.pair e2 (.pair e3 (.pair e4 e5)))) body) ρ =
      (exprWork wf e1 ρ + (exprWork wf e2 ρ + (exprWork wf e3 ρ + (exprWork wf e4 ρ + exprWork wf e5 ρ)))) +
      exprWork wf body (.cons (e1.eval ρ, (e2.eval ρ, (e3.eval ρ, (e4.eval ρ, e5.eval ρ)))) ρ) := rfl

private theorem candK3EntryE_pure_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) {Γ : List (Ty (atomicSig ℓ Pt))}
    (eE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (snapT ℓ Pt))
    (qoBE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .bool)
    (yE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ PK)
    (nNatE lckNatE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .nat) (ρ : Env Γ) {Lck : ℕ}
    (he : exprFitsW w (aEnc ℓ Pt) eE ρ ∧ SnapEntryWF (eE.eval ρ) ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f eE ρ = 0)
    (hqo : exprFitsW w (aEnc ℓ Pt) qoBE ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f qoBE ρ = 0)
    (hy : exprFitsW w (aEnc ℓ Pt) yE ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f yE ρ = 0)
    (hnn : exprFitsW w (aEnc ℓ Pt) nNatE ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f nNatE ρ = 0)
    (hlck : exprFitsW w (aEnc ℓ Pt) lckNatE ρ ∧ lckNatE.eval ρ ≤ Lck ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f lckNatE ρ = 0) :
    let outE := candK3EntryE eE qoBE yE nNatE lckNatE
    exprFitsW w (aEnc ℓ Pt) outE ρ ∧ (∀ k d, outE.eval ρ = some (.inr (k, d)) → d ≤ Lck) ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f outE ρ ≤ 2 ^ 34 := by
  intro outE
  let SOp := (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  let tB := Ty.prod (snapT ℓ Pt) (.prod .bool (.prod PK (.prod .nat .nat)))
  let tupVal : tB.denote := (eE.eval ρ, (qoBE.eval ρ, (yE.eval ρ, (nNatE.eval ρ, lckNatE.eval ρ))))
  let ρ1 : Env (tB :: Γ) := .cons tupVal ρ
  have hgsp := ghostStateSplit_snap_ok hw64 hw192 qc (.snd (.snd (.fst .v0))) ρ1 (Ba := 0)
    ⟨trivial, he.2.1.2, le_rfl⟩
  let scOptE : Expr SOp (tB :: Γ) (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt))) :=
    gpSenderChain (sOpPure .ghostStateSplit (.snd (.snd (.fst .v0))))
  have hscOptFit : exprFitsW w (aEnc ℓ Pt) scOptE ρ1 := (gpSenderChain_fits_work WD.f _ ρ1).1.mpr hgsp.1
  have hscOptWk : exprWork WD.f scOptE ρ1 ≤ 0 + 2 ^ 33 := by
    rw [show scOptE = gpSenderChain (sOpPure .ghostStateSplit (.snd (.snd (.fst .v0)))) from rfl,
      (gpSenderChain_fits_work (w := w) WD.f _ ρ1).2]
    exact hgsp.2
  let scBodyE : Expr SOp (drSenderChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) (.opt (candT ℓ Pt)) :=
    .ite (sOpPure .pkEq (.pair (.fst (.fst .v0)) (.fst (.snd (.snd .v1)))))
      (ckCandNatE (.fst (.snd .v0)) (sOpPure .u32ToNat (.snd (.snd .v0)))
        (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd .v1)))))
      .none
  have hscSome : ∀ (sc : (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote),
      let ρ2 : Env (drSenderChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) := .cons sc ρ1
      exprFitsW w (aEnc ℓ Pt) scBodyE ρ2 ∧ (∀ k d, scBodyE.eval ρ2 = some (.inr (k, d)) → d ≤ Lck) ∧
        exprWork WD.f scBodyE ρ2 ≤ 1000000 := by
    intro sc
    let ρ2 : Env (drSenderChainT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) := .cons sc ρ1
    have hpk := sessPureScalar_ok hw64 hw192 qc .pkEq
      (.pair (.fst (.fst .v0)) (.fst (.snd (.snd .v1)))) ρ2 (Ba := 0)
      ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
      (by
        change (Ty.prod PK (PK (ℓ := ℓ) (Pt := Pt))).io _ + Ty.bool.io _ ≤ 50
        rw [ty_io_prod]
        have hpkIo : ∀ pk, (PK (ℓ := ℓ) (Pt := Pt)).io pk = 2 := fun _ => rfl
        rw [hpkIo, hpkIo]; simp only [Ty.io]; norm_num)
    have hu := sessPureU32ToNat_ok hw64 hw192 qc (.snd (.snd .v0)) ρ2 (Ba := 0) ⟨trivial, le_rfl⟩
    have hck := ckCandNatE_pure_ok hw64 qc (.fst (.snd .v0)) (sOpPure .u32ToNat (.snd (.snd .v0)))
      (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd .v1)))) ρ2
      (Bk := 0) (Bi := 250000) (Bn := 0) (Bl := 0) (Lck := Lck)
      ⟨trivial, le_rfl⟩ hu ⟨trivial, le_rfl⟩
      ⟨trivial, by
        simp only [ρ2, ρ1, tupVal, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
        exact hlck.2.1, le_rfl⟩
    exact ⟨exprFitsW_ite hpk.1 (fun _ => hck.1) (fun _ => trivial), expr_ite_eval_cases (t := .opt (candT ℓ Pt))
        (sOpPure .pkEq (.pair (.fst (.fst .v0)) (.fst (.snd (.snd .v1)))))
        (ckCandNatE (.fst (.snd .v0)) (sOpPure .u32ToNat (.snd (.snd .v0)))
          (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd .v1)))))
        .none ρ2
        (fun v => ∀ k d, v = some (.inr (k, d)) → d ≤ Lck)
        (fun _ => hck.2.1) (fun _ _ _ h => nomatch h),
      (exprWork_ite_le (B := 250000) hpk.2 hck.2.2 (Nat.zero_le _)).trans (by norm_num)⟩
  dsimp only [outE, candK3EntryE, eLet]
  have hcondFit : exprFitsW (O := SOp) w (aEnc ℓ Pt) (boolEq (.fst (.fst .v0)) (.fst (.snd .v0))) ρ1 :=
    exprFitsW_ite trivial (fun _ => trivial) (fun _ => trivial)
  have hcondWk : exprWork WD.f (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)) : Expr SOp _ .bool) ρ1 = 0 :=
    exprWork_of_exprNoOp WD.f (boolEq (.fst (.fst .v0)) (.fst (.snd .v0))) rfl ρ1
  have hwBody : exprWork WD.f (.ite (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)))
        (.caseOpt scOptE .none scBodyE) .none) ρ1 ≤ 2 ^ 34 :=
    (exprWork_ite_le (B := (0 + 2 ^ 33) + 1000000) (Nat.le_of_eq hcondWk)
      (exprWork_caseOpt_le (B := 1000000) hscOptWk (fun _ => Nat.zero_le _) (fun sc _ => (hscSome sc).2.2))
      (Nat.zero_le _)).trans (by norm_num)
  have h0Wk : exprWork WD.f eE ρ + (exprWork WD.f qoBE ρ +
        (exprWork WD.f yE ρ + (exprWork WD.f nNatE ρ + exprWork WD.f lckNatE ρ))) ≤ 0 := by
    rw [he.2.2, hqo.2, hy.2, hnn.2, hlck.2.2]
  refine ⟨⟨⟨he.1, hqo.1, hy.1, hnn.1, hlck.1⟩, exprFitsW_ite hcondFit
        (fun _ => exprFitsW_caseOpt hscOptFit (fun _ => trivial) (fun sc _ => (hscSome sc).1))
        (fun _ => trivial)⟩,
    expr_ite_eval_cases (t := .opt (candT ℓ Pt))
      (boolEq (.fst (.fst .v0)) (.fst (.snd .v0))) (.caseOpt scOptE .none scBodyE) .none ρ1
      (fun v => ∀ k d, v = some (.inr (k, d)) → d ≤ Lck)
      (fun _ => expr_caseOpt_eval_cases (b := .opt (candT ℓ Pt)) scOptE .none scBodyE ρ1
        (fun v => ∀ k d, v = some (.inr (k, d)) → d ≤ Lck)
        (fun _ _ _ h => nomatch h)
        (fun sc _ => (hscSome sc).2.1))
      (fun _ _ _ h => nomatch h),
    by
      rw [let5_work_eq]
      exact (Nat.add_le_add h0Wk hwBody).trans (by norm_num)⟩

private theorem candK4CurE_pure_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) {Γ : List (Ty (atomicSig ℓ Pt))}
    (eCurE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (snapT ℓ Pt))
    (qoBE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .bool)
    (tE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .nat)
    (yE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ PK) (ρ : Env Γ)
    (he : exprFitsW w (aEnc ℓ Pt) eCurE ρ ∧ SnapEntryWF (eCurE.eval ρ) ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f eCurE ρ = 0)
    (hqo : exprFitsW w (aEnc ℓ Pt) qoBE ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f qoBE ρ = 0)
    (ht : exprFitsW w (aEnc ℓ Pt) tE ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f tE ρ = 0)
    (hy : exprFitsW w (aEnc ℓ Pt) yE ρ ∧ exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f yE ρ = 0) :
    let outE := candK4CurE eCurE qoBE tE yE
    exprFitsW w (aEnc ℓ Pt) outE ρ ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f outE ρ ≤ 2 ^ 34 := by
  intro outE
  let SOp := (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  have h5 : Fits w 5 := fits_of_lt_2pow64 hw64 (by norm_num)
  let tB := Ty.prod (snapT ℓ Pt) (.prod .bool (.prod .nat PK))
  let tupVal : tB.denote := (eCurE.eval ρ, (qoBE.eval ρ, (tE.eval ρ, yE.eval ρ)))
  let ρ1 : Env (tB :: Γ) := .cons tupVal ρ
  have hgsp := ghostStateSplit_snap_ok hw64 hw192 qc (.snd (.snd (.fst .v0))) ρ1 (Ba := 0)
    ⟨trivial, he.2.1.2, le_rfl⟩
  let gspE : Expr SOp (tB :: Γ) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) :=
    sOpPure .ghostStateSplit (.snd (.snd (.fst .v0)))
  let partsVal := gspE.eval ρ1
  let ρ2 : Env (ghostPartsT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) := .cons partsVal ρ1
  have hscSome : ∀ (sc : (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote),
      let ρ3 : Env (drSenderChainT (ℓ := ℓ) (Pt := Pt) ::
          ghostPartsT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) := .cons sc ρ2
      let scBody : Expr SOp (drSenderChainT (ℓ := ℓ) (Pt := Pt) ::
          ghostPartsT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) (.opt (.prod PK BV256)) :=
        Expr.ite (sOpPure .pkEq (.pair (.fst (.fst .v0)) (.snd (.snd (.snd .v2)))))
          (.caseOpt (getLastOptB 5 (gpRecvChains .v1)) .none (.some (.pair (.fst .v0) (.snd (.fst .v1)))))
          .none
      exprFitsW w (aEnc ℓ Pt) scBody ρ3 ∧ exprWork WD.f scBody ρ3 ≤ 500000 := by
    intro sc
    let ρ3 : Env (drSenderChainT (ℓ := ℓ) (Pt := Pt) :: ghostPartsT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) := .cons sc ρ2
    have hpk := sessPureScalar_ok hw64 hw192 qc .pkEq
      (.pair (.fst (.fst .v0)) (.snd (.snd (.snd .v2)))) ρ3 (Ba := 0)
      ⟨⟨trivial, trivial⟩, le_rfl⟩ trivial
      (by
        change (Ty.prod PK (PK (ℓ := ℓ) (Pt := Pt))).io _ + Ty.bool.io _ ≤ 50
        rw [ty_io_prod]
        have hpkIo : ∀ pk, (PK (ℓ := ℓ) (Pt := Pt)).io pk = 2 := fun _ => rfl
        rw [hpkIo, hpkIo]; simp only [Ty.io]; norm_num)
    have hgl := getLastOptB_pure_ok (aEnc ℓ Pt) WD.f 5 (gpRecvChains .v1) ρ3 (Bxs := 0) h5 ⟨trivial, le_rfl⟩
    exact ⟨exprFitsW_ite hpk.1
        (fun _ => exprFitsW_caseOpt hgl.1 (fun _ => trivial) (fun _ _ => ⟨trivial, trivial⟩))
        (fun _ => trivial),
      (exprWork_ite_le hpk.2
        (exprWork_caseOpt_le (B := 0) hgl.2 (fun _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _))
        (Nat.zero_le _)).trans (by omega)⟩
  dsimp only [outE, candK4CurE, eLet]
  have hcondFit : exprFitsW (O := SOp) w (aEnc ℓ Pt)
      (.and (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)))
        (.eqN (.fst (.snd (.fst .v0))) (.fst (.snd (.snd .v0))))) ρ1 :=
    ⟨exprFitsW_ite trivial (fun _ => trivial) (fun _ => trivial), trivial, trivial⟩
  have hcondWk : exprWork WD.f (.and (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)))
        (.eqN (.fst (.snd (.fst .v0))) (.fst (.snd (.snd .v0)))) : Expr SOp _ .bool) ρ1 = 0 :=
    exprWork_of_exprNoOp WD.f _ rfl ρ1
  refine ⟨⟨⟨he.1, hqo.1, ht.1, hy.1⟩, exprFitsW_ite hcondFit
        (fun _ => ⟨hgsp.1, exprFitsW_caseOpt trivial (fun _ => trivial) (fun sc _ => (hscSome sc).1)⟩)
        (fun _ => trivial)⟩, ?_⟩
  let scBody4E : Expr SOp (drSenderChainT (ℓ := ℓ) (Pt := Pt) ::
      ghostPartsT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ) (.opt (.prod PK BV256)) :=
    .ite (sOpPure .pkEq (.pair (.fst (.fst .v0)) (.snd (.snd (.snd .v2)))))
      (.caseOpt (getLastOptB 5 (gpRecvChains .v1)) .none (.some (.pair (.fst .v0) (.snd (.fst .v1)))))
      .none
  have heWk : exprWork WD.f eCurE ρ = 0 := he.2.2
  have hqoWk : exprWork WD.f qoBE ρ = 0 := hqo.2
  have htWk : exprWork WD.f tE ρ = 0 := ht.2
  have hyWk : exprWork WD.f yE ρ = 0 := hy.2
  change (exprWork WD.f eCurE ρ + (exprWork WD.f qoBE ρ + (exprWork WD.f tE ρ + exprWork WD.f yE ρ))) +
    exprWork WD.f
      (.ite (.and (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)))
          (.eqN (.fst (.snd (.fst .v0))) (.fst (.snd (.snd .v0)))))
        (.letE gspE (.caseOpt (gpSenderChain .v0) .none scBody4E)) .none) ρ1 ≤ 2 ^ 34
  rw [heWk, hqoWk, htWk, hyWk]
  exact (Nat.add_le_add (by norm_num : 0 + (0 + (0 + 0)) ≤ 0) (exprWork_ite_le (Nat.le_of_eq hcondWk)
      (Nat.add_le_add hgsp.2 (exprWork_caseOpt_le (B := 500000) (e := gpSenderChain .v0) (Nat.zero_le 0)
          (fun _ => Nat.zero_le _) (fun sc _ => (hscSome sc).2)))
      (Nat.zero_le _))).trans (by omega)

private theorem candK2EntryE_sessOK {ℓ w Lck : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (eE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (snapT ℓ Pt))
    (qBE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .bool)
    (tE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .nat)
    (yE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ PK)
    (nNatE lckNatE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .nat)
    (hqe : exprNoOp eE = true) (hqq : exprNoOp qBE = true) (hqt : exprNoOp tE = true)
    (hqy : exprNoOp yE = true) (hqn : exprNoOp nNatE = true) (hql : exprNoOp lckNatE = true)
    (he : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) eE ρ ∧ SnapEntryWF (eE.eval ρ))
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) qBE ρ)
    (ht : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) tE ρ)
    (hy : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) yE ρ)
    (hnn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) nNatE ρ)
    (hlck : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) lckNatE ρ ∧ lckNatE.eval ρ ≤ Lck) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (candK2EntryE eE qBE tE yE nNatE lckNatE))
      (fun _ y => ∀ k d, y = some (.inr (k, d)) → d ≤ Lck)
      (w + 2 ^ 34) := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  have h0 : Fits w 0 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h1 : Fits w 1 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h2 : Fits w 2 := fits_of_lt_2pow64 hw64 (by norm_num)
  let tB := Ty.prod (snapT ℓ Pt) (.prod .bool (.prod .nat (.prod PK (.prod .nat .nat))))
  let tupE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ tB :=
    .pair eE (.pair qBE (.pair tE (.pair yE (.pair nNatE lckNatE))))
  have hnoTup : exprNoOp tupE = true := by
    simp only [tupE, AutoSessOuterdfSimPolyBase.exprNoOp, AutoSessOuterdfSimPolyBase.noOpE, hqe, hqq, hqt, hqy, hqn, hql, Bool.and_self]
  have hqtup : qFree ((sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam)) tupE = true :=
    qFree_of_exprNoOp _ tupE hnoTup
  have htup : SessOK w (aEnc ℓ Pt) A WD P ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) tupE)
      (fun _ (p : tB.denote) => SnapEntryWF p.1 ∧ p.2.2.2.2.2 ≤ Lck) 0 := by
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) tupE hqtup]
    exact SessOK.ret A WD
      (fun ρ hp hρ => ⟨(he ρ hp hρ).1, hq ρ hp hρ, ht ρ hp hρ, hy ρ hp hρ, hnn ρ hp hρ, (hlck ρ hp hρ).1⟩)
      (fun ρ hp hρ => ⟨(he ρ hp hρ).2, (hlck ρ hp hρ).2⟩)
      (fun ρ _ _ => Nat.le_of_eq (exprWork_of_exprNoOp WD.f tupE hnoTup ρ))
  dsimp only [candK2EntryE, eLet]
  refine SessOK.conseq (liftSessReE_letE_sessOK htup (Bb := w + 2 ^ 34) ?_)
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  let condE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) (tB :: Γ) .bool :=
    .and (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)))
      (.and (sendsInE (.fst (.snd .v0)) (.fst (.snd (.fst .v0))))
        (.eqN (.fst (.snd (.snd .v0))) (.add (.fst (.snd (.fst .v0))) (.nat 1))))
  have hcond : SessOK w (aEnc ℓ Pt) A WD (fun ρ1 : Env (tB :: Γ) => P (envTl ρ1) ∧ SnapEntryWF (envHd ρ1).1 ∧
        (envHd ρ1).2.2.2.2.2 ≤ Lck)
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) condE)
      (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) condE rfl]
    exact SessOK.ret A WD
      (fun ρ1 hp1 _ => by
        rcases ρ1 with (_ | ⟨⟨⟨_, (ep : ℕ), _⟩, _⟩, _⟩)
        have hep : ep ≤ 2 ^ 62 := hp1.2.1.1
        have hep1 : Fits w (ep + 1) := fits_of_lt_2pow64 hw64 (by omega)
        exact ⟨exprFitsW_ite trivial (fun _ => trivial) (fun _ => trivial),
          ⟨⟨trivial, trivial⟩, exprFitsW_ite trivial
            (fun _ => ⟨⟨h2, trivial⟩, h0⟩) (fun _ => ⟨⟨h2, trivial⟩, h1⟩)⟩,
          trivial, trivial, h1, hep1⟩)
      (fun _ _ _ => trivial)
      (fun ρ1 _ _ => Nat.le_of_eq (exprWork_of_exprNoOp WD.f condE rfl ρ1))
  refine SessOK.conseq
    (liftSessReE_ite_sessOK hcond (Bbody := w + 2 ^ 34) ?_
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) .none rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ _ _ h => nomatch h)
          (fun _ _ _ => Nat.zero_le _)))
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  -- True branch: eLet ghostStateSplit -> caseOpt gpSenderChain -> caseOpt sessionRootCreateChain -> ckCandNatE
  refine SessOK.conseq
    (liftSessReE_letE_sessOK (Qe := fun _ (_ : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote) => True) (Be := 2 ^ 33)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega)
          (sOpPure .ghostStateSplit (.snd (.snd (.fst .v0)))) rfl]
        exact SessOK.ret A WD
          (fun ρ1 hp1 _ => by
            rcases ρ1 with (_ | ⟨p1, ρ0⟩)
            exact (ghostStateSplit_snap_ok hw64 hw192 qc (.snd (.snd (.fst .v0)))
              (.cons p1 ρ0) (Ba := 0) ⟨trivial, hp1.2.1.2, le_rfl⟩).1)
          (fun _ _ _ => trivial)
          (fun ρ1 hp1 _ => by
            rcases ρ1 with (_ | ⟨p1, ρ0⟩)
            exact (ghostStateSplit_snap_ok hw64 hw192 qc (.snd (.snd (.fst .v0)))
              (.cons p1 ρ0) (Ba := 0) ⟨trivial, hp1.2.1.2, le_rfl⟩).2))
      (Bb := w + 2 ^ 21) ?_)
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  refine SessOK.conseq
    (liftSessReE_caseOpt_sessOK (Qa := fun _ (_ : (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote) => True) (Be := 0)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) (gpSenderChain .v0) rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
          (fun _ _ _ => le_rfl))
      (Bbody := w + 2 ^ 21)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) .none rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ _ _ h => nomatch h)
          (fun _ _ _ => Nat.zero_le _))
      ?_)
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  dsimp only [sOpSym]
  refine SessOK.conseq
    (liftSessReE_caseOpt_sessOK (Qa := fun _ (_ : BitVec 256 × BitVec 256) => True) (Be := w + 2 ^ 20)
      (SessOK.conseq (liftSessReE_symOp_crypto_sessOK hw64 hPt hℓ A qc hCrypto .sessionRootCreateChain
          ((1, 256), ((2, 256), (1, 256))) (Ba := 0)
          (by
            rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega)
              (.pair (gpRootKey .v1) (.pair (.fst (.snd (.snd (.snd .v2)))) (.snd (.fst .v0)))) rfl]
            exact SessOK.ret A WD (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
              (fun _ _ _ =>
                ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩,
                 ⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [pk_len]⟩,
                 ⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩⟩)
              (fun _ _ _ => le_rfl)))
        (fun _ hp => hp) (fun _ _ _ _ _ _ => trivial)
        (by
          have hdom : tyDomBits (AtomicSymOp.sessionRootCreateChain.dom ℓ Pt)
              ((1, 256), ((2, 256), (1, 256))) = 768 := by
            change 256 + (256 + 256) = 768; norm_num
          have hcap : sessOpAnsCap ℓ (.sym .sessionRootCreateChain) = 1024 := rfl
          dsimp only
          rw [hdom, hcap]; omega))
      (Bbody := 0)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) .none rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ _ _ h => nomatch h)
          (fun _ _ _ => le_rfl))
      (by
        let Γ4 : List (Ty (atomicSig ℓ Pt)) :=
          .prod BV256 BV256 :: drSenderChainT (ℓ := ℓ) (Pt := Pt) :: ghostPartsT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ
        let lck4E : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ4 .nat :=
          .snd (.snd (.snd (.snd (.snd .v3))))
        let ckE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ4 (.opt (candT ℓ Pt)) :=
          ckCandNatE (.snd .v0) (.nat 0) (.fst (.snd (.snd (.snd (.snd .v3))))) lck4E
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) ckE rfl]
        exact SessOK.ret A WD
          (fun ρ4 _ _ =>
            (ckCandNatE_pure_ok hw64 qc (.snd .v0) (.nat 0) (.fst (.snd (.snd (.snd (.snd .v3))))) lck4E ρ4
              (Bk := 0) (Bi := 0) (Bn := 0) (Bl := 0) (Lck := lck4E.eval ρ4)
              ⟨trivial, le_rfl⟩ ⟨h0, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl, le_rfl⟩).1)
          (fun ρ4 hp4 _ => by
            rcases ρ4 with (_ | ⟨rcOut, _ | ⟨sc0, _ | ⟨gp0, _ | ⟨p1, ρ0⟩⟩⟩⟩)
            exact (ckCandNatE_pure_ok hw64 qc (.snd .v0) (.nat 0) (.fst (.snd (.snd (.snd (.snd .v3))))) lck4E
              (.cons rcOut (.cons sc0 (.cons gp0 (.cons p1 ρ0))))
              (Bk := 0) (Bi := 0) (Bn := 0) (Bl := 0) (Lck := Lck)
              ⟨trivial, le_rfl⟩ ⟨h0, le_rfl⟩ ⟨trivial, le_rfl⟩
              ⟨trivial, hp4.1.1.1.2.2, le_rfl⟩).2.1)
          (fun ρ4 _ _ =>
            (ckCandNatE_pure_ok hw64 qc (.snd .v0) (.nat 0) (.fst (.snd (.snd (.snd (.snd .v3))))) lck4E ρ4
              (Bk := 0) (Bi := 0) (Bn := 0) (Bl := 0) (Lck := lck4E.eval ρ4)
              ⟨trivial, le_rfl⟩ ⟨h0, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl, le_rfl⟩).2.2)))
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)

private theorem candK4InnerE_sessOK {ℓ w Lck : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (ePrevE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (snapT ℓ Pt))
    (qoBE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .bool)
    (tE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .nat)
    (rcSrkE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ PK)
    (scCurPrivE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ BV256)
    (nNatE lckNatE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .nat)
    (hqe : exprNoOp ePrevE = true) (hqq : exprNoOp qoBE = true) (hqt : exprNoOp tE = true)
    (hqr : exprNoOp rcSrkE = true) (hqp : exprNoOp scCurPrivE = true)
    (hqn : exprNoOp nNatE = true) (hql : exprNoOp lckNatE = true) (he : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) ePrevE ρ ∧ SnapEntryWF (ePrevE.eval ρ))
    (hqo : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) qoBE ρ)
    (ht : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) tE ρ)
    (hrc : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) rcSrkE ρ)
    (hpr : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) scCurPrivE ρ)
    (hnn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) nNatE ρ)
    (hlck : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) lckNatE ρ ∧ lckNatE.eval ρ ≤ Lck) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega))
        (candK4InnerE ePrevE qoBE tE rcSrkE scCurPrivE nNatE lckNatE))
      (fun _ y => ∀ k d, y = some (.inr (k, d)) → d ≤ Lck)
      (2 * w + 2 ^ 34) := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  have h0 : Fits w 0 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h1 : Fits w 1 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h2 : Fits w 2 := fits_of_lt_2pow64 hw64 (by norm_num)
  let tB := Ty.prod (snapT ℓ Pt) (.prod .bool (.prod .nat (.prod PK (.prod BV256 (.prod .nat .nat)))))
  let tupE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ tB :=
    .pair ePrevE (.pair qoBE (.pair tE (.pair rcSrkE (.pair scCurPrivE (.pair nNatE lckNatE)))))
  have hnoTup : exprNoOp tupE = true := by
    simp only [tupE, AutoSessOuterdfSimPolyBase.exprNoOp, AutoSessOuterdfSimPolyBase.noOpE, hqe, hqq, hqt, hqr, hqp, hqn, hql, Bool.and_self]
  have htup : SessOK w (aEnc ℓ Pt) A WD P ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) tupE)
      (fun _ (p : tB.denote) => SnapEntryWF p.1 ∧ p.2.2.2.2.2.2 ≤ Lck) 0 := by
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) tupE (qFree_of_exprNoOp _ tupE hnoTup)]
    exact SessOK.ret A WD
      (fun ρ hp hρ => ⟨(he ρ hp hρ).1, hqo ρ hp hρ, ht ρ hp hρ, hrc ρ hp hρ,
        hpr ρ hp hρ, hnn ρ hp hρ, (hlck ρ hp hρ).1⟩)
      (fun ρ hp hρ => ⟨(he ρ hp hρ).2, (hlck ρ hp hρ).2⟩)
      (fun ρ _ _ => Nat.le_of_eq (exprWork_of_exprNoOp WD.f tupE hnoTup ρ))
  dsimp only [candK4InnerE, eLet]
  refine SessOK.conseq (liftSessReE_letE_sessOK htup (Bb := 2 * w + 2 ^ 34) ?_)
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  let condE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) (tB :: Γ) .bool :=
    .and (boolEq (.fst (.fst .v0)) (.fst (.snd .v0)))
      (.and (sendsInE (.fst (.snd .v0)) (.fst (.snd (.fst .v0))))
        (.eqN (.fst (.snd (.snd .v0))) (.add (.fst (.snd (.fst .v0))) (.nat 2))))
  have hcond : SessOK w (aEnc ℓ Pt) A WD (fun ρ1 : Env (tB :: Γ) => P (envTl ρ1) ∧ SnapEntryWF (envHd ρ1).1 ∧
        (envHd ρ1).2.2.2.2.2.2 ≤ Lck)
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) condE)
      (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) condE rfl]
    exact SessOK.ret A WD
      (fun ρ1 hp1 _ => by
        rcases ρ1 with (_ | ⟨⟨⟨_, (ep : ℕ), _⟩, _⟩, _⟩)
        have hep : ep ≤ 2 ^ 62 := hp1.2.1.1
        have hep2 : Fits w (ep + 2) := fits_of_lt_2pow64 hw64 (by omega)
        exact ⟨exprFitsW_ite trivial (fun _ => trivial) (fun _ => trivial),
          ⟨⟨trivial, trivial⟩, exprFitsW_ite trivial
            (fun _ => ⟨⟨h2, trivial⟩, h0⟩) (fun _ => ⟨⟨h2, trivial⟩, h1⟩)⟩,
          trivial, trivial, h2, hep2⟩)
      (fun _ _ _ => trivial)
      (fun ρ1 _ _ => Nat.le_of_eq (exprWork_of_exprNoOp WD.f condE rfl ρ1))
  refine SessOK.conseq
    (liftSessReE_ite_sessOK hcond (Bbody := 2 * w + 2 ^ 34) ?_
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) .none rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ _ _ h => nomatch h)
          (fun _ _ _ => Nat.zero_le _)))
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  refine SessOK.conseq
    (liftSessReE_letE_sessOK (Qe := fun _ (_ : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote) => True) (Be := 2 ^ 33)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega)
          (sOpPure .ghostStateSplit (.snd (.snd (.fst .v0)))) rfl]
        exact SessOK.ret A WD
          (fun ρ1 hp1 _ => by
            rcases ρ1 with (_ | ⟨p1, ρ0⟩)
            exact (ghostStateSplit_snap_ok hw64 hw192 qc (.snd (.snd (.fst .v0)))
              (.cons p1 ρ0) (Ba := 0) ⟨trivial, hp1.2.1.2, le_rfl⟩).1)
          (fun _ _ _ => trivial)
          (fun ρ1 hp1 _ => by
            rcases ρ1 with (_ | ⟨p1, ρ0⟩)
            exact (ghostStateSplit_snap_ok hw64 hw192 qc (.snd (.snd (.fst .v0)))
              (.cons p1 ρ0) (Ba := 0) ⟨trivial, hp1.2.1.2, le_rfl⟩).2))
      (Bb := 2 * w + 2 ^ 22) ?_)
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  refine SessOK.conseq
    (liftSessReE_caseOpt_sessOK (Qa := fun _ (_ : (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote) => True) (Be := 0)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) (gpSenderChain .v0) rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
          (fun _ _ _ => le_rfl))
      (Bbody := 2 * w + 2 ^ 22)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) .none rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ _ _ h => nomatch h)
          (fun _ _ _ => Nat.zero_le _))
      ?_)
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  dsimp only [sOpSym]
  have hdom : tyDomBits (AtomicSymOp.sessionRootCreateChain.dom ℓ Pt) ((1, 256), ((2, 256), (1, 256))) = 768 := by
    change 256 + (256 + 256) = 768; norm_num
  have hcap : sessOpAnsCap ℓ (.sym .sessionRootCreateChain) = 1024 := rfl
  refine SessOK.conseq
    (liftSessReE_caseOpt_sessOK (Qa := fun _ (_ : BitVec 256 × BitVec 256) => True) (Be := w + 2 ^ 20)
      (SessOK.conseq (liftSessReE_symOp_crypto_sessOK hw64 hPt hℓ A qc hCrypto .sessionRootCreateChain
          ((1, 256), ((2, 256), (1, 256))) (Ba := 0)
          (by
            rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega)
              (.pair (gpRootKey .v1) (.pair (.fst (.snd (.snd (.snd .v2)))) (.snd (.fst .v0)))) rfl]
            exact SessOK.ret A WD (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
              (fun _ _ _ =>
                ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩,
                 ⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [pk_len]⟩,
                 ⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩⟩)
              (fun _ _ _ => le_rfl)))
        (fun _ hp => hp) (fun _ _ _ _ _ _ => trivial) (by dsimp only; rw [hdom, hcap]; omega))
      (Bbody := w + 2 ^ 20)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) .none rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ _ _ h => nomatch h)
          (fun _ _ _ => Nat.zero_le _))
      ?_)
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  refine SessOK.conseq
    (liftSessReE_caseOpt_sessOK (Qa := fun _ (_ : BitVec 256 × BitVec 256) => True) (Be := w + 2 ^ 20)
      (SessOK.conseq (liftSessReE_symOp_crypto_sessOK hw64 hPt hℓ A qc hCrypto .sessionRootCreateChain
          ((1, 256), ((2, 256), (1, 256))) (Ba := 0)
          (by
            rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega)
              (.pair (.fst .v0) (.pair (.fst (.snd (.snd (.snd .v3))))
                (.fst (.snd (.snd (.snd (.snd .v3))))))) rfl]
            exact SessOK.ret A WD (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
              (fun _ _ _ =>
                ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩,
                 ⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [pk_len]⟩,
                 ⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩⟩)
              (fun _ _ _ => le_rfl)))
        (fun _ hp => hp) (fun _ _ _ _ _ _ => trivial) (by dsimp only; rw [hdom, hcap]; omega))
      (Bbody := 0)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) .none rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ _ _ h => nomatch h)
          (fun _ _ _ => le_rfl))
      (by
        let Γ5 : List (Ty (atomicSig ℓ Pt)) :=
          .prod BV256 BV256 :: .prod BV256 BV256 :: drSenderChainT (ℓ := ℓ) (Pt := Pt) ::
            ghostPartsT (ℓ := ℓ) (Pt := Pt) :: tB :: Γ
        let lck5E : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ5 .nat :=
          .snd (.snd (.snd (.snd (.snd (.snd .v4)))))
        let ckE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ5 (.opt (candT ℓ Pt)) :=
          ckCandNatE (.snd .v0) (.nat 0) (.fst (.snd (.snd (.snd (.snd (.snd .v4)))))) lck5E
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) ckE rfl]
        exact SessOK.ret A WD
          (fun ρ5 _ _ =>
            (ckCandNatE_pure_ok hw64 qc (.snd .v0) (.nat 0) (.fst (.snd (.snd (.snd (.snd (.snd .v4)))))) lck5E ρ5
              (Bk := 0) (Bi := 0) (Bn := 0) (Bl := 0) (Lck := lck5E.eval ρ5)
              ⟨trivial, le_rfl⟩ ⟨h0, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl, le_rfl⟩).1)
          (fun ρ5 hp5 _ => by
            rcases ρ5 with (_ | ⟨rc2, _ | ⟨rc1, _ | ⟨sc0, _ | ⟨gp0, _ | ⟨p1, ρ0⟩⟩⟩⟩⟩)
            exact (ckCandNatE_pure_ok hw64 qc (.snd .v0) (.nat 0)
              (.fst (.snd (.snd (.snd (.snd (.snd .v4)))))) lck5E
              (.cons rc2 (.cons rc1 (.cons sc0 (.cons gp0 (.cons p1 ρ0)))))
              (Bk := 0) (Bi := 0) (Bn := 0) (Bl := 0) (Lck := Lck)
              ⟨trivial, le_rfl⟩ ⟨h0, le_rfl⟩ ⟨trivial, le_rfl⟩
              ⟨trivial, hp5.1.1.1.1.2.2, le_rfl⟩).2.1)
          (fun ρ5 _ _ =>
            (ckCandNatE_pure_ok hw64 qc (.snd .v0) (.nat 0) (.fst (.snd (.snd (.snd (.snd (.snd .v4)))))) lck5E ρ5
              (Bk := 0) (Bi := 0) (Bn := 0) (Bl := 0) (Lck := lck5E.eval ρ5)
              ⟨trivial, le_rfl⟩ ⟨h0, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl, le_rfl⟩).2.2)))
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)

/-- Polymorphic `SessOK` for `snapCandFastE Ls Lck snapsE qBE tE wE` (`Ls + 1 < 2 ^ 64`,
`Lck < 2 ^ 64`, `Fits w (400 * bW + 2 ^ 31)`), proving that any returned `.inr (k, d)` satisfies
`d ≤ Lck`. -/
theorem snapCandFastE_sessOK {ℓ w bW Ls Lck : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) (hbW : Fits w (400 * bW + 2 ^ 31))
    (hLs : Ls + 1 < 2 ^ 64) (hLck : Lck < 2 ^ 64) {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    (snapsE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (.list (snapT ℓ Pt)))
    (qBE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .bool)
    (tE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .nat)
    (wE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (B 32)) {Bsn Bq Bt Bw : ℕ}
    (hsn : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) snapsE)
      (fun _ snaps => ∀ e ∈ snaps.take Ls, SnapEntryWF e) Bsn)
    (hq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) qBE) (fun _ _ => True) Bq)
    (ht : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) tE) (fun _ _ => True) Bt)
    (hw : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) wE)
      (fun _ w0 => w0.length ≤ bW) Bw) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (snapCandFastE Ls Lck snapsE qBE tE wE))
      (fun _ y => ∀ k d, y = some (.inr (k, d)) → d ≤ Lck)
      (Bsn + Bq + Bt + Bw + 200 * bW + Ls * (3 * w + 2 ^ 37) + 2 ^ 27) := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  have hLsFits : Fits w (Ls + 1) := fits_of_lt_2pow64 hw64 hLs
  have hLckFits : Fits w Lck := fits_of_lt_2pow64 hw64 hLck
  have hinp := liftSessReE_pair_sessOK hsn (liftSessReE_pair_sessOK hq (liftSessReE_pair_sessOK ht hw))
  dsimp only [snapCandFastE, eLet]
  refine SessOK.conseq (liftSessReE_letE_sessOK hinp (Bb := 200 * bW + Ls * (3 * w + 2 ^ 37) + 2 ^ 27) ?_)
    (fun _ hp => hp) (fun _ _ _ h => h) (by linarith)
  refine SessOK.conseq
    (liftSessReE_caseOpt_sessOK (Qa := fun _ (_ : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote) => True)
      (Be := 200 * bW + 52000000)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega)
          (sOpPure .signalMsgParse (.snd (.snd (.snd .v0)))) rfl]
        exact SessOK.ret A WD
          (fun ρ1 hp1 _ => by
            rcases ρ1 with (_ | ⟨⟨snaps0, qb0, t0, w0⟩, ρ0⟩)
            exact (sessPureOp_signalMsgParse_ok hw64 hw192 hℓ hbW qc
              (.snd (.snd (.snd .v0))) (.cons (snaps0, (qb0, (t0, w0))) ρ0) (Ba := 0)
              ⟨trivial, hp1.2.2.2.2, le_rfl⟩).1)
          (fun _ _ _ _ _ => trivial)
          (fun ρ1 hp1 _ => by
            rcases ρ1 with (_ | ⟨⟨snaps0, qb0, t0, w0⟩, ρ0⟩)
            have hs : exprWork WD.f (sOpPure .signalMsgParse (.snd (.snd (.snd .v0))))
                (.cons (snaps0, (qb0, (t0, w0))) ρ0) ≤ _ :=
              (sessPureOp_signalMsgParse_ok hw64 hw192 hℓ hbW qc
                (.snd (.snd (.snd .v0))) (.cons (snaps0, (qb0, (t0, w0))) ρ0) (Ba := 0)
                ⟨trivial, hp1.2.2.2.2, le_rfl⟩).2.2
            exact hs.trans (by omega)))
      (Bbody := Ls * (3 * w + 2 ^ 37) + 500000)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) .none rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ _ _ h => nomatch h)
          (fun _ _ _ => Nat.zero_le _))
      ?_)
    (fun _ hp => hp) (fun _ _ _ h => h) (by
      have h27 : (2 ^ 27 : ℕ) = 134217728 := by norm_num
      rw [h27]; linarith)
  let tCtx := Ty.prod (.list (snapT ℓ Pt))
    (.prod .bool (.prod .bool (.prod .nat (.prod PK (.prod U32 (.prod .nat .nat))))))
  let ctxInitE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) (signalParsedT (ℓ := ℓ) (Pt := Pt) ::
        .prod (.list (snapT ℓ Pt)) (.prod .bool (.prod .nat (B 32))) :: Γ) tCtx :=
    Expr.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.pair (otherE (.fst (.snd .v1))) (.pair (.fst (.snd (.snd .v1)))
      (.pair (.fst (.snd (.fst .v0))) (.pair (.fst (.snd (.snd (.fst .v0))))
        (.pair (sOpPure .u32ToNat (.fst (.snd (.snd (.fst .v0))))) (.nat Lck)))))))
  refine SessOK.conseq
    (liftSessReE_letE_sessOK (Qe := fun _ (ctx : tCtx.denote) =>
        (∀ e ∈ ctx.1.take Ls, SnapEntryWF e) ∧ ctx.2.2.2.2.2.2.2 = Lck)
      (Be := 500000)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) ctxInitE rfl]
        exact SessOK.ret A WD
          (fun ρ2 _ _ => by
            have hu := sessPureU32ToNat_ok hw64 hw192 qc
              (.fst (.snd (.snd (.fst .v0)))) ρ2 (Ba := 0) ⟨trivial, le_rfl⟩
            exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, hu.1, hLckFits⟩)
          (fun ρ2 hp2 _ => by
            rcases ρ2 with (_ | ⟨sp0, _ | ⟨⟨snaps0, qb0, t0, w0⟩, ρ0⟩⟩)
            exact ⟨hp2.1.2.1, rfl⟩)
          (fun ρ2 _ _ => by
            have hu : exprWork WD.f (sOpPure .u32ToNat (.fst (.snd (.snd (.fst .v0))))) ρ2 ≤ 250000 :=
              (sessPureU32ToNat_ok hw64 hw192 qc (.fst (.snd (.snd (.fst .v0)))) ρ2 (Ba := 0) ⟨trivial, le_rfl⟩).2
            change 0 + (0 + (0 + (0 + (0 + (0 + (exprWork WD.f
              (sOpPure .u32ToNat (.fst (.snd (.snd (.fst .v0))))) ρ2 + 0)))))) ≤ 500000
            omega))
      (Bb := Ls * (3 * w + 2 ^ 37)) ?_)
    (fun _ hp => hp) (fun _ _ _ h => h) (by linarith)
  -- Five scans: k1E, k3E, k2E, k4CurOptE, k4E
  have hsnaps0 : ∀ {Δ} {PΔ : Env Δ → Prop}
      (xsE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Δ (.list (snapT ℓ Pt)))
      (hqxs : qFree ((sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam)) xsE = true)
      (hfits : ∀ ρ, PΔ ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) xsE ρ)
      (hwk : ∀ ρ, PΔ ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprWork WD.f xsE ρ = 0)
      (hpost : ∀ ρ, PΔ ρ → EnvFitsW w (aEnc ℓ Pt) ρ → ∀ e ∈ (xsE.eval ρ).take Ls, SnapEntryWF e),
      SessOK w (aEnc ℓ Pt) A WD PΔ ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) xsE)
        (fun _ l => ∀ e ∈ l.take Ls, SnapEntryWF e) 0 := by
    intro Δ PΔ xsE hqxs hfits hwk hpost
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) xsE hqxs]
    exact SessOK.ret A WD hfits hpost fun ρ hp hρ => Nat.le_of_eq (hwk ρ hp hρ)
  let Δctx : List (Ty (atomicSig ℓ Pt)) :=
    tCtx :: signalParsedT (ℓ := ℓ) (Pt := Pt) :: .prod (.list (snapT ℓ Pt)) (.prod .bool (.prod .nat (B 32))) :: Γ
  let Pctx : Env Δctx → Prop := fun ρ3 =>
    ((P (envTl (envTl (envTl ρ3))) ∧ ((∀ e ∈ (envHd (envTl (envTl ρ3))).1.take Ls, SnapEntryWF e) ∧
          True ∧ True ∧ (envHd (envTl (envTl ρ3))).2.2.2.length ≤ bW)) ∧ True) ∧
      ((∀ e ∈ (envHd ρ3).1.take Ls, SnapEntryWF e) ∧ (envHd ρ3).2.2.2.2.2.2.2 = Lck)
  let Qcand : ∀ {Δ : List (Ty (atomicSig ℓ Pt))}, Env Δ → (candT ℓ Pt).denote → Prop :=
    fun _ b => ∀ k d, b = .inr (k, d) → d ≤ Lck
  have hcandUnwrap : ∀ {y : Option (candT ℓ Pt).denote}, (∀ b, y = some b → ∀ k d, b = .inr (k, d) → d ≤ Lck) →
      (∀ k d, y = some (.inr (k, d)) → d ≤ Lck) :=
    fun h k d hy => h (.inr (k, d)) hy k d rfl
  have hk1 : SessOK w (aEnc ℓ Pt) A WD Pctx
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (findSomeOptB Ls (.fst .v0)
          (candK1EntryE .v0 (.fst (.snd .v2)) (.fst (.snd (.snd (.snd (.snd .v2)))))
            (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))
            (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
            (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))))))
      (fun ρ y => ∀ b, y = some b → Qcand ρ b) (0 + Ls * 2 ^ 34) :=
    liftSessReE_findSomeOptB_sessOK (Qβ := Qcand) Ls hLsFits
      (hsnaps0 (Δ := Δctx) (PΔ := Pctx) (.fst .v0) rfl (fun _ _ _ => trivial) (fun _ _ _ => rfl)
        (fun ρ3 hp3 _ => by dsimp only [Δctx] at ρ3; rcases ρ3 with (_ | ⟨ctx, _⟩); exact hp3.2.1))
      (by
        let f1 : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
            (snapT ℓ Pt :: .opt (candT ℓ Pt) :: Δctx) (.opt (candT ℓ Pt)) :=
          candK1EntryE .v0 (.fst (.snd .v2)) (.fst (.snd (.snd (.snd (.snd .v2)))))
            (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))
            (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
            (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) f1 rfl]
        exact SessOK.ret A WD
          (fun ρ' hp' _ => by
            dsimp only [Δctx] at ρ'; rcases ρ' with (_ | ⟨ev, _ | ⟨acc, _ | ⟨ctx, ρ0⟩⟩⟩)
            exact (candK1EntryE_pure_ok hw64 hw192 qc .v0 (.fst (.snd .v2)) (.fst (.snd (.snd (.snd (.snd .v2)))))
              (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))
              (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
              (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
              (.cons ev (.cons acc (.cons ctx ρ0))) (Lck := Lck)
              ⟨trivial, hp'.2, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩
              ⟨trivial, Nat.le_of_eq hp'.1.2.2, rfl⟩).1)
          (fun ρ' hp' _ b hb k d hbk => by
            subst hbk
            dsimp only [Δctx] at ρ'; rcases ρ' with (_ | ⟨ev, _ | ⟨acc, _ | ⟨ctx, ρ0⟩⟩⟩)
            exact (candK1EntryE_pure_ok hw64 hw192 qc .v0 (.fst (.snd .v2)) (.fst (.snd (.snd (.snd (.snd .v2)))))
              (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))
              (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
              (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
              (.cons ev (.cons acc (.cons ctx ρ0))) (Lck := Lck)
              ⟨trivial, hp'.2, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩
              ⟨trivial, Nat.le_of_eq hp'.1.2.2, rfl⟩).2.1 k d hb)
          (fun ρ' hp' _ => by
            dsimp only [Δctx] at ρ'; rcases ρ' with (_ | ⟨ev, _ | ⟨acc, _ | ⟨ctx, ρ0⟩⟩⟩)
            exact (candK1EntryE_pure_ok hw64 hw192 qc .v0 (.fst (.snd .v2)) (.fst (.snd (.snd (.snd (.snd .v2)))))
              (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))
              (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
              (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
              (.cons ev (.cons acc (.cons ctx ρ0))) (Lck := Lck)
              ⟨trivial, hp'.2, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩
              ⟨trivial, Nat.le_of_eq hp'.1.2.2, rfl⟩).2.2))
  have hk3 : SessOK w (aEnc ℓ Pt) A WD Pctx
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (findSomeOptB Ls (.fst .v0)
          (candK3EntryE .v0 (.fst (.snd (.snd .v2))) (.fst (.snd (.snd (.snd (.snd .v2)))))
            (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
            (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))))))
      (fun ρ y => ∀ b, y = some b → Qcand ρ b) (0 + Ls * 2 ^ 34) :=
    liftSessReE_findSomeOptB_sessOK (Qβ := Qcand) Ls hLsFits
      (hsnaps0 (Δ := Δctx) (PΔ := Pctx) (.fst .v0) rfl (fun _ _ _ => trivial) (fun _ _ _ => rfl)
        (fun ρ3 hp3 _ => by dsimp only [Δctx] at ρ3; rcases ρ3 with (_ | ⟨ctx, _⟩); exact hp3.2.1))
      (by
        let f3 : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
            (snapT ℓ Pt :: .opt (candT ℓ Pt) :: Δctx) (.opt (candT ℓ Pt)) :=
          candK3EntryE .v0 (.fst (.snd (.snd .v2))) (.fst (.snd (.snd (.snd (.snd .v2)))))
            (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
            (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) f3 rfl]
        exact SessOK.ret A WD
          (fun ρ' hp' _ => by
            dsimp only [Δctx] at ρ'; rcases ρ' with (_ | ⟨ev, _ | ⟨acc, _ | ⟨ctx, ρ0⟩⟩⟩)
            exact (candK3EntryE_pure_ok hw64 hw192 qc .v0 (.fst (.snd (.snd .v2)))
              (.fst (.snd (.snd (.snd (.snd .v2)))))
              (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
              (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
              (.cons ev (.cons acc (.cons ctx ρ0))) (Lck := Lck)
              ⟨trivial, hp'.2, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩
              ⟨trivial, Nat.le_of_eq hp'.1.2.2, rfl⟩).1)
          (fun ρ' hp' _ b hb k d hbk => by
            subst hbk
            dsimp only [Δctx] at ρ'; rcases ρ' with (_ | ⟨ev, _ | ⟨acc, _ | ⟨ctx, ρ0⟩⟩⟩)
            exact (candK3EntryE_pure_ok hw64 hw192 qc .v0 (.fst (.snd (.snd .v2)))
              (.fst (.snd (.snd (.snd (.snd .v2)))))
              (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
              (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
              (.cons ev (.cons acc (.cons ctx ρ0))) (Lck := Lck)
              ⟨trivial, hp'.2, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩
              ⟨trivial, Nat.le_of_eq hp'.1.2.2, rfl⟩).2.1 k d hb)
          (fun ρ' hp' _ => by
            dsimp only [Δctx] at ρ'; rcases ρ' with (_ | ⟨ev, _ | ⟨acc, _ | ⟨ctx, ρ0⟩⟩⟩)
            exact (candK3EntryE_pure_ok hw64 hw192 qc .v0 (.fst (.snd (.snd .v2)))
              (.fst (.snd (.snd (.snd (.snd .v2)))))
              (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
              (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
              (.cons ev (.cons acc (.cons ctx ρ0))) (Lck := Lck)
              ⟨trivial, hp'.2, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩
              ⟨trivial, Nat.le_of_eq hp'.1.2.2, rfl⟩).2.2))
  have hk2 : SessOK w (aEnc ℓ Pt) A WD Pctx
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (findSomeOptB Ls (.fst .v0)
          (candK2EntryE .v0 (.fst (.snd .v2)) (.fst (.snd (.snd (.snd .v2))))
            (.fst (.snd (.snd (.snd (.snd .v2)))))
            (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
            (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))))))
      (fun ρ y => ∀ b, y = some b → Qcand ρ b) (0 + Ls * (w + 2 ^ 34)) :=
    liftSessReE_findSomeOptB_sessOK (Qβ := Qcand) Ls hLsFits
      (hsnaps0 (Δ := Δctx) (PΔ := Pctx) (.fst .v0) rfl (fun _ _ _ => trivial) (fun _ _ _ => rfl)
        (fun ρ3 hp3 _ => by dsimp only [Δctx] at ρ3; rcases ρ3 with (_ | ⟨ctx, _⟩); exact hp3.2.1))
      ((candK2EntryE_sessOK (Lck := Lck) hw64 hw192 hPt hℓ A qc hCrypto
        (Γ := snapT ℓ Pt :: .opt (candT ℓ Pt) :: Δctx)
        .v0 (.fst (.snd .v2)) (.fst (.snd (.snd (.snd .v2))))
        (.fst (.snd (.snd (.snd (.snd .v2)))))
        (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
        (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
        rfl rfl rfl rfl rfl rfl
        (fun ρ' hp' _ => by rcases ρ' with (_ | ⟨ev, _⟩); exact ⟨trivial, hp'.2⟩)
        (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun ρ' hp' _ => by
          dsimp only [Δctx] at ρ'; rcases ρ' with (_ | ⟨_, _ | ⟨_, _ | ⟨ctx, _⟩⟩⟩)
          exact ⟨trivial, Nat.le_of_eq hp'.1.2.2⟩)).conseq
        (fun _ hp => hp) (fun _ _ _ h b hb k d hbk => by subst hbk; exact h k d hb) le_rfl)
  have hk4Cur : SessOK w (aEnc ℓ Pt) A WD Pctx
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (findSomeOptB Ls (.fst .v0)
          (candK4CurE .v0 (.fst (.snd (.snd .v2))) (.fst (.snd (.snd (.snd .v2))))
            (.fst (.snd (.snd (.snd (.snd .v2))))))))
      (fun _ y => ∀ v : PublicKey × BitVec 256, y = some v → True) (0 + Ls * 2 ^ 34) :=
    liftSessReE_findSomeOptB_sessOK Ls hLsFits
      (hsnaps0 (Δ := Δctx) (PΔ := Pctx) (.fst .v0) rfl (fun _ _ _ => trivial) (fun _ _ _ => rfl)
        (fun ρ3 hp3 _ => by dsimp only [Δctx] at ρ3; rcases ρ3 with (_ | ⟨ctx, _⟩); exact hp3.2.1))
      (by
        let fc : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
            (snapT ℓ Pt :: .opt (.prod PK BV256) :: Δctx) (.opt (.prod PK BV256)) :=
          candK4CurE .v0 (.fst (.snd (.snd .v2)))
            (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd (.snd (.snd .v2)))))
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) fc rfl]
        exact SessOK.ret A WD
          (fun ρ' hp' _ => by
            dsimp only [Δctx] at ρ'; rcases ρ' with (_ | ⟨ev, _ | ⟨acc, _ | ⟨ctx, ρ0⟩⟩⟩)
            exact (candK4CurE_pure_ok hw64 hw192 qc .v0 (.fst (.snd (.snd .v2)))
              (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd (.snd (.snd .v2)))))
              (.cons ev (.cons acc (.cons ctx ρ0)))
              ⟨trivial, hp'.2, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩).1)
          (fun _ _ _ _ _ => trivial)
          (fun ρ' hp' _ => by
            dsimp only [Δctx] at ρ'; rcases ρ' with (_ | ⟨ev, _ | ⟨acc, _ | ⟨ctx, ρ0⟩⟩⟩)
            exact (candK4CurE_pure_ok hw64 hw192 qc .v0 (.fst (.snd (.snd .v2)))
              (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd (.snd (.snd .v2)))))
              (.cons ev (.cons acc (.cons ctx ρ0)))
              ⟨trivial, hp'.2, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩).2))
  have hk4 : SessOK w (aEnc ℓ Pt) A WD Pctx ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (.caseOpt
          (findSomeOptB Ls (.fst .v0) (candK4CurE .v0 (.fst (.snd (.snd .v2))) (.fst (.snd (.snd (.snd .v2))))
              (.fst (.snd (.snd (.snd (.snd .v2)))))))
          .none
          (findSomeOptB Ls (.fst .v1) (candK4InnerE .v0 (.fst (.snd (.snd .v3))) (.fst (.snd (.snd (.snd .v3))))
              (.fst .v2) (.snd .v2)
              (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v3)))))))
              (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v3)))))))))))
      (fun ρ y => ∀ b, y = some b → Qcand ρ b)
      ((0 + Ls * 2 ^ 34) + (0 + Ls * (2 * w + 2 ^ 34))) :=
    liftSessReE_caseOpt_sessOK hk4Cur
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) .none rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ _ h => nomatch h)
          (fun _ _ _ => Nat.zero_le _))
      (liftSessReE_findSomeOptB_sessOK (Qβ := Qcand) Ls hLsFits (hsnaps0 (Δ := .prod PK BV256 :: Δctx)
          (PΔ := fun ρ4 => Pctx (envTl ρ4) ∧ True)
          (.fst .v1) rfl (fun _ _ _ => trivial) (fun _ _ _ => rfl)
          (fun ρ4 hp4 _ => by dsimp only [Δctx] at ρ4; rcases ρ4 with (_ | ⟨_, _ | ⟨ctx, _⟩⟩); exact hp4.1.2.1))
        ((candK4InnerE_sessOK (Lck := Lck) hw64 hw192 hPt hℓ A qc hCrypto
          (Γ := snapT ℓ Pt :: .opt (candT ℓ Pt) :: .prod PK BV256 :: Δctx)
          .v0 (.fst (.snd (.snd .v3))) (.fst (.snd (.snd (.snd .v3))))
          (.fst .v2) (.snd .v2)
          (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v3)))))))
          (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v3)))))))
          rfl rfl rfl rfl rfl rfl rfl
          (fun ρ' hp' _ => by rcases ρ' with (_ | ⟨ev, _⟩); exact ⟨trivial, hp'.2⟩)
          (fun _ _ _ => trivial) (fun _ _ _ => trivial)
          (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
          (fun ρ' hp' _ => by
            dsimp only [Δctx] at ρ'; rcases ρ' with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨ctx, _⟩⟩⟩⟩)
            exact ⟨trivial, Nat.le_of_eq hp'.1.1.2.2⟩)).conseq
          (fun _ hp => hp) (fun _ _ _ h b hb k d hbk => by subst hbk; exact h k d hb) le_rfl))
  refine SessOK.conseq (orElseOptE_sessOK (orElseOptE_sessOK (orElseOptE_sessOK hk1 hk3) hk2) hk4)
    (fun _ hp => hp) (fun _ _ _ h => hcandUnwrap h) ?_
  have hmul : Ls * 2 ^ 34 + Ls * 2 ^ 34 + Ls * (w + 2 ^ 34) +
      (Ls * 2 ^ 34 + Ls * (2 * w + 2 ^ 34)) ≤ Ls * (3 * w + 2 ^ 37) := by
    have hconst : 2 ^ 34 + 2 ^ 34 + (w + 2 ^ 34) + (2 ^ 34 + (2 * w + 2 ^ 34)) ≤ 3 * w + 2 ^ 37 := by
      have h34 : (2 ^ 34 : ℕ) = 17179869184 := by norm_num
      have h37 : (2 ^ 37 : ℕ) = 137438953472 := by norm_num
      rw [h34, h37]; linarith
    calc Ls * 2 ^ 34 + Ls * 2 ^ 34 + Ls * (w + 2 ^ 34) + (Ls * 2 ^ 34 + Ls * (2 * w + 2 ^ 34))
        = Ls * (2 ^ 34 + 2 ^ 34 + (w + 2 ^ 34) + (2 ^ 34 + (2 * w + 2 ^ 34))) := by ring
      _ ≤ Ls * (3 * w + 2 ^ 37) := Nat.mul_le_mul_left Ls hconst
  simp only [Nat.zero_add]
  exact hmul

private theorem hmacOneE_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    (b : BitVec 8) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (kE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ BV256) (hqk : exprNoOp kE = true)
    (hk : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) kE ρ) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (hmacOneE b kE))
      (fun _ _ => True)
      (w + 2 ^ 20) := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  have hp1 : ((1 : ℕ+) : ℕ) = 1 := rfl
  have hb1 : bits ((1 : ℕ+) : ℕ) = 1 := by decide
  dsimp only [hmacOneE, sOpSym]
  refine SessOK.conseq
    (liftSessReE_symOp_crypto_sessOK hw64 hPt hℓ A qc hCrypto (.hmacSha256Op 1) ((1, 256), (1, 10)) (Ba := 250000)
      (by
        let argE := Expr.pair kE (sOpPure (.bytesLit 1 [b]) .unit)
        have hqArg : qFree ((sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam)) argE = true := by
          dsimp only [argE, sOpPure, sessPureOp, qFree]
          rw [qFree_of_exprNoOp _ kE hqk]; rfl
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) argE hqArg]
        exact SessOK.ret A WD
          (fun ρ hp hρ => by
            have hlit := sessPureScalar_ok hw64 hw192 qc (.bytesLit 1 [b]) .unit ρ (Ba := 0)
              ⟨trivial, le_rfl⟩ (valFitsW_bytes_of_le hw64 1 [b] (by norm_num))
              (by scalar_io)
              (by simp only [atomicPureOps, AtomicPureOp.cost, hp1]; norm_num)
            exact ⟨hk ρ hp hρ, hlit.1⟩)
          (fun _ _ _ =>
            ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩,
             ⟨by show ([b].length + 1 - 1) / 1 ≤ 1; norm_num,
              by show (aEnc ℓ Pt (.bytes 1) [b]).length ≤ 10; rw [aEnc_bytes_length]; norm_num⟩⟩)
          (fun ρ _ _ => by
            have hlit : exprWork WD.f (sOpPure (.bytesLit 1 [b]) .unit) ρ ≤ 250000 :=
              (sessPureScalar_ok hw64 hw192 qc (.bytesLit 1 [b]) .unit ρ (Ba := 0)
                ⟨trivial, le_rfl⟩ (valFitsW_bytes_of_le hw64 1 [b] (by norm_num))
                (by scalar_io)
                (by simp only [atomicPureOps, AtomicPureOp.cost, hp1]; norm_num)).2
            have hkw := exprWork_of_exprNoOp WD.f kE hqk ρ
            change exprWork WD.f kE ρ + exprWork WD.f (sOpPure (.bytesLit 1 [b]) .unit) ρ ≤ 250000
            rw [hkw]; omega)))
    (fun _ hp => hp) (fun _ _ _ _ => trivial) (by
      have hdom : tyDomBits ((AtomicSymOp.hmacSha256Op 1).dom ℓ Pt) ((1, 256), (1, 10)) = 266 := by
        change 256 + 10 = 266; norm_num
      have hcap : sessOpAnsCap ℓ (.sym (.hmacSha256Op 1)) = 1024 := rfl
      change 250000 + 97 * (24 + 2 * bits 1 +
          tyDomBits ((AtomicSymOp.hmacSha256Op 1).dom ℓ Pt) ((1, 256), (1, 10))) +
        632 * sessOpAnsCap ℓ (.sym (.hmacSha256Op 1)) + w + 33630 ≤ w + 2 ^ 20
      have hb1' : bits 1 = 1 := by decide
      rw [hb1', hdom, hcap]
      omega)

/-- Polymorphic `SessOK` for `candFinishIterC (withAtomicSmp I) Kc candOptE` (`Kc < 2 ^ 64`). -/
theorem candFinishIterC_sessOK {ℓ w Kc : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) (hKc : Kc < 2 ^ 64)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    (candOptE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (.opt (candT ℓ Pt)))
    {Qc : Env Γ → (candT ℓ Pt).denote → Prop} {Bcand : ℕ}
    (hcand : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) candOptE)
      (fun ρ y => ∀ c, y = some c → Qc ρ c) Bcand) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega)) (candFinishIterC (withAtomicSmp I) Kc candOptE))
      (fun _ y => ∀ sd, y = some sd → sd.length = 32)
      (Bcand + (Kc + 1) * (w + 2 ^ 20) + 500000) := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  have h0 : Fits w 0 := fits_of_lt_2pow64 hw64 (by norm_num)
  have h1 : Fits w 1 := fits_of_lt_2pow64 hw64 (by norm_num)
  have hKcFit : Fits w Kc := fits_of_lt_2pow64 hw64 hKc
  have htoBytes : ∀ {Δ} {PΔ : Env (BV256 :: Δ) → Prop}, SessOK w (aEnc ℓ Pt) A WD PΔ
        ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega)) (.ret (Γ := BV256 :: Δ) (.some (sOpPure .bv256ToBytes32 .v0))))
        (fun _ y => ∀ sd, y = some sd → sd.length = 32) 250000 := by
    intro Δ PΔ
    refine liftSessReC_ret_qFree_sessOK (by omega) A WD rfl
      (fun ρ' _ _ => by
        rcases ρ' with (_ | ⟨kv, ρ0⟩)
        have hlen32 : (AtomicPureOp.eval ℓ Pt .bv256ToBytes32 kv).length = 32 := by
          simp [AtomicPureOp.eval, CryptoGames.HMAC.keyToBytes32]
        exact (sessPureScalar_ok hw64 hw192 qc .bv256ToBytes32 .v0 (.cons kv ρ0) (Ba := 0) ⟨trivial, le_rfl⟩
          (valFitsW_bytes_of_le hw64 32 _
            (by dsimp only [Expr.v0, Expr.eval, Env.get_cons_zero]; rw [hlen32]; norm_num))
          (by
            change (BV256 (ℓ := ℓ) (Pt := Pt)).io kv +
              (B (ℓ := ℓ) (Pt := Pt) 32).io (AtomicPureOp.eval ℓ Pt .bv256ToBytes32 kv) ≤ 50
            rw [ty_io_bv256, ty_io_bytes, hlen32]; norm_num)).1)
      (fun ρ' _ _ sd hsd => by
        rcases ρ' with (_ | ⟨kv, ρ0⟩)
        simp only [sOpPure, eval_sessPureOp, Expr.v0, Expr.eval, atomicSessionOps, atomicFig8Ops,
          ReductionDsl.atomicFsOps, Ops.sum, atomicPureOps, Env.get_cons_zero] at hsd
        injection hsd with hsd'; subst hsd'
        simp [AtomicPureOp.eval, CryptoGames.HMAC.keyToBytes32])
      (fun ρ' _ _ => by
        rcases ρ' with (_ | ⟨kv, ρ0⟩)
        have hlen32 : (AtomicPureOp.eval ℓ Pt .bv256ToBytes32 kv).length = 32 := by
          simp [AtomicPureOp.eval, CryptoGames.HMAC.keyToBytes32]
        exact (sessPureScalar_ok hw64 hw192 qc .bv256ToBytes32 .v0 (.cons kv ρ0) (Ba := 0) ⟨trivial, le_rfl⟩
          (valFitsW_bytes_of_le hw64 32 _
            (by dsimp only [Expr.v0, Expr.eval, Env.get_cons_zero]; rw [hlen32]; norm_num))
          (by
            change (BV256 (ℓ := ℓ) (Pt := Pt)).io kv +
              (B (ℓ := ℓ) (Pt := Pt) 32).io (AtomicPureOp.eval ℓ Pt .bv256ToBytes32 kv) ≤ 50
            rw [ty_io_bv256, ty_io_bytes, hlen32]; norm_num)).2)
  dsimp only [candFinishIterC]
  refine SessOK.conseq
    (liftSessReC_caseOpt_sessOK hcand (Bbody := (Kc + 1) * (w + 2 ^ 20) + 500000)
      (liftSessReC_ret_qFree_sessOK (by omega) A WD rfl (fun _ _ _ => trivial)
        (fun _ _ _ _ h => nomatch h) (fun _ _ _ => Nat.zero_le _))
      ?_)
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  refine liftSessReC_caseSum_qFree_sessOK (by omega)
    (Qa := fun _ (_ : BitVec 256) => True) (Qb := fun _ (_ : BitVec 256 × ℕ) => True)
    (Be := 0) (Bbody := (Kc + 1) * (w + 2 ^ 20) + 500000) rfl
    (fun _ _ _ => ⟨trivial, le_rfl, (fun _ _ => trivial), (fun _ _ => trivial)⟩) (htoBytes <~ (by omega)) ?_
    (by omega)
  dsimp only [chainSeedIterC]
  refine liftSessReC_bind_sessOK (by omega) (R := fun _ (_ : BitVec 256) => True)
    (B₁ := (Kc + 1) * (w + 2 ^ 20)) (B₂ := 250000)
    ?_ htoBytes (by omega)
  refine liftSessReC_bind_sessOK (by omega) (R := fun _ (_ : BitVec 256 × ℕ) => True)
    (B₁ := Kc * (w + 2 ^ 20)) (B₂ := w + 2 ^ 20)
    (liftSessReC_iter_qFree_sessOK (by omega) (a := .prod BV256 .nat) (Inv := fun _ _ (_ : BitVec 256 × ℕ) => True)
      (init := .v0) (body := .ret chainCountStepE)
      (Bi := 0) (Bb := w + 2 ^ 20) hKcFit rfl
      (fun _ _ _ => ⟨trivial, trivial, le_rfl⟩)
      (fun _ _ => by
        let Δstep : List (Ty (atomicSig ℓ Pt)) := .prod BV256 .nat :: .prod BV256 .nat :: candT ℓ Pt :: Γ
        let stepE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
            Δstep (.prod BV256 .nat) := chainCountStepE
        let Pstep : Env Δstep → Prop := fun ρ' =>
          ((P (envTl (envTl (envTl ρ'))) ∧ Qc (envTl (envTl (envTl ρ'))) (envHd (envTl (envTl ρ')))) ∧ True) ∧ True
        change SessOK w (aEnc ℓ Pt) A WD Pstep ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) stepE)
          (fun _ (_ : BitVec 256 × ℕ) => True) (w + 2 ^ 20)
        dsimp only [stepE, chainCountStepE]
        refine SessOK.conseq
          (liftSessReE_ite_sessOK (Bc := 0) (Bbody := w + 2 ^ 20)
            (by
              let cE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Δstep .bool :=
                .eqN (.snd .v0) (.nat 0)
              rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) cE rfl]
              exact SessOK.ret A WD (fun _ _ _ => ⟨trivial, h0⟩) (fun _ _ _ => trivial)
                (fun _ _ _ => le_rfl))
            (by
              let tE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Δstep (.prod BV256 .nat) := .v0
              rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) tE rfl]
              exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ => trivial)
                (fun _ _ _ => Nat.zero_le _))
            (SessOK.conseq (liftSessReE_pair_sessOK (Ba := w + 2 ^ 20)
                (hmacOneE_sessOK hw64 hw192 hPt hℓ A qc hCrypto chainKeySeed (.fst .v0) rfl (fun _ _ _ => trivial))
                (Qb := fun _ (_ : ℕ) => True) (Bb := 0)
                (by
                  let subE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Δstep .nat :=
                    .sub (.snd .v0) (.nat 1)
                  rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) subE rfl]
                  exact SessOK.ret A WD (fun _ _ _ => ⟨trivial, h1⟩) (fun _ _ _ => trivial)
                    (fun _ _ _ => le_rfl)))
              (fun _ hp => hp) (fun _ _ _ _ => trivial) (by omega)))
          (fun _ hp => hp) (fun _ _ _ _ => trivial) (by omega))
      (by omega))
    (hmacOneE_sessOK hw64 hw192 hPt hℓ A qc hCrypto messageKeySeed (.fst .v0) rfl (fun _ _ _ => trivial))
    (by ring_nf; exact le_rfl)

/-- Polymorphic `SessOK` for `knownSeedBAtomicFastC (withAtomicSmp I) Ls Kc snapsE qBE tE wE`. -/
theorem knownSeedBAtomicFastC_sessOK {ℓ w bW Ls Kc : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6) (hbW : Fits w (400 * bW + 2 ^ 31))
    (hLs : Ls + 1 < 2 ^ 64) (hKc : Kc < 2 ^ 64) {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    (snapsE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (.list (snapT ℓ Pt)))
    (qBE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .bool)
    (tE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .nat)
    (wE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (B 32)) {Bsn Bq Bt Bw : ℕ}
    (hsn : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) snapsE)
      (fun _ snaps => ∀ e ∈ snaps.take Ls, SnapEntryWF e) Bsn)
    (hq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) qBE) (fun _ _ => True) Bq)
    (ht : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) tE) (fun _ _ => True) Bt)
    (hw : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) wE)
      (fun _ w0 => w0.length ≤ bW) Bw) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega)) (knownSeedBAtomicFastC (withAtomicSmp I) Ls Kc snapsE qBE tE wE))
      (fun _ y => ∀ sd, y = some sd → sd.length = 32)
      (Bsn + Bq + Bt + Bw + 200 * bW + Ls * (3 * w + 2 ^ 37) + (Kc + 1) * (w + 2 ^ 20) + 2 ^ 28) := by
  dsimp only [knownSeedBAtomicFastC]
  have hcand := snapCandFastE_sessOK hw64 hw192 hPt hℓ hbW hLs hKc A qc hCrypto snapsE qBE tE wE hsn hq ht hw
  exact (candFinishIterC_sessOK hw64 hw192 hPt hℓ hKc A qc hCrypto _ (Qc := fun _ _ => True)
    (hcand.conseq (fun _ hp => hp) (fun _ _ _ _ _ _ => trivial) le_rfl)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by
      have h27 : (2 ^ 27 : ℕ) = 134217728 := by norm_num
      have h28 : (2 ^ 28 : ℕ) = 268435456 := by norm_num
      rw [h27, h28]; linarith)

private theorem idKeyAtomLitE_pure_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) (ρ : Env Γ) : exprFitsW w (aEnc ℓ Pt)
        (idKeyAtomLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) ik) ρ ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f
        (idKeyAtomLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K_ml) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) ik) ρ ≤ 500000 := by
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  let bs := toU8 ik.publicKey.bytes.toList
  have hbsLen : bs.length = 32 := by
    rcases ik with ⟨⟨v⟩⟩
    simp [bs, toU8]
  have hpbl := sessPureScalar_ok hw64 hw192 qc (.pbytesLit 32 bs) .unit ρ (Ba := 0) ⟨trivial, le_rfl⟩
    (by
      show Fits w (aEnc ℓ Pt (.pbytes 32) bs).length
      rw [aEnc_pbytes_length, hbsLen]
      exact fits_of_lt_2pow64 hw64 (by norm_num))
    (by
      simp only [atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
        Ops.ioW, PB, Ty.io, atomicSig, AtomicSort.io, hbsLen]; norm_num)
    (by simp only [atomicPureOps, AtomicPureOp.cost, hp32, hbsLen]; norm_num)
  have hid := sessPureScalar_ok hw64 hw192 qc .idKeyOfPbytes
    (sOpPure (.pbytesLit 32 bs) .unit) ρ (Ba := 250000) hpbl
    (by
      change Fits w (BitCodec.encode _).length
      rw [encode_identityKey_len]
      exact fits_of_lt_2pow64 hw64 (by norm_num))
    (by
      simp only [sOpPure, eval_sessPureOp, Expr.eval, atomicSessionOps, atomicFig8Ops,
        ReductionDsl.atomicFsOps, Ops.sum, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
        AtomicPureOp.eval, Ops.ioW, PB, IdKey, Ty.io, atomicSig, AtomicSort.io, hbsLen]
      norm_num)
  exact ⟨hid.1, hid.2⟩

private theorem lPubOpt_pure_ok {ℓ w bC : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hℓ : ℓ < 10 ^ 6) (hbC : Fits w (400 * (bC + 8) + 2 ^ 31))
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) {Γ : List (Ty (atomicSig ℓ Pt))}
    (cVE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (wireSaltCtT (ℓ := ℓ) (Pt := Pt)))
    (ρ : Env Γ) (hcV : exprFitsW w (aEnc ℓ Pt) cVE ρ ∧ (cVE.eval ρ).1.1.length ≤ bC ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f cVE ρ = 0) :
    let e : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (.opt (lpubT (ℓ := ℓ) (Pt := Pt))) :=
      eLet cVE (liftFig8Expr (lPubOfExpr ℓ Pt C Dh encPt encT lam .v0))
    exprFitsW w (aEnc ℓ Pt) e ρ ∧
      (∀ lp, e.eval ρ = some lp → lp.2.1.length ≤ bC + 8 ∧ (∀ ad, lp.2.2.2 = some ad → ad.length ≤ bC + 8)) ∧
      exprWork ((spqrSiteD1600 (w := w) (by omega) qc)).f e ρ ≤ 300 * bC + 60000000 := by
  intro e
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  have hp8 : ((8 : ℕ+) : ℕ) = 8 := rfl
  have hbC0 : Fits w (400 * bC + 2 ^ 31) := lt_of_le_of_lt (by omega) hbC
  let cv0 := cVE.eval ρ
  have hserLen : cv0.1.1.length ≤ bC := hcV.2.1
  let ρ1 : Env (wireSaltCtT (ℓ := ℓ) (Pt := Pt) :: Γ) := .cons cv0 ρ
  let ρ2 : Env (wireSaltCtT (ℓ := ℓ) (Pt := Pt) :: wireSaltCtT (ℓ := ℓ) (Pt := Pt) :: Γ) := .cons cv0 ρ1
  let z8 := List.replicate 8 (0#8)
  have hz8Len : z8.length = 8 := List.length_replicate
  have hlit8 := sessPureScalar_ok hw64 hw192 qc (.bytesLit 8 z8) .unit ρ2 (Ba := 0)
    ⟨trivial, le_rfl⟩ (valFitsW_bytes_of_le hw64 8 z8 (by rw [hz8Len]; norm_num))
    (by
      simp only [atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
        Ops.ioW, B, Ty.io, atomicSig, AtomicSort.io, hz8Len]; norm_num)
    (by simp only [atomicPureOps, AtomicPureOp.cost, hp8, hz8Len]; norm_num)
  let appE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
      (wireSaltCtT (ℓ := ℓ) (Pt := Pt) :: wireSaltCtT (ℓ := ℓ) (Pt := Pt) :: Γ) (B 32) :=
    sessPureOp .bytesAppend8 (.pair (.fst (.fst (.var .zero))) (sessPureOp (.bytesLit 8 z8) .unit))
  have happLen : (appE.eval ρ2).length ≤ bC + 8 := by
    dsimp only [appE]
    simp only [eval_sessPureOp, Expr.eval, atomicSessionOps, atomicFig8Ops,
      ReductionDsl.atomicFsOps, Ops.sum, atomicPureOps, AtomicPureOp.eval, ρ2, Env.get]
    rw [List.length_append]
    exact Nat.add_le_add hserLen (List.length_take_le 8 z8)
  have happ := sessPureOp_fits_ok hw64 hw192 qc .bytesAppend8
    (.pair (.fst (.fst (.var .zero))) (sessPureOp (.bytesLit 8 z8) .unit)) ρ2
    (Ba := 250000) (Bio := 2 * (bC / 32) + 15) (bio_fits_of_fits400 hbC0 (by omega))
    ⟨⟨trivial, hlit8.1⟩, (Nat.add_le_add (Nat.zero_le 0) hlit8.2).trans (by norm_num)⟩
    (valFitsW_bytes_of_fits hbC0 32 _ (by
      dsimp only [AtomicPureOp.eval]
      simp only [eval_sessPureOp, Expr.eval, atomicSessionOps, atomicFig8Ops,
        ReductionDsl.atomicFsOps, Ops.sum, atomicPureOps, AtomicPureOp.eval, ρ2, Env.get]
      rw [List.length_append]
      exact (Nat.add_le_add hserLen (List.length_take_le 8 z8)).trans (by omega)))
    (by
      change (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B 8)).io (cv0.1.1, z8) +
        (B (ℓ := ℓ) (Pt := Pt) 32).io (cv0.1.1 ++ z8.take 8) ≤ 2 * (bC / 32) + 15
      have houtL : (cv0.1.1 ++ z8.take 8).length ≤ bC + 8 := by
        rw [List.length_append]
        exact Nat.add_le_add hserLen (List.length_take_le 8 z8)
      rw [ty_io_prod, ty_io_bytes, ty_io_bytes, ty_io_bytes, hz8Len]
      have hserLen' : (cv0.1.1 : Bytes).length ≤ bC := hserLen
      omega)
  have hcostApp : (atomicPureOps ℓ Pt).cost .bytesAppend8 = 2 := rfl
  have happWk : exprWork WD.f appE ρ2 ≤ 100 * bC + 300000 := happ.2.trans (by rw [hcostApp]; omega)
  have hsmp := sessPureOp_signalMsgParse_ok hw64 hw192 hℓ (bW := bC + 8) hbC qc
    appE ρ2 (Ba := 100 * bC + 300000) ⟨happ.1, happLen, happWk⟩
  let smpE := sessPureOp .signalMsgParse appE
  let someBodyE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
      (signalParsedT (ℓ := ℓ) (Pt := Pt) :: wireSaltCtT (ℓ := ℓ) (Pt := Pt) ::
        wireSaltCtT (ℓ := ℓ) (Pt := Pt) :: Γ) (.opt (lpubT (ℓ := ℓ) (Pt := Pt))) :=
    .some (.pair (.snd (.snd (.snd (.fst (.var .zero))))) (.pair (.fst (.snd (.snd (.var .zero))))
        (.pair (.snd (.var (.succ .zero))) (.snd (.snd (.snd (.var .zero)))))))
  have hletFit : ∀ {α β : Ty (atomicSig ℓ Pt)}
      (ex : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ α)
      (bx : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) (α :: α :: Γ) β),
      exprFitsW w (aEnc ℓ Pt) (.letE ex (.letE (.var .zero) bx)) ρ =
        (exprFitsW w (aEnc ℓ Pt) ex ρ ∧
          (True ∧ exprFitsW w (aEnc ℓ Pt) bx (.cons (ex.eval ρ) (.cons (ex.eval ρ) ρ)))) :=
    fun _ _ => rfl
  have hletEv : ∀ {α β : Ty (atomicSig ℓ Pt)}
      (ex : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ α)
      (bx : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) (α :: α :: Γ) β),
      (Expr.letE ex (.letE (.var .zero) bx)).eval ρ = bx.eval (.cons (ex.eval ρ) (.cons (ex.eval ρ) ρ)) :=
    fun _ _ => rfl
  have hletWk : ∀ {α β : Ty (atomicSig ℓ Pt)}
      (ex : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ α)
      (bx : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) (α :: α :: Γ) β),
      exprWork WD.f (.letE ex (.letE (.var .zero) bx)) ρ =
        exprWork WD.f ex ρ + (0 + exprWork WD.f bx (.cons (ex.eval ρ) (.cons (ex.eval ρ) ρ))) :=
    fun _ _ => rfl
  have heDef : e = .letE cVE (.letE (.var .zero) (.caseOpt smpE .none someBodyE)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [heDef, hletFit]
    exact ⟨hcV.1, trivial, exprFitsW_caseOpt hsmp.1 (fun _ => trivial)
      (fun _ _ => ⟨trivial, trivial, trivial, trivial⟩)⟩
  · intro lp hlp
    have hcaseEq : ∀ {S : Sig} {O : Ops S} {Δ : List (Ty S)} {α β : Ty S}
        (ex : Expr O Δ (.opt α)) (nx : Expr O Δ β) (sx : Expr O (α :: Δ) β) (ρx : Env Δ),
        (Expr.caseOpt ex nx sx).eval ρx =
          match ex.eval ρx with | none => nx.eval ρx | some v => sx.eval (.cons v ρx) :=
      fun _ _ _ _ => rfl
    rw [heDef, hletEv, hcaseEq] at hlp
    have hρ2Def : Env.cons (cVE.eval ρ) (Env.cons (cVE.eval ρ) ρ) = ρ2 := rfl
    rw [hρ2Def] at hlp
    cases hspEq : smpE.eval ρ2 with
    | none =>
        rw [hspEq] at hlp; cases hlp
    | some sp =>
        rw [hspEq] at hlp
        dsimp only [someBodyE, Expr.eval, Env.get] at hlp
        injection hlp with hlp'; subst hlp'
        obtain ⟨_, hpq, had⟩ := hsmp.2.1 sp hspEq
        exact ⟨hpq, had⟩
  · rw [heDef, hletWk, hcV.2.2]
    have hρ2Def : Env.cons (cVE.eval ρ) (Env.cons (cVE.eval ρ) ρ) = ρ2 := rfl
    rw [hρ2Def]
    exact (Nat.zero_add _).le.trans
      ((Nat.zero_add _).le.trans ((exprWork_caseOpt_le (B := 0) (n := .none) hsmp.2.2 (fun _ => le_rfl)
          (fun _ _ => le_rfl)).trans (by omega)))

/-- Polymorphic `SessOK` for `kDecryptAtomicPE P idA idB B_cap qBE wE c'E seedE` (`B_cap < 2 ^ 64`,
`Fits w (400 * bW + 2 ^ 31)`, `Fits w (400 * (bC + 8) + 2 ^ 31)`). -/
theorem kDecryptAtomicPE_sessOK {ℓ w bW bC : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hbW : Fits w (400 * bW + 2 ^ 31)) (hbC : Fits w (400 * (bC + 8) + 2 ^ 31))
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    (Ppar : Params Bytes (BitVec 512)) (idA idB : IdentityKey) (B_cap : ℕ) (hBcap : B_cap < 2 ^ 64)
    (haddrAB : ∀ bs, Ppar.addrAB = some bs → bs.length ≤ 36)
    (haddrBA : ∀ bs, Ppar.addrBA = some bs → bs.length ≤ 36) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (qBE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .bool)
    (wE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (B 32))
    (c'E : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (seedE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (B 32)) {Bq Bw Bc' Bsd : ℕ}
    (hq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) qBE) (fun _ _ => True) Bq)
    (hw : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) wE)
      (fun _ w0 => w0.length ≤ bW) Bw)
    (hc' : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) c'E)
      (fun _ c' => c'.2.2.1.1.length ≤ bC) Bc')
    (hsd : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) seedE)
      (fun _ sd => sd.length ≤ 64) Bsd) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (kDecryptAtomicPE Ppar idA idB B_cap qBE wE c'E seedE))
      (fun _ y => ∀ out, y = some out → out.1 ≤ B_cap ∧ out.2.1 ≤ B_cap ∧ out.2.2.1.2.1.length ≤ bC + 8 ∧
          (∀ ad, out.2.2.1.2.2.2 = some ad → ad.length ≤ bC + 8))
      (Bq + Bw + Bc' + Bsd + 2000 * bW + 300 * bC + 3 * w + 2 ^ 35) := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  have hBcapFit : Fits w B_cap := fits_of_lt_2pow64 hw64 hBcap
  have hinp := liftSessReE_pair_sessOK hq (liftSessReE_pair_sessOK hw (liftSessReE_pair_sessOK hc' hsd))
  dsimp only [kDecryptAtomicPE, eLet]
  refine SessOK.conseq (liftSessReE_letE_sessOK hinp (Bb := 2000 * bW + 300 * bC + 3 * w + 2 ^ 35) ?_)
    (fun _ hp => hp) (fun _ _ _ h => h) (by omega)
  let t0 := Ty.prod .bool (.prod (B 32) (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (B 32)))
  let P1 : Env (t0 :: Γ) → Prop := fun ρ1 =>
    P (envTl ρ1) ∧ True ∧ (envHd ρ1).2.1.length ≤ bW ∧
      (envHd ρ1).2.2.1.2.2.1.1.length ≤ bC ∧ (envHd ρ1).2.2.2.length ≤ 64
  let lPubOptE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) (t0 :: Γ)
      (.opt (lpubT (ℓ := ℓ) (Pt := Pt))) :=
    eLet (.snd (.snd (.fst (.snd (.snd .v0))))) (liftFig8Expr (lPubOfExpr ℓ Pt C Dh encPt encT lam .v0))
  have hlPub : SessOK w (aEnc ℓ Pt) A WD P1 ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) lPubOptE)
      (fun _ y => ∀ lp, y = some lp → lp.2.1.length ≤ bC + 8 ∧ (∀ ad, lp.2.2.2 = some ad → ad.length ≤ bC + 8))
      (300 * bC + 60000000) := by
    have hqLp : qFree ((sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam)) lPubOptE = true := rfl
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) lPubOptE hqLp]
    exact SessOK.ret A WD
      (fun ρ1 hp1 _ => by
        rcases ρ1 with (_ | ⟨inp0, ρ0⟩)
        exact (lPubOpt_pure_ok hw64 hw192 hℓ hbC qc (.snd (.snd (.fst (.snd (.snd .v0)))))
          (.cons inp0 ρ0) ⟨trivial, hp1.2.2.2.1, rfl⟩).1)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with (_ | ⟨inp0, ρ0⟩)
        exact (lPubOpt_pure_ok hw64 hw192 hℓ hbC qc (.snd (.snd (.fst (.snd (.snd .v0)))))
          (.cons inp0 ρ0) ⟨trivial, hp1.2.2.2.1, rfl⟩).2.1)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with (_ | ⟨inp0, ρ0⟩)
        exact (lPubOpt_pure_ok hw64 hw192 hℓ hbC qc (.snd (.snd (.fst (.snd (.snd .v0)))))
          (.cons inp0 ρ0) ⟨trivial, hp1.2.2.2.1, rfl⟩).2.2)
  have hkDec : SessOK w (aEnc ℓ Pt) A WD P1
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (.caseOpt (sOpPure .signalMsgParse (.fst (.snd .v0))) .none
          (eLet (sOpSym .deriveMsgKeys (.pair (sOpPure .bytesToBv256 (.snd (.snd (.snd .v1))))
                (.pair (sOpPure (.u32Lit 0#32) .unit) (.some (.snd (.snd (.snd (.fst (.snd (.snd .v1))))))))))
            (.ite (.not (sOpSym .signalMsgVerifyMac (.pair (.fst (.snd .v2))
                  (.pair (.ite (.fst .v2) (optBytesLitE Ppar.addrAB) (optBytesLitE Ppar.addrBA))
                    (.pair (.ite (.fst .v2) (idKeyAtomLitE idA) (idKeyAtomLitE idB))
                      (.pair (.ite (.fst .v2) (idKeyAtomLitE idB) (idKeyAtomLitE idA)) (.fst (.snd .v0))))))))
              .none
              (sOpSym .aes256CbcDec (.pair (.fst .v0) (.pair (.fst (.snd (.snd .v0))) (.fst (.snd .v1)))))))))
      (fun _ (_ : Option (Plain ℓ)) => True)
      (2000 * bW + 3 * w + 2 ^ 34 + 2 ^ 27) := by
    refine SessOK.conseq
      (liftSessReE_caseOpt_sessOK (Q := fun _ (_ : Option (Plain ℓ)) => True)
        (Qa := fun _ (sp : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote) => sp.2.1.length ≤ bW)
        (Be := 200 * bW + 52000000)
        (by
          rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega)
            (sOpPure .signalMsgParse (.fst (.snd .v0))) rfl]
          exact SessOK.ret A WD
            (fun ρ1 hp1 _ => by
              rcases ρ1 with (_ | ⟨inp0, ρ0⟩)
              exact (sessPureOp_signalMsgParse_ok hw64 hw192 hℓ hbW qc (.fst (.snd .v0)) (.cons inp0 ρ0) (Ba := 0)
                ⟨trivial, hp1.2.2.1, le_rfl⟩).1)
            (fun ρ1 hp1 _ sp hsp => by
              rcases ρ1 with (_ | ⟨inp0, ρ0⟩)
              exact ((sessPureOp_signalMsgParse_ok hw64 hw192 hℓ hbW qc (.fst (.snd .v0)) (.cons inp0 ρ0) (Ba := 0)
                ⟨trivial, hp1.2.2.1, le_rfl⟩).2.1 sp hsp).1)
            (fun ρ1 hp1 _ => by
              rcases ρ1 with (_ | ⟨inp0, ρ0⟩)
              have hs : exprWork WD.f (sOpPure .signalMsgParse (.fst (.snd .v0))) (.cons inp0 ρ0) ≤ _ :=
                (sessPureOp_signalMsgParse_ok hw64 hw192 hℓ hbW qc (.fst (.snd .v0)) (.cons inp0 ρ0) (Ba := 0)
                  ⟨trivial, hp1.2.2.1, le_rfl⟩).2.2
              exact hs.trans (by omega)))
        (Bbody := 1800 * bW + 3 * w + 2 ^ 34 + 20000000)
        (by
          rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) .none rfl]
          exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ => trivial)
            (fun _ _ _ => Nat.zero_le _))
        ?_)
      (fun _ hp => hp) (fun _ _ _ _ => trivial) (by omega)
    dsimp only [eLet, sOpSym]
    refine SessOK.conseq
      (liftSessReE_letE_sessOK (Qe := fun _ (_ : (AtomicSymOp.deriveMsgKeys.cod ℓ Pt).denote) => True)
        (Qb := fun _ (_ : Option (Plain ℓ)) => True)
        (Be := w + 1500000)
        (SessOK.conseq (liftSessReE_symOp_crypto_sessOK hw64 hPt hℓ A qc hCrypto .deriveMsgKeys
            ((1, 256), ((1, 32), (1, 256))) (Ba := 500000)
            (by
              let dmArg : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
                  (signalParsedT (ℓ := ℓ) (Pt := Pt) :: t0 :: Γ)
                  (AtomicSymOp.deriveMsgKeys.dom ℓ Pt) :=
                Expr.pair (sOpPure .bytesToBv256 (.snd (.snd (.snd .v1))))
                  (.pair (sOpPure (.u32Lit 0#32) .unit) (.some (.snd (.snd (.snd (.fst (.snd (.snd .v1))))))))
              rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) dmArg rfl]
              exact SessOK.ret A WD
                (fun ρ2 hp2 _ => by
                  rcases ρ2 with (_ | ⟨sp0, _ | ⟨inp0, ρ0⟩⟩)
                  have hsdLen : inp0.2.2.2.length ≤ 64 := hp2.1.2.2.2.2
                  have hbv := sessPureScalar_ok hw64 hw192 qc .bytesToBv256
                    (.snd (.snd (.snd .v1))) (.cons sp0 (.cons inp0 ρ0))
                    (Ba := 0) ⟨trivial, le_rfl⟩ (valFitsW_bv256 hw64 _)
                    (by
                      change (B (ℓ := ℓ) (Pt := Pt) 32).io inp0.2.2.2 + (BV256 (ℓ := ℓ) (Pt := Pt)).io _ ≤ 50
                      rw [ty_io_bytes, ty_io_bv256]; omega)
                  have hu32 := sessPureScalar_ok hw64 hw192 qc (.u32Lit 0#32) .unit
                    (.cons sp0 (.cons inp0 ρ0)) (Ba := 0)
                    ⟨trivial, le_rfl⟩ (valFitsW_bv32 hw64 _)
                  exact ⟨hbv.1, hu32.1, trivial⟩)
                (fun _ _ _ =>
                  ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩,
                   ⟨le_rfl, by change (BitCodec.encode _).length ≤ 32; rw [encode_bv_length]⟩,
                   ⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩⟩)
                (fun ρ2 hp2 _ => by
                  rcases ρ2 with (_ | ⟨sp0, _ | ⟨inp0, ρ0⟩⟩)
                  have hsdLen : inp0.2.2.2.length ≤ 64 := hp2.1.2.2.2.2
                  have hbv : exprWork WD.f (sOpPure .bytesToBv256 (.snd (.snd (.snd .v1))))
                      (.cons sp0 (.cons inp0 ρ0)) ≤ 250000 :=
                    (sessPureScalar_ok hw64 hw192 qc .bytesToBv256
                      (.snd (.snd (.snd .v1))) (.cons sp0 (.cons inp0 ρ0))
                      (Ba := 0) ⟨trivial, le_rfl⟩ (valFitsW_bv256 hw64 _)
                      (by
                        change (B (ℓ := ℓ) (Pt := Pt) 32).io inp0.2.2.2 + (BV256 (ℓ := ℓ) (Pt := Pt)).io _ ≤ 50
                        rw [ty_io_bytes, ty_io_bv256]; omega)).2
                  have hu32 : exprWork WD.f (sOpPure (.u32Lit 0#32) .unit) (.cons sp0 (.cons inp0 ρ0)) ≤ 250000 :=
                    (sessPureScalar_ok hw64 hw192 qc (.u32Lit 0#32) .unit (.cons sp0 (.cons inp0 ρ0)) (Ba := 0)
                      ⟨trivial, le_rfl⟩ (valFitsW_bv32 hw64 _)).2
                  change exprWork WD.f (sOpPure .bytesToBv256 (.snd (.snd (.snd .v1)))) _ +
                    (exprWork WD.f (sOpPure (.u32Lit 0#32) .unit) _ + 0) ≤ 500000
                  omega)))
          (fun _ hp => hp) (fun _ _ _ _ => trivial)
          (by
            have hdom : tyDomBits (AtomicSymOp.deriveMsgKeys.dom ℓ Pt) ((1, 256), ((1, 32), (1, 256))) = 545 := by
              change 256 + (32 + (1 + 256)) = 545; norm_num
            have hcap : sessOpAnsCap ℓ (.sym .deriveMsgKeys) = 1024 := rfl
            dsimp only
            rw [hdom, hcap]; omega))
        (Bb := 1800 * bW + 2 * w + 2 ^ 34 + 18000000) ?_)
      (fun _ hp => hp) (fun _ _ _ _ => trivial) (by omega)
    -- Verify MAC `.ite`
    refine SessOK.conseq
      (liftSessReE_ite_sessOK (Bc := 900 * bW + w + 3000000) (Bbody := 900 * bW + w + 2 ^ 34 + 15000000)
        (liftSessReE_not_sessOK (SessOK.conseq
            (liftSessReE_symOp_crypto_sessOK hw64 hPt hℓ A qc hCrypto .signalMsgVerifyMac
              ((bW / 32 + 1, 9 * bW + 1), ((2, 330), ((2, 256), ((2, 256), (1, 256)))))
              (Ba := 1500000)
              (by
                let Γ3 : List (Ty (atomicSig ℓ Pt)) :=
                  AtomicSymOp.deriveMsgKeys.cod ℓ Pt :: signalParsedT (ℓ := ℓ) (Pt := Pt) :: t0 :: Γ
                let vmArg : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
                    Γ3 (AtomicSymOp.signalMsgVerifyMac.dom ℓ Pt) :=
                  Expr.pair (.fst (.snd .v2))
                  (.pair (.ite (.fst .v2) (optBytesLitE Ppar.addrAB) (optBytesLitE Ppar.addrBA))
                    (.pair (.ite (.fst .v2) (idKeyAtomLitE idA) (idKeyAtomLitE idB))
                      (.pair (.ite (.fst .v2) (idKeyAtomLitE idB) (idKeyAtomLitE idA)) (.fst (.snd .v0)))))
                have hqVm : qFree ((sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam)) vmArg = true := by
                  dsimp only [vmArg]
                  cases Ppar.addrAB <;> cases Ppar.addrBA <;> rfl
                change SessOK w (aEnc ℓ Pt) A WD _
                  ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) vmArg) _ _
                rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) vmArg hqVm]
                have hoptAddr : ∀ (o : Option Bytes), (∀ bs, o = some bs → bs.length ≤ 36) → ∀ ρ3 : Env Γ3,
                      let oE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
                          Γ3 (.opt (B 32)) := optBytesLitE o
                      exprFitsW w (aEnc ℓ Pt) oE ρ3 ∧
                      Sat (aEnc ℓ Pt) (.opt (B 32)) (2, 330) (oE.eval ρ3) ∧
                      exprWork WD.f oE ρ3 ≤ 250000 := by
                  intro o ho ρ3
                  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
                  cases ho' : o with
                  | none => exact ⟨trivial, trivial, Nat.zero_le _⟩
                  | some bs =>
                      have hbs := ho bs ho'
                      have hlit := sessPureScalar_ok hw64 hw192 qc (.bytesLit 32 bs) .unit ρ3
                        (Ba := 0) ⟨trivial, le_rfl⟩
                        (valFitsW_bytes_of_le hw64 32 bs (hbs.trans (by norm_num)))
                        (by
                          simp only [atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
                            AtomicPureOp.eval, Ops.ioW, B, Ty.io, atomicSig, AtomicSort.io]
                          change 1 + ((bs.length + 31) / 32 + 1) ≤ 50; omega)
                        (by simp only [atomicPureOps, AtomicPureOp.cost, hp32]; omega)
                      refine ⟨hlit.1, ?_, hlit.2⟩
                      dsimp only [optBytesLitE, sOpPure]
                      simp only [eval_sessPureOp, Expr.eval, atomicSessionOps, atomicFig8Ops,
                        ReductionDsl.atomicFsOps, Ops.sum, atomicPureOps, AtomicPureOp.eval]
                      exact ⟨by show (bs.length + 32 - 1) / 32 ≤ 2; omega,
                        by show (aEnc ℓ Pt (.bytes 32) bs).length ≤ 330; rw [aEnc_bytes_length]; omega⟩
                exact SessOK.ret A WD
                  (fun ρ3 _ _ =>
                    ⟨trivial, exprFitsW_ite trivial (fun _ => (hoptAddr _ haddrAB ρ3).1)
                       (fun _ => (hoptAddr _ haddrBA ρ3).1),
                     exprFitsW_ite trivial (fun _ => (idKeyAtomLitE_pure_ok hw64 hw192 qc idA ρ3).1)
                       (fun _ => (idKeyAtomLitE_pure_ok hw64 hw192 qc idB ρ3).1),
                     exprFitsW_ite trivial (fun _ => (idKeyAtomLitE_pure_ok hw64 hw192 qc idB ρ3).1)
                       (fun _ => (idKeyAtomLitE_pure_ok hw64 hw192 qc idA ρ3).1),
                     trivial⟩)
                  (fun ρ3 hp3 _ => by
                    dsimp only [Γ3] at ρ3
                    rcases ρ3 with (_ | ⟨dm0, _ | ⟨sp0, _ | ⟨inp0, ρ0⟩⟩⟩)
                    let ρ3' := Env.cons dm0 (.cons sp0 (.cons inp0 ρ0))
                    have hw0Len : inp0.2.1.length ≤ bW := hp3.1.1.2.2.1
                    exact
                      ⟨⟨by show (inp0.2.1.length + 32 - 1) / 32 ≤ bW / 32 + 1; omega,
                        by show (aEnc ℓ Pt (.bytes 32) inp0.2.1).length ≤ 9 * bW + 1
                           rw [aEnc_bytes_length]; omega⟩,
                       expr_ite_eval_cases (t := .opt (B (ℓ := ℓ) (Pt := Pt) 32)) (.fst .v2) _ _ ρ3'
                         (Sat (aEnc ℓ Pt) (.opt (B 32)) (2, 330))
                         (fun _ => (hoptAddr _ haddrAB ρ3').2.1)
                         (fun _ => (hoptAddr _ haddrBA ρ3').2.1),
                       ⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_identityKey_len]⟩,
                       ⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_identityKey_len]⟩,
                       ⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩⟩)
                  (fun ρ3 _ _ => by
                    have hidA : exprWork WD.f (idKeyAtomLitE idA) ρ3 ≤ 500000 :=
                      (idKeyAtomLitE_pure_ok hw64 hw192 qc idA ρ3).2
                    have hidB : exprWork WD.f (idKeyAtomLitE idB) ρ3 ≤ 500000 :=
                      (idKeyAtomLitE_pure_ok hw64 hw192 qc idB ρ3).2
                    have h1 := exprWork_ite_le (B := 250000) (c := .fst .v2) (Nat.zero_le 0)
                      (hoptAddr _ haddrAB ρ3).2.2 (hoptAddr _ haddrBA ρ3).2.2
                    have h2 := exprWork_ite_le (B := 500000) (c := .fst .v2) (Nat.zero_le 0) hidA hidB
                    have h3 := exprWork_ite_le (B := 500000) (c := .fst .v2) (Nat.zero_le 0) hidB hidA
                    exact (Nat.add_le_add (Nat.zero_le 0) (Nat.add_le_add h1
                        (Nat.add_le_add h2 (Nat.add_le_add h3 (Nat.zero_le 0))))).trans
                      (by norm_num))))
            (fun _ hp => hp) (fun _ _ _ _ => trivial)
            (by
              have hdom : tyDomBits (AtomicSymOp.signalMsgVerifyMac.dom ℓ Pt)
                  ((bW / 32 + 1, 9 * bW + 1), ((2, 330), ((2, 256), ((2, 256), (1, 256))))) =
                  (9 * bW + 1) + (331 + (256 + (256 + 256))) := rfl
              have hcap : sessOpAnsCap ℓ (.sym .signalMsgVerifyMac) = 1024 := rfl
              dsimp only
              rw [hdom, hcap]; omega)))
        (by
          rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) .none rfl]
          exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ => trivial)
            (fun _ _ _ => Nat.zero_le _))
        (SessOK.conseq (liftSessReE_symOp_crypto_sessOK hw64 hPt hℓ A qc hCrypto .aes256CbcDec
            ((1, 256), ((1, 128), (bW / 32 + 1, 9 * bW + 1))) (Ba := 0)
            (by
              rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega)
                (.pair (.fst .v0) (.pair (.fst (.snd (.snd .v0))) (.fst (.snd .v1)))) rfl]
              exact SessOK.ret A WD (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
                (fun ρ3 hp3 _ => by
                  rcases ρ3 with (_ | ⟨dm0, _ | ⟨sp0, _ | ⟨inp0, ρ0⟩⟩⟩)
                  have hctLen : sp0.2.1.length ≤ bW := hp3.1.2
                  exact
                    ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]⟩,
                     ⟨le_rfl, by change (BitCodec.encode _).length ≤ 128; rw [encode_bv_length]⟩,
                     ⟨by show (sp0.2.1.length + 32 - 1) / 32 ≤ bW / 32 + 1; omega,
                      by show (aEnc ℓ Pt (.bytes 32) sp0.2.1).length ≤ 9 * bW + 1
                         rw [aEnc_bytes_length]; omega⟩⟩)
                (fun _ _ _ => le_rfl)))
          (fun _ hp => hp) (fun _ _ _ _ => trivial)
          (by
            have hdom : tyDomBits (AtomicSymOp.aes256CbcDec.dom ℓ Pt)
                ((1, 256), ((1, 128), (bW / 32 + 1, 9 * bW + 1))) = 256 + (128 + (9 * bW + 1)) := rfl
            have hcap : sessOpAnsCap ℓ (.sym .aes256CbcDec) = 18 * ℓ + 2 ^ 14 := rfl
            have hcapBnd : 632 * (18 * ℓ + 2 ^ 14) ≤ 11400000000 :=
              (Nat.mul_le_mul_left 632
                (Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.le_of_lt hℓ)) (2 ^ 14))).trans
                (by norm_num)
            dsimp only
            rw [hdom, hcap]
            have hc34 : (2 ^ 34 : ℕ) = 17179869184 := by norm_num
            linarith)))
      (fun _ hp => hp) (fun _ _ _ _ => trivial)
      (by
        have h34 : (2 ^ 34 : ℕ) = 17179869184 := by norm_num
        linarith)
  refine SessOK.conseq (liftSessReE_letE_sessOK (liftSessReE_pair_sessOK hlPub hkDec) (Bb := 0) ?_)
    (fun _ hp => hp) (fun _ _ _ h => h) (by
      have : (2 ^ 27 : ℕ) = 134217728 := by norm_num
      have : (2 ^ 34 : ℕ) = 17179869184 := by norm_num
      have : (2 ^ 35 : ℕ) = 34359738368 := by norm_num
      linarith)
  let finE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
      (.prod (.opt lpubT) (.opt PlainT) :: t0 :: Γ) (.opt (kDecOutT ℓ Pt)) :=
    Expr.caseOpt (.fst .v0) .none
      (.caseOpt (.snd .v1) .none (.some (.pair (minN (.fst (.fst (.fst (.snd (.snd .v3))))) (.nat B_cap))
          (.pair (minN (.fst (.snd (.fst (.snd (.snd .v3))))) (.nat B_cap)) (.pair .v1 .v0)))))
  rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) finE rfl]
  exact SessOK.ret A WD
    (fun ρ2 _ _ =>
      exprFitsW_caseOpt trivial (fun _ => trivial) fun lp _ =>
        exprFitsW_caseOpt trivial (fun _ => trivial) fun pt _ =>
          ⟨⟨⟨trivial, hBcapFit⟩, exprFitsW_ite ⟨trivial, trivial⟩ (fun _ => trivial) (fun _ => trivial)⟩,
           ⟨⟨trivial, hBcapFit⟩, exprFitsW_ite ⟨trivial, trivial⟩ (fun _ => trivial) (fun _ => trivial)⟩,
           trivial, trivial⟩)
    (fun ρ2 hp2 _ out hout => by
      rcases ρ2 with (_ | ⟨⟨lpOpt, ptOpt⟩, _ | ⟨⟨qb0, w0, c0, sd0⟩, ρ0⟩⟩)
      cases lpOpt with
      | none =>
          dsimp only [finE, Expr.v0, Expr.eval, Env.get] at hout
          cases hout
      | some lp =>
          cases ptOpt with
          | none =>
              dsimp only [finE, Expr.v0, Expr.v1, Expr.eval, Env.get] at hout
              cases hout
          | some pt =>
              have hlpOk := hp2.2.1 lp rfl
              simp only [finE, Expr.v0, Expr.v1, Expr.v3, Expr.eval, Env.get, minN_eval] at hout
              injection hout with hout'; subst hout'
              exact ⟨Nat.min_le_right _ _, Nat.min_le_right _ _, hlpOk.1, hlpOk.2⟩)
    (fun ρ2 _ _ => Nat.le_of_eq (exprWork_of_exprNoOp WD.f finE rfl ρ2))

/-- Polymorphic `SessOK` for `kDecryptAtomicE idA idB B_cap qBE wE c'E seedE`. -/
theorem kDecryptAtomicE_sessOK {ℓ w bW bC : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hbW : Fits w (400 * bW + 2 ^ 31)) (hbC : Fits w (400 * (bC + 8) + 2 ^ 31))
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc)
    (idA idB : IdentityKey) (B_cap : ℕ) (hBcap : B_cap < 2 ^ 64) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (qBE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .bool)
    (wE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (B 32))
    (c'E : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (seedE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (B 32)) {Bq Bw Bc' Bsd : ℕ}
    (hq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) qBE) (fun _ _ => True) Bq)
    (hw : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) wE)
      (fun _ w0 => w0.length ≤ bW) Bw)
    (hc' : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) c'E)
      (fun _ c' => c'.2.2.1.1.length ≤ bC) Bc')
    (hsd : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) seedE)
      (fun _ sd => sd.length ≤ 64) Bsd) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) (kDecryptAtomicE idA idB B_cap qBE wE c'E seedE))
      (fun _ y => ∀ out, y = some out → out.1 ≤ B_cap ∧ out.2.1 ≤ B_cap ∧ out.2.2.1.2.1.length ≤ bC + 8 ∧
          (∀ ad, out.2.2.1.2.2.2 = some ad → ad.length ≤ bC + 8))
      (Bq + Bw + Bc' + Bsd + 2000 * bW + 300 * bC + 3 * w + 2 ^ 35) :=
  kDecryptAtomicPE_sessOK hw64 hw192 hPt hℓ hbW hbC A qc hCrypto
    (paramsV1 C K_ml idA idB) idA idB B_cap hBcap (serializedPartyAddresses_len_le_36 .A .B)
    (serializedPartyAddresses_len_le_36 .B .A) qBE wE c'E seedE hq hw hc' hsd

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
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))) (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (hCrypto : CryptoQuerySuite C K_ml Dh encPt encT decT lam I w (by omega) A qc) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (snapsE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (.list (snapT ℓ Pt)))
    (qBE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .bool)
    (tE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ .nat)
    (wE : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (B 32))
    (c'E : Expr ((atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    {Bsn Bq Bt Bw Bc' : ℕ} (hsn : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) snapsE)
      (fun _ snaps => ∀ e ∈ snaps.take Ls, SnapEntryWF e) Bsn)
    (hq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) qBE) (fun _ _ => True) Bq)
    (ht : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) tE) (fun _ _ => True) Bt)
    (hw : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) wE)
      (fun _ w0 => w0.length ≤ bW) Bw)
    (hc' : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega)) c'E)
      (fun _ c' => c'.2.2.1.1.length ≤ bC) Bc') :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      ((liftSessReC C K_ml Dh encPt encT decT lam I (by omega))
        (knownSeedDecryptAtomicFastC idA idB Ls Kc B_cap (withAtomicSmp I) snapsE qBE tE wE c'E))
      (fun _ y => ∀ decOpt out, y = some decOpt → decOpt = some out →
        out.1 ≤ B_cap ∧ out.2.1 ≤ B_cap ∧ out.2.2.1.2.1.length ≤ bC + 8 ∧
          (∀ ad, out.2.2.1.2.2.2 = some ad → ad.length ≤ bC + 8))
      (Bsn + Bq + Bt + Bw + Bc' + 2200 * bW + 300 * bC +
        Ls * (3 * w + 2 ^ 37) + (Kc + 1) * (w + 2 ^ 20) + 3 * w + 2 ^ 37) := by
  let WD := (spqrSiteD1600 (w := w) (by omega) qc)
  have hinp := liftSessReE_pair_sessOK hsn
    (liftSessReE_pair_sessOK hq (liftSessReE_pair_sessOK ht (liftSessReE_pair_sessOK hw hc')))
  dsimp only [knownSeedDecryptAtomicFastC]
  refine liftSessReC_bind_sessOK (by omega) hinp ?_
    (B₂ := 2200 * bW + 300 * bC + Ls * (3 * w + 2 ^ 37) + (Kc + 1) * (w + 2 ^ 20) + 3 * w + 2 ^ 37)
    (by linarith)
  refine liftSessReC_bind_sessOK (by omega)
    (knownSeedBAtomicFastC_sessOK hw64 hw192 hPt hℓ hbW hLs hKc A qc hCrypto
      (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0))))
      (Bsn := 0) (Bq := 0) (Bt := 0) (Bw := 0)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) (.fst .v0) rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial)
          (fun ρ1 hp1 _ => by rcases ρ1 with (_ | ⟨p0, _⟩); exact hp1.2.1)
          (fun _ _ _ => le_rfl))
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) (.fst (.snd .v0)) rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ => trivial)
          (fun _ _ _ => le_rfl))
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) (.fst (.snd (.snd .v0))) rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ => trivial)
          (fun _ _ _ => le_rfl))
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) (.fst (.snd (.snd (.snd .v0)))) rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial)
          (fun ρ1 hp1 _ => by rcases ρ1 with (_ | ⟨p0, _⟩); exact hp1.2.2.2.2.1)
          (fun _ _ _ => le_rfl)))
    (B₂ := 2000 * bW + 300 * bC + 3 * w + 2 ^ 35)
    ?_
    (by
      have h28 : (2 ^ 28 : ℕ) = 268435456 := by norm_num
      have h35 : (2 ^ 35 : ℕ) = 34359738368 := by norm_num
      have h37 : (2 ^ 37 : ℕ) = 137438953472 := by norm_num
      rw [h28, h35, h37]; linarith)
  change SessOK w (aEnc ℓ Pt) A WD _
    ((liftSessReE C K_ml Dh encPt encT decT lam I (by omega))
      (.caseOpt .v0 .none (.some (kDecryptAtomicE idA idB B_cap (.fst (.snd .v2)) (.fst (.snd (.snd (.snd .v2))))
        (.snd (.snd (.snd (.snd .v2)))) .v0)))) _ _
  refine SessOK.conseq
    (liftSessReE_caseOpt_sessOK (Qa := fun _ (sd : Bytes) => sd.length ≤ 64) (Be := 0)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) .v0 rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial)
          (fun ρ2 hp2 _ sd hsd => by
            rcases ρ2 with (_ | ⟨sdOpt, _⟩)
            have h32 := hp2.2 sd hsd
            omega)
          (fun _ _ _ => le_rfl))
      (Bbody := 2000 * bW + 300 * bC + 3 * w + 2 ^ 35)
      (by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) .none rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ _ _ h => nomatch h)
          (fun _ _ _ => Nat.zero_le _))
      (SessOK.conseq (liftSessReE_some_sessOK
          (kDecryptAtomicE_sessOK hw64 hw192 hPt hℓ hbW hbC A qc hCrypto idA idB B_cap hBcap
            (.fst (.snd .v2)) (.fst (.snd (.snd (.snd .v2))))
            (.snd (.snd (.snd (.snd .v2)))) .v0
            (Bq := 0) (Bw := 0) (Bc' := 0) (Bsd := 0)
            (by
              rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) (.fst (.snd .v2)) rfl]
              exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ => trivial)
                (fun _ _ _ => le_rfl))
            (by
              rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega)
                (.fst (.snd (.snd (.snd .v2)))) rfl]
              exact SessOK.ret A WD (fun _ _ _ => trivial)
                (fun ρ3 hp3 _ => by
                  rcases ρ3 with (_ | ⟨_, _ | ⟨_, _ | ⟨p0, _⟩⟩⟩)
                  exact hp3.1.1.2.2.2.2.1)
                (fun _ _ _ => le_rfl))
            (by
              rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega)
                (.snd (.snd (.snd (.snd .v2)))) rfl]
              exact SessOK.ret A WD (fun _ _ _ => trivial)
                (fun ρ3 hp3 _ => by
                  rcases ρ3 with (_ | ⟨_, _ | ⟨_, _ | ⟨p0, _⟩⟩⟩)
                  exact hp3.1.1.2.2.2.2.2)
                (fun _ _ _ => le_rfl))
            (by
              rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I (by omega) .v0 rfl]
              exact SessOK.ret A WD (fun _ _ _ => trivial)
                (fun ρ3 hp3 _ => by rcases ρ3 with (_ | ⟨sd, _⟩); exact hp3.2)
                (fun _ _ _ => le_rfl))))
        (fun _ hp => hp)
        (fun _ _ _ hy decOpt out hsome hdec => by
          obtain ⟨x, rfl, hqx⟩ := hy
          injection hsome with hs'; subst hs'
          exact hqx out hdec)
        (by omega)))
    (fun _ hp => hp) (fun _ _ _ h => h) (by linarith)

end WireCurveAndKnownSeedDecrypt

/-! ## §6. Frame-Derived Discharge & Concrete Regime B Witnesses (`w = 192, n = 2 ^ 130`) -/

section RegimeBDischargeAndWitness

open CryptoGames.LibsignalSession (maxForwardJumps)
open CryptoVerification.E2E (ratchetCostBudgetN)
open CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj outerPrimCap)

/-- Frame-bound discharge for `pq.length ≤ 3600000`: every `pq : Bytes` satisfying the `DFReach` /
`F8Reach` SPQR state shape `(outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)` at `ℓ < 10 ^ 6` automatically
satisfies `pq.length ≤ 3600000` (`(18 * ℓ + 2 ^ 23 - 1) / 9 ≤ 2932067 ≤ 3600000`). -/
theorem pq_len_le_3600000_of_sat_pqShp {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hℓ : ℓ < 10 ^ 6) (pq : Bytes)
    (hpq : Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq) : pq.length ≤ 3600000 := by
  have hbits : (aEnc ℓ Pt (.bytes 32) pq).length ≤ outerPrimCap ℓ := hpq.2
  rw [aEnc_bytes_length] at hbits
  dsimp only [outerPrimCap] at hbits
  have h23 : (2 ^ 23 : ℕ) = 8388608 := by norm_num
  omega

/-- Frame-bound discharge for `Fits w (400 * bW + 2 ^ 31)` and `Fits w (400 * (bC + 8) + 2 ^ 31)`:
under the headline's `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n` (`ℓ < 10 ^ 6`), both
`bW := L_inj ℓ n + 8` and `bC := L_honest ℓ` satisfy `Fits w (400 * _ + 2 ^ 31)` with **no**
`n ≤ ramWireMax` restriction. -/
theorem fits_wire_of_ramWidthOK {ℓ w n qep q : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) : Fits w (400 * (L_inj ℓ n + 8) + 2 ^ 31) ∧
      Fits w (400 * (L_honest ℓ + 8) + 2 ^ 31) := by
  unfold RAMWidthOK at hW
  have hlt : Nat.log 2 ((2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1)) < w := by omega
  have hJumps : maxForwardJumps = 25000 := rfl
  have hRatch : 921600000 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    unfold ratchetCostBudgetN
    rw [hJumps]
    have hqSq : 9 ≤ (q + 2 + 1) ^ 2 := by
      have hq3 : 3 ≤ q + 2 + 1 := by omega
      simpa [Nat.pow_two] using Nat.mul_le_mul hq3 hq3
    have h1 : 4096 * 9 ≤ 2 ^ 12 * (q + 2 + 1) ^ 2 := Nat.mul_le_mul_left 4096 hqSq
    have h2 : 25000 ≤ 25000 + (Nat.log 2 (qep + 1) + 1) := Nat.le_add_right _ _
    exact (by norm_num : 921600000 ≤ (4096 * 9) * 25000).trans (Nat.mul_le_mul h1 h2)
  have hIo : 3072 * (n + 1) ≤ ramQueryIOK * ((q + 2 + 1) * (n + 1)) := by
    dsimp only [ramQueryIOK]
    have hq3 : 3 * (n + 1) ≤ (q + 2 + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
    exact (by omega : 3072 * (n + 1) ≤ 1024 * (3 * (n + 1))).trans (Nat.mul_le_mul_left 1024 hq3)
  have hTimeGe : 65536 * 921600000 + 3072 * (n + 1) ≤ sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramTime0
    have hCostGe : ratchetCostBudgetN (q + 2) (qep + 1) ≤ ratchetCostBudgetN (q + 2) (qep + 1) +
          CryptoVerification.E2E.ratchetFsAdapterBudgetN (q + 2) (qep + 1) +
          CryptoVerification.E2E.fsRatchetCostBudgetN (q + 2) (qep + 1) +
          CryptoVerification.E2E.spkHopBudgetN q qep ℓ +
          CryptoVerification.E2E.spkLeakRedUBudgetN q :=
      (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
        (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    exact (Nat.add_le_add (Nat.mul_le_mul_left 65536 (hRatch.trans hCostGe)) hIo).trans (Nat.le_add_right _ _)
  have hBaseLe : 2 * sessionRAMTimeMax ℓ qep q n + n + 1 ≤ (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have hConstLe : 400 * (L_honest ℓ + 8) + 2 ^ 31 ≤ 2 * (65536 * 921600000) := by
    dsimp only [L_honest]
    have hℓLe : 6 * ℓ + 2 ^ 22 + 8 ≤ 6 * 10 ^ 6 + 2 ^ 22 + 8 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_of_lt hℓ)) (2 ^ 22)) 8
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 400 hℓLe) (2 ^ 31)).trans (by norm_num)
  have hSlopeLe : 400 * (n / 9) ≤ 2 * (3072 * (n + 1)) + n + 1 := by
    have hn9 : n / 9 ≤ n := Nat.div_le_self n 9
    omega
  have hInjLe : 400 * (L_inj ℓ n + 8) + 2 ^ 31 ≤ 2 * sessionRAMTimeMax ℓ qep q n + n + 1 := by
    have hsplit : 400 * (L_inj ℓ n + 8) + 2 ^ 31 = 400 * (n / 9) + (400 * (L_honest ℓ + 8) + 2 ^ 31) := by
      dsimp only [L_inj]
      ring
    rw [hsplit]
    calc 400 * (n / 9) + (400 * (L_honest ℓ + 8) + 2 ^ 31)
        ≤ (2 * (3072 * (n + 1)) + n + 1) + 2 * (65536 * 921600000) := Nat.add_le_add hSlopeLe hConstLe
      _ = 2 * (65536 * 921600000 + 3072 * (n + 1)) + n + 1 := by ring
      _ ≤ 2 * sessionRAMTimeMax ℓ qep q n + n + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hTimeGe) n) 1
  have hHonLe : 400 * (L_honest ℓ + 8) + 2 ^ 31 ≤ 400 * (L_inj ℓ n + 8) + 2 ^ 31 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 400 (Nat.add_le_add_right (Nat.le_add_left (L_honest ℓ) (n / 9)) 8))
      (2 ^ 31)
  have hp := Nat.lt_pow_of_log_lt (by decide : 1 < 2) hlt
  exact ⟨lt_of_le_of_lt (hInjLe.trans hBaseLe) hp, lt_of_le_of_lt (hHonLe.trans (hInjLe.trans hBaseLe)) hp⟩

/-- Concrete Regime B `RAMWidthOK` witness at `w = 192, n = 2 ^ 130, q = 2 ^ 30, qep = 2 ^ 30 + 4,
ℓ = 10 ^ 6 - 1` (no `n ≤ ramWireMax` restriction). -/
theorem regimeB_ramWidthOK_w192_n2pow130 : RAMWidthOK 192
      (2 * sessionRAMTimeMax (10 ^ 6 - 1) (2 ^ 30 + 4) (2 ^ 30) (2 ^ 130))
      (2 ^ 130) := by
  unfold RAMWidthOK
  have hlog1 : Nat.log 2 (2 ^ 30 + 4 + 1) = 30 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by decide) (by norm_num)))
      (Nat.le_log_of_pow_le (by decide) (by norm_num))
  have hlog2 : Nat.log 2 (2 ^ 30 + 4) = 30 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by decide) (by norm_num)))
      (Nat.le_log_of_pow_le (by decide) (by norm_num))
  have hlog3 : Nat.log 2 (2 ^ 30 + 1) = 30 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by decide) (by norm_num)))
      (Nat.le_log_of_pow_le (by decide) (by norm_num))
  have hprod : (2 * sessionRAMTimeMax (10 ^ 6 - 1) (2 ^ 30 + 4) (2 ^ 30) (2 ^ 130) + 2 ^ 130 + 1) *
        (192 + 1) < 2 ^ 191 := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0 CryptoVerification.E2E.ratchetFsAdapterBudgetN
      CryptoVerification.E2E.fsRatchetCostBudgetN
      CryptoVerification.E2E.spkHopBudgetN
      CryptoVerification.E2E.spkLeakRedUBudgetN
      ratchetCostBudgetN maxForwardJumps
    rw [hlog1, hlog2, hlog3]
    norm_num
  have hlogAll : Nat.log 2 ((2 * sessionRAMTimeMax (10 ^ 6 - 1) (2 ^ 30 + 4) (2 ^ 30) (2 ^ 130) + 2 ^ 130 + 1) *
          (192 + 1)) < 191 :=
    Nat.log_lt_of_lt_pow (by omega) hprod
  omega

end RegimeBDischargeAndWitness

end Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK
