/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase  -- proof-setup: allow-public-import wkTop1CompH appears in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost  -- proof-setup: allow-public-import singletonWk appears in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost  -- proof-setup: allow-public-import simMirT, simBaseT, keptT, simFullT appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8State  -- proof-setup: allow-public-import liftFig8Expr, sOpPure, runFig8WithIds appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import RAMWidthOK and sessionRAMTimeMax appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit  -- proof-setup: allow-public-import DFQuerySuite, isFixedShpTy, spqrSiteD1600, liftSessReC, liftSessReE, and sessOpAnsCapLocal appear in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionWalker
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Session.Fig8CkaLiftE
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Target-Polymorphic `SessOK` Core Engine (`AutoSessOuterdfSimPolyBase`)

**Not trusted.** Shared target-polymorphic `{ιW} {W} {I}` `SessOK` combinators and primitive-query
certificates unifying `#51` (`simFig8` on `fig8SmIface`) and `#52` (`simDeliverForge` on
`fig8SmIfaceDF`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (boolEq orE posTy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPureOp AtomicSort AtomicSpqrKemOp
  AtomicSymOp B BV128 BV256 BV512 Comp Env Expr IdKey Iface Ops PK PlainT PtT SMTagDF Sig Ty U32
  U64 U8 Var atomicCurveCheckOps atomicFig8Ops atomicPureOps atomicSessionOps atomicSig bits
  ckaStT fig8CtT fig8HdrT fig8SmIfaceDF fig8StT findML fsRecvStT fsSendStT lctT liftRen lpubT recvResultT signalParsedT wireSaltCtT)
open SessionPrim (SessOp sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp renExpr sessCurveOp
  sessGroupOp sessPtDecOp sessPtEncOp sessSpqrKemOp sessSymOp)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (wkTop1CompH)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (singletonWk)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT sentEntryT
  simBaseT simFullT simMirT simRecT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eval_sOpPure liftFig8Expr sOpPure)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX foldrX_le_length_mul foldrX_le_mul loopX loopX_le_mul)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl TEmbed guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (curveTbl fig8Tbl fsTbl grpTbl ptDecTbl
  ptEncTbl sessTbl sessTblL spqrTbl symTbl)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_plain_length encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_findML_mem mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat Sat Shp aExpr aExpr_sound
  sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReE_and liftReE_caseOpt
  liftReE_findB liftReE_foldrB liftReE_fst liftReE_ite liftReE_ite_u liftReE_letE liftReE_none
  liftReE_of_qFree liftReE_op_atomicPure liftReE_pair liftReE_snd liftReE_some liftReE_unit
  liftReE_var)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (valFitsW_bv256 valFitsW_bytes_of_le
  valFitsW_pk valFitsW_plain valFitsW_u32 valFitsW_u64)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsE isSamplePt noSamp
  noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE liftReE_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (sessionRAMTimeMax_fits_outerSess)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest caps_primAnsShp
  dfQueryWeightBound honestBytesShp honestFig8CtShp keptShp listCap natCap outerPrimCap
  outerSessXS primAnsShp sat_dfAnsShp_of_ansA simBaseShp simFullShp simMirShp skCap spqrSiteD1600
  tagHmacBits tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFQuerySuite
  dfQueryWeightBound_opCap isFixedShpTy liftSessReE_caseOpt_sessOK liftSessReE_fst_sessOK
  liftSessReE_ite_sessOK liftSessReE_letE_sessOK liftSessReE_pair_sessOK liftSessReE_snd_sessOK
  liftSessReE_some_sessOK pureOp_siteD1600_le sat_primAnsShp_of_isFixedShpTy
  sessOpAnsCapLocal sessOpOfBaseTagLocal tightSessOpHooks)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseOpt_qFree liftSessReC_caseSum_qFree liftSessReC_ite_qFree liftSessReC_renameM
  liftSessReE liftSessReE_of_qFree liftSessReE_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerHB outerSessTD outerSessTS)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {S : Sig} {ι : Type} {T : OracleSpec ι}
  {I : Iface S T}

local notation "sSig" => atomicSig ℓ Pt

theorem dropSamplePtC_eq_poly
 {O : Ops (sSig)}
 {J : Iface (sSig) T} {Γ : List (Ty (sSig))} {t : Ty (sSig)}
 {c₁ c₂ : Comp O (withAtomicSmp J) Γ t}
 (hc : c₁ = c₂)
 (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    dropSamplePtC c₁ h₁ = dropSamplePtC c₂ h₂ := by
  subst hc; rfl

theorem dropSamplePtC_renameM_poly
 {O : Ops (sSig)}
 {J : Iface (sSig) T} :
    ∀ {Γ Δ : List (Ty (sSig))} {t : Ty (sSig)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
      (h : noSamp isSamplePt c = true)
      (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ := by
  intro Γ Δ t ξ c h h'
  induction c generalizing Δ with
  | ret _ | query _ _ => rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [Comp.renameM, dropSamplePtC]; rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | foldM _ _ _ _ ih =>
      exact congrArg _ (ih _ h h')
  | consumeFirstM _ _ _ _ ih =>
      exact congrArg (fun x => Comp.consumeFirstM _ _ x _) (ih _ h h')

theorem reSampC_renameM_poly {O : Ops S}
 (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ :=
  fun ξ c => Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine.reSampC_renameM f ξ c

theorem noSamp_renameM_poly {O : Ops S}
 {J : Iface S T} (bad : J.smp.Samp → Bool) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O J Γ t),
      noSamp bad (c.renameM ξ) = noSamp bad c := by
  intro Γ Δ t ξ c; induction c generalizing Δ <;> simp_all [Comp.renameM, noSamp]

theorem pure_mem_gsupp_poly
 {A : AnsPred I} {α : Type} (a : α) :
    a ∈ gsupp I A (pure a) := by
  simp [gsupp]


/-! ## §1. `PolyPrimQuerySuite` & Polymorphic Primitive-Op Combinators -/

end AutoVars

section PolyPrimSuite

@[expose] def polyTagHmacBits {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true }) : ℕ :=
  match g₁.1 with
  | .inl (.inl (.inl (.inr (.inr (.hmacSha256Op m))))) => 2 * bits m.1
  | _ => 0

/-- Shape-driven `XQ + 6` bound for primitive tags `.inl g₁` on any `sessBaseIface … I`. -/
@[expose] def polyPrimWeightBound_opCap {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (w : ℕ)
    (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true })
    (sh : Shp ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁))) : ℕ :=
  let tb := tyDomBits ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁)) sh
  let hb := polyTagHmacBits g₁
  let capPrim := match sessOpOfBaseTagLocal (I := I) (.inl g₁) with
    | some o => sessOpAnsCapLocal ℓ o
    | none => 0
  let K_cod := sLayPtK ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod (.inl g₁))
  match g₁ with
  | ⟨.inr .spqrChainAddEpoch, _⟩ =>
      4097 * (24 + hb + tb) + (K_cod + 2) * capPrim + K_cod + w + 33000
  | _ =>
      97 * (24 + hb + tb) + (K_cod + 2) * capPrim + K_cod + w + 33000

/-- Target-polymorphic primitive-query suite shared by `DFQuerySuite` (`#52`) and
`F8QuerySuite` (`#51`). -/
structure PolyPrimQuerySuite {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {ιW : Type} {W : OracleSpec ιW} (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) : Prop where
  ans_prim : ∀ (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true }) x y,
    A (.inl g₁) x y →
    let codTy := (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod (.inl g₁)
    Sat (aEnc ℓ Pt) codTy (primAnsShp ℓ (outerPrimCap ℓ) 0 codTy) y
  xq_prim : ∀ (g₁ : { o // (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true })
    (sh : Shp ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁))) x,
    Sat (aEnc ℓ Pt) ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁)) sh x →
    qc.XQ (.inl g₁) x + 6 ≤ polyPrimWeightBound_opCap (I := I) w g₁ sh


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "lReE" => liftSessReE C K Dh encPt encT decT lam I
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sTblL" => sessTblL ℓ Pt W C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

omit [BitCodec Pt] in
theorem polyPrimWeightBound_opCap_eq_df
 (w : ℕ) (capTag : SMTagDF → ℕ)
 (g₁ : { o // (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam o).isSome = true })
 (sh : Shp ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).dom (.inl g₁))) :
    dfQueryWeightBound_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w capTag (.inl g₁) sh =
    polyPrimWeightBound_opCap (I := fig8SmIfaceDF ℓ Pt) w g₁ sh := by
  rcases g₁ with ⟨(((p | (o | o)) | o) | (o | o)) | o, h⟩
  · exact nomatch h
  · cases o; rfl
  · cases o <;> rfl
  · cases o <;> rfl
  · cases o; rfl
  · cases o <;> rfl
  · cases o <;> rfl

theorem dfQuerySuite_toPolyPrim {w : ℕ} [Inhabited Pt]
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 {hw0 : 0 < w} {capTag : SMTagDF → ℕ}
 {A : AnsPred (reSampI (dfBaseI)
 (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
 {qc : QueryCode
 (dfBaseI)}
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w hw0 capTag A qc) :
    PolyPrimQuerySuite C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 A qc where
  ans_prim g₁ x y hy :=
    sat_dfAnsShp_of_ansA (fun p => (hPt p).trans (by decide)) capTag (.inl g₁) x y (hSuite.ans_at (.inl g₁) x y hy)
  xq_prim g₁ sh x hx := by
    rw [← polyPrimWeightBound_opCap_eq_df w capTag g₁ sh]
    exact hSuite.xq_le (.inl g₁) sh x hx


private theorem liftSessReE_primOp_eq_of {w : ℕ}
 {hw0 : 0 < w}
 {Γ : List (Ty (sSig))} {t aTy : Ty (sSig)}
 (e : Expr (aSessOps) Γ t)
 (a : Expr (aSessOps) Γ aTy)
 (k : Comp (aSessOps) (withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) (aTy :: Γ) t)
 (he : liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret e) =
 .bind (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret a)) k)
 (hk : noSamp isSamplePt k = true) :
    lReE hw0 e =
      .bind (lReE hw0 a) (reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (dropSamplePtC k hk)) :=
  congrArg (reSampC _)
    (dropSamplePtC_eq_poly (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) he _ (Bool.and_eq_true_iff.mpr
        ⟨noSamplePt_liftC W I (sTblL) (.ret a), hk⟩))

/-- Shared `SessOK.query` core for any primitive tag `.inl g₁` on `sessBaseIface … I`. -/
theorem primBaseQuery_poly_sessOK {w : ℕ}
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (g₁ : { o // (sTblL o).isSome = true })
 (sh : Shp ((sBaseI).dom (.inl g₁)))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {ca : Comp (aSessOps)
 (reSampI (sBaseI) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))
 Γ ((sBaseI).dom (.inl g₁))}
 {Ba Bq : ℕ}
 (ha : SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P ca (fun _ va => SatE _ sh va) Ba)
 (hBq : polyPrimWeightBound_opCap (I := I) w g₁ sh ≤ Bq) :
    let J_re := reSampI (sBaseI) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
    let codTy := (sBaseI).cod (.inl g₁)
    SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (.bind ca (.bind (Comp.query (I := J_re) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))))
      (fun _ y =>
        SatE codTy (primAnsShp ℓ (outerPrimCap ℓ) 0 codTy) y ∧
          (isFixedShpTy codTy = true → SatE codTy (primAnsShp ℓ 0 0 codTy) y))
      (Ba + Bq) := by
  intro J_re codTy
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hpq : Fits w (outerPrimCap ℓ) :=
    lt_of_lt_of_le (lt_trans (by dsimp only [outerPrimCap]; omega : outerPrimCap ℓ < 2 ^ 30)
      (by decide : 2 ^ 30 < 2 ^ 64)) h2pow
  have hcaps : Caps w codTy (primAnsShp ℓ (outerPrimCap ℓ) 0 codTy) :=
    caps_primAnsShp hw64 hℓ hpq (Nat.two_pow_pos w) codTy
  have hq : SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ' => P (envTl ρ') ∧ SatE _ sh (envHd ρ'))
      (Comp.query (I := J_re) (Sum.inl g₁) (.var .zero))
      (fun _ y =>
        SatE codTy (primAnsShp ℓ (outerPrimCap ℓ) 0 codTy) y ∧
          (isFixedShpTy codTy = true → SatE codTy (primAnsShp ℓ 0 0 codTy) y))
      Bq :=
    (SessOK.query (I := J_re) (W := spqrSiteD1600 (w := w) (by omega) qc)
      (Sum.inl g₁) (.var .zero) (Be := 0) (Bq := Bq)
      (fun ρ' hp' _ => by
        rcases ρ' with (_ | ⟨va, _⟩)
        exact ⟨trivial, le_rfl, (hSuite.xq_prim g₁ sh va hp'.2).trans hBq⟩)
      (fun ρ' _ _ y hy => by
        rcases ρ' with (_ | ⟨va, _⟩)
        have hsat := hSuite.ans_prim g₁ va y hy
        exact ⟨valFitsW_of_sat (sEnc) w codTy _ y hcaps hsat,
          hsat, fun hf => sat_primAnsShp_of_isFixedShpTy hPt768 codTy hf y⟩)) <~ (by omega)
  exact (SessOK.bind ha (SessOK.bind hq
      (SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc) (e := .var .zero) (B := 0) (fun _ _ _ => trivial)
        (fun ρ'' hp'' _ => by rcases ρ'' with (_ | ⟨y, _⟩); exact hp''.2)
        (fun _ _ _ => le_rfl)))) <~ (by omega)

theorem liftSessReE_spqrOp_poly_sessOK {w : ℕ}
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (o : AtomicSpqrKemOp) (sh : Shp (o.dom ℓ Pt))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ (o.dom ℓ Pt)} {Ba : ℕ}
 (ha : SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a)
 (fun _ va => SatE (o.dom ℓ Pt) sh va) Ba) :
    SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) (sessSpqrKemOp o a))
      (fun _ y =>
        SatE (o.cod ℓ Pt) (primAnsShp ℓ (outerPrimCap ℓ) 0 (o.cod ℓ Pt)) y ∧
          (isFixedShpTy (o.cod ℓ Pt) = true → SatE (o.cod ℓ Pt) (primAnsShp ℓ 0 0 (o.cod ℓ Pt)) y))
      (Ba + (if o == .spqrChainAddEpoch then 4097 else 97) * (24 + tyDomBits (o.dom ℓ Pt) sh) +
        (sLayPtK (o.cod ℓ Pt) + 2) * 2 ^ 23 + sLayPtK (o.cod ℓ Pt) + w + 33000) := by
  let g₁ : { op // (sTblL op).isSome = true } := ⟨.inr o, rfl⟩
  rw [liftSessReE_primOp_eq_of (sessSpqrKemOp o a) a (.bind (Comp.query (I := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))) rfl rfl]
  have hBq : polyPrimWeightBound_opCap (I := I) w g₁ sh ≤
      (if o == .spqrChainAddEpoch then 4097 else 97) * (24 + tyDomBits (o.dom ℓ Pt) sh) +
        (sLayPtK (o.cod ℓ Pt) + 2) * 2 ^ 23 + sLayPtK (o.cod ℓ Pt) + w + 33000 := by
    have hm := Nat.mul_le_mul_left (sLayPtK (o.cod ℓ Pt) + 2) (by decide : 1024 ≤ 2 ^ 23)
    cases o <;> (
      dsimp only [g₁, polyPrimWeightBound_opCap, polyTagHmacBits, sessOpOfBaseTagLocal,
        sessOpAnsCapLocal, sessBaseIface, withBaseSmp, sessPtIface, withOpQ, Sum.elim, Option.get,
        Option.map, sessTblL, sessTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        fig8Tbl, fsTbl, spqrTbl, atomicSessionOps, ReductionDsl.atomicFig8Ops,
        ReductionDsl.atomicFsOps, ReductionDsl.atomicSpqrKemOps, Ops.sum] at hm ⊢
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
      linarith)
  exact (primBaseQuery_poly_sessOK hw64 hPt hℓ A qc hSuite g₁ sh ha hBq) <~ (by omega)

theorem liftSessReE_symOp_poly_sessOK {w : ℕ}
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (o : AtomicSymOp) (sh : Shp (o.dom ℓ Pt))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ (o.dom ℓ Pt)} {Ba : ℕ}
 (ha : SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a)
 (fun _ va => SatE (o.dom ℓ Pt) sh va) Ba) :
    SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) (sessSymOp o a))
      (fun _ y =>
        SatE (o.cod ℓ Pt) (primAnsShp ℓ (outerPrimCap ℓ) 0 (o.cod ℓ Pt)) y ∧
          (isFixedShpTy (o.cod ℓ Pt) = true → SatE (o.cod ℓ Pt) (primAnsShp ℓ 0 0 (o.cod ℓ Pt)) y))
      (Ba + 97 * (24 + (match o with | .hmacSha256Op k => 2 * bits k.1 | _ => 0) +
        tyDomBits (o.dom ℓ Pt) sh) + 632 * sessOpAnsCapLocal ℓ (.sym o) + w + 33630) := by
  let g₁ : { op // (sTblL op).isSome = true } := ⟨.inl (.inl (.inl (.inr (.inr o)))), rfl⟩
  rw [liftSessReE_primOp_eq_of (sessSymOp o a) a (.bind (Comp.query (I := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))) rfl rfl]
  have hBq : polyPrimWeightBound_opCap (I := I) w g₁ sh ≤
      97 * (24 + (match o with | .hmacSha256Op k => 2 * bits k.1 | _ => 0) +
        tyDomBits (o.dom ℓ Pt) sh) + 632 * sessOpAnsCapLocal ℓ (.sym o) + w + 33630 := by
    cases o <;> (
      dsimp only [g₁, polyPrimWeightBound_opCap, polyTagHmacBits, sessOpOfBaseTagLocal,
        sessOpAnsCapLocal, sessBaseIface, withBaseSmp, sessPtIface, withOpQ, Sum.elim, Option.get,
        Option.map, sessTblL, sessTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        fig8Tbl, fsTbl, symTbl, atomicSessionOps, ReductionDsl.atomicFig8Ops,
        ReductionDsl.atomicFsOps, ReductionDsl.atomicSymOps, Ops.sum, sLayPtK, AtomicSymOp.cod,
        SessionPrim.symCod, B, BV128, BV256, PK, PlainT, U32]
      linarith)
  exact (primBaseQuery_poly_sessOK hw64 hPt hℓ A qc hSuite g₁ sh ha hBq) <~ (by cases o <;> dsimp only <;> omega)

theorem liftSessReE_grpOp_poly_sessOK {w : ℕ}
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (o : AtomicGroupOp) (sh : Shp (o.dom ℓ Pt))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ (o.dom ℓ Pt)} {Ba : ℕ}
 (ha : SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a)
 (fun _ va => SatE (o.dom ℓ Pt) sh va) Ba) :
    SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) (sessGroupOp o a))
      (fun _ y =>
        SatE (o.cod ℓ Pt) (primAnsShp ℓ (outerPrimCap ℓ) 0 (o.cod ℓ Pt)) y ∧
          (isFixedShpTy (o.cod ℓ Pt) = true → SatE (o.cod ℓ Pt) (primAnsShp ℓ 0 0 (o.cod ℓ Pt)) y))
      (Ba + 97 * (24 + tyDomBits (o.dom ℓ Pt) sh) + 312 * 1024 + w + 33310) := by
  let g₁ : { op // (sTblL op).isSome = true } := ⟨.inl (.inl (.inr o)), rfl⟩
  rw [liftSessReE_primOp_eq_of (sessGroupOp o a) a (.bind (Comp.query (I := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))) rfl rfl]
  have hBq : polyPrimWeightBound_opCap (I := I) w g₁ sh ≤
      97 * (24 + tyDomBits (o.dom ℓ Pt) sh) + 312 * 1024 + w + 33310 := by
    cases o <;> (
      dsimp only [g₁, polyPrimWeightBound_opCap, polyTagHmacBits, sessOpOfBaseTagLocal,
        sessOpAnsCapLocal, sessBaseIface, withBaseSmp, sessPtIface, withOpQ, Sum.elim, Option.get,
        Option.map, sessTblL, sessTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        fig8Tbl, fsTbl, grpTbl, atomicSessionOps, ReductionDsl.atomicFig8Ops,
        ReductionDsl.atomicFsOps, ReductionDsl.atomicGroupOps, Ops.sum, sLayPtK,
        AtomicGroupOp.cod, SessionPrim.grpCod, B, BV256, PtT]
      omega)
  exact (primBaseQuery_poly_sessOK hw64 hPt hℓ A qc hSuite g₁ sh ha hBq) <~ (by omega)

theorem liftSessReE_ptEnc_poly_sessOK {w : ℕ}
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ PtT} {Ba : ℕ}
 (ha : SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a)
 (fun _ va => SatE PtT (1, 768) va) Ba) :
    SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) (sessPtEncOp .ptEncPk a))
      (fun _ y => SatE PK (2, 256) y)
      (Ba + w + 300000) := by
  let g₁ : { op // (sTblL op).isSome = true } := ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), rfl⟩
  rw [liftSessReE_primOp_eq_of (sessPtEncOp .ptEncPk a) a (.bind (Comp.query (I := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))) rfl rfl]
  have hBq : polyPrimWeightBound_opCap (I := I) w g₁ (1, 768) ≤ w + 300000 := by
    dsimp only [g₁, polyPrimWeightBound_opCap, polyTagHmacBits, sessOpOfBaseTagLocal,
      sessOpAnsCapLocal, sessBaseIface, withBaseSmp, sessPtIface, withOpQ, Sum.elim, Option.get,
      Option.map, sessTblL, sessTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      fig8Tbl, fsTbl, ptEncTbl, atomicSessionOps, ReductionDsl.atomicFig8Ops,
      ReductionDsl.atomicFsOps, ReductionDsl.atomicPtEncOps, Ops.sum, sLayPtK, PK, PtT, tyDomBits]
    omega
  exact (primBaseQuery_poly_sessOK hw64 hPt hℓ A qc hSuite g₁ (1, 768) ha hBq).conseq (fun _ hp => hp)
    (fun _ y _ _ => by
      let y' : PublicKey := y
      exact ⟨le_rfl, by show (BitCodec.encode y').length ≤ 256; rw [pk_len]⟩)
    (by omega)

theorem liftSessReE_curveOp_poly_sessOK {w : ℕ}
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (sBaseI) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
 (qc : QueryCode (sBaseI))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 (o : AtomicCurveCheckOp) (sh : Shp ((atomicCurveCheckOps ℓ decT encT).dom o))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {a : Expr (aSessOps)
 Γ ((atomicCurveCheckOps ℓ decT encT).dom o)} {Ba : ℕ}
 (ha : SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a)
 (fun _ va => SatE ((atomicCurveCheckOps ℓ decT encT).dom o) sh va) Ba) :
    SessOK w (sEnc) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) (sessCurveOp o a))
      (fun _ _ => True)
      (Ba + 97 * (24 + tyDomBits ((atomicCurveCheckOps ℓ decT encT).dom o) sh) +
        66 * 1024 + w + 33064) := by
  cases o with
  | decEncCheck =>
    let g₁ : { op // (sTblL op).isSome = true } := ⟨.inl (.inr (.inr .decEncCheck)), rfl⟩
    rw [liftSessReE_primOp_eq_of (sessCurveOp .decEncCheck a) a (.bind (Comp.query (I := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))) rfl rfl]
    exact (primBaseQuery_poly_sessOK hw64 hPt hℓ A qc hSuite g₁ sh ha (Bq := 97 * (24 + tyDomBits _ sh) + 66 * 1024 + w + 33064) (by dsimp only [g₁, polyPrimWeightBound_opCap, polyTagHmacBits, sessOpOfBaseTagLocal, sessOpAnsCapLocal, sessBaseIface, withBaseSmp, sessPtIface, withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, curveTbl, atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps, atomicCurveCheckOps, Ops.sum, sLayPtK]; omega)) <~T (by omega)
  | checkRatchetKeyOnCurve =>
    let g₁ : { op // (sTblL op).isSome = true } := ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), rfl⟩
    rw [liftSessReE_primOp_eq_of (sessCurveOp .checkRatchetKeyOnCurve a) a (.bind (Comp.query (I := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))) rfl rfl]
    exact (primBaseQuery_poly_sessOK hw64 hPt hℓ A qc hSuite g₁ sh ha (Bq := 97 * (24 + tyDomBits _ sh) + 66 * 1024 + w + 33064) (by dsimp only [g₁, polyPrimWeightBound_opCap, polyTagHmacBits, sessOpOfBaseTagLocal, sessOpAnsCapLocal, sessBaseIface, withBaseSmp, sessPtIface, withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, curveTbl, atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps, atomicCurveCheckOps, Ops.sum, sLayPtK]; omega)) <~T (by omega)

end AutoVars

end PolyPrimSuite

/-! ## §2. Word-Width Headroom, `Sat` / Shape Monotonicity, & Renaming Bridges -/

section HeadroomAndShapes

theorem fits_outerSessXS {ℓ w n qep q : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) : Fits w (outerSessXS ℓ n q) := by
  have hf := sessionRAMTimeMax_fits_outerSess hw64 hℓ hW
  have hmul : 1 * outerSessXS ℓ n q ≤ (q + 2) * (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hle : outerSessXS ℓ n q ≤ Hmax (outerHB ℓ n) (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) q +
        outerSessTS ℓ := by
    dsimp only [Hmax]
    omega
  exact fits_mono hle hf

theorem fits_of_le_outerSessXS {ℓ w n qep q m : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hm : m ≤ outerSessXS ℓ n q) : Fits w m :=
  fits_mono hm (fits_outerSessXS hw64 hℓ hW)

/-- Strengthen `SessOK` precondition with `EnvFitsW`. -/
theorem sessOK_of_envFitsW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {WD : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A WD (fun ρ => P ρ ∧ EnvFitsW w enc ρ) cm Q B) : SessOK w enc A WD P cm Q B where
  fits ρ hp hρ := h.fits ρ ⟨hp, hρ⟩ hρ
  post ρ hp hρ := h.post ρ ⟨hp, hρ⟩ hρ
  dyn ρ hp hρ := h.dyn ρ ⟨hp, hρ⟩ hρ

/-- Asymmetric `min`-gated `spqrSiteD1600` weight bound on `.bytesEq m₁ m₂`:
depends ONLY on `min a.length b.length`, giving `0 * n` whenever either side is `≤ L_honest ℓ`! -/
theorem bytesEq_siteD1600_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (m₁ m₂ : ℕ+) (a b : List (BitVec 8)) :
    (spqrSiteD1600 (w := w) (by omega) qc).f (.inl (.inl (.inl (.inl (.bytesEq m₁ m₂))))) (a, b) ≤
      1600 * (min a.length b.length / 64 + m₁.1 + m₂.1 + 1) := by
  have hdiv : min a.length b.length / w ≤ min a.length b.length / 64 := Nat.div_le_div_left hw64 (by decide)
  have hc : (atomicPureOps ℓ Pt).cost (.bytesEq m₁ m₂) = m₁.1 + m₂.1 := rfl
  change 1600 * (atomicPureOps ℓ Pt).cost (.bytesEq m₁ m₂) + 1600 * (min a.length b.length / w + 1) ≤ _
  rw [hc]
  omega

/-- Universal `Sat` on `PtT` at shape `(1, 768)` whenever `(BitCodec.encode p).length ≤ 512`. -/
theorem sat_pt768 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (p : Pt) :
    Sat (aEnc ℓ Pt) (PtT (ℓ := ℓ) (Pt := Pt)) (1, 768) p :=
  sat_primAnsShp_of_isFixedShpTy (fun q => (hPt q).trans (by decide)) PtT rfl p

theorem sat_bv256 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : BitVec 256) :
    Sat (aEnc ℓ Pt) (BV256 (ℓ := ℓ) (Pt := Pt)) (1, 256) v :=
  ⟨le_rfl, by show (BitCodec.encode v).length ≤ 256; rw [encode_bv_length]⟩

theorem sat_u64 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : BitVec 64) :
    Sat (aEnc ℓ Pt) (U64 (ℓ := ℓ) (Pt := Pt)) (1, 64) v :=
  ⟨le_rfl, by show (BitCodec.encode v).length ≤ 64; rw [encode_bv_length]⟩

theorem sat_u32 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : BitVec 32) :
    Sat (aEnc ℓ Pt) (U32 (ℓ := ℓ) (Pt := Pt)) (1, 32) v :=
  ⟨le_rfl, by show (BitCodec.encode v).length ≤ 32; rw [encode_bv_length]⟩

theorem sat_pk {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (pk : PublicKey) :
    Sat (aEnc ℓ Pt) (PK (ℓ := ℓ) (Pt := Pt)) (2, 256) pk := by
  dsimp only [Sat]
  exact ⟨le_rfl, by change (BitCodec.encode pk).length ≤ 256; rw [encode_publicKey_length]⟩

theorem sat_idKey {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (ik : IdentityKey) :
    Sat (aEnc ℓ Pt) (IdKey (ℓ := ℓ) (Pt := Pt)) (2, 256) ik := by
  dsimp only [Sat]
  refine ⟨le_rfl, ?_⟩
  rcases ik with ⟨pk⟩
  change (BitCodec.encode pk).length ≤ 256
  rw [encode_publicKey_length]

theorem sat_plain {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (m : Plain ℓ) :
    Sat (aEnc ℓ Pt) (PlainT (ℓ := ℓ) (Pt := Pt)) (ℓ / 32 + 1, 8 * ℓ) m := by
  dsimp only [Sat, atomicSig, AtomicSort.blocks]
  exact ⟨by omega, by change (BitCodec.encode m).length ≤ 8 * ℓ; rw [encode_plain_length]⟩

theorem sat_bytes32_of_len_le {ℓ M : ℕ} {Pt : Type} [BitCodec Pt] {bs : Bytes} (hlen : bs.length ≤ M) :
    Sat (aEnc ℓ Pt) (B 32) ((M + 31) / 32, 9 * M + 1) bs := by
  refine ⟨?_, ?_⟩
  · show (bs.length + 31) / 32 ≤ (M + 31) / 32
    exact Nat.div_le_div_right (Nat.add_le_add_right hlen 31)
  · show (aEnc ℓ Pt (.bytes 32) bs).length ≤ 9 * M + 1
    rw [aEnc_bytes_length]; omega

theorem len_le_of_sat_bytes32 {ℓ M : ℕ} {Pt : Type} [BitCodec Pt]
    {bs : Bytes} (hs : Sat (aEnc ℓ Pt) (B 32) ((M + 31) / 32, 9 * M + 1) bs) : bs.length ≤ M := by
  have h : (aEnc ℓ Pt (.bytes 32) bs).length ≤ 9 * M + 1 := hs.2
  rw [aEnc_bytes_length] at h
  omega

theorem natCap_mono {j j' : ℕ} (h : j ≤ j') : natCap j ≤ natCap j' := by
  dsimp only [natCap]; exact Nat.add_le_add_left (Nat.mul_le_mul_right 25010 h) _

theorem listCap_mono (q : ℕ) {j j' : ℕ} (h : j ≤ j') : listCap q j ≤ listCap q j' := by
  dsimp only [listCap]; exact Nat.add_le_add_right (Nat.mul_le_mul_right (q + 4) h) 8

theorem honestFig8CtShp_mono (ℓ : ℕ) {Pt : Type} {nc nc' : ℕ} (h : nc ≤ nc') :
    Shp.Le (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ nc) (honestFig8CtShp ℓ nc') :=
  ⟨⟨h, le_rfl, le_rfl⟩, h, ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩, le_rfl, le_rfl⟩

theorem simMirShp_mono (ℓ q : ℕ) {Pt : Type} {j j' : ℕ} (h : j ≤ j') :
    Shp.Le (simMirT ℓ Pt) (simMirShp ℓ q j) (simMirShp ℓ q j') := by
  have hnc := natCap_mono h
  have hlc := listCap_mono q h
  have hpos : Shp.Le (posTy : Ty (atomicSig ℓ Pt)) ((), (natCap j, natCap j))
      ((), (natCap j', natCap j')) := ⟨trivial, hnc, hnc⟩
  exact ⟨trivial, trivial, ⟨hnc, hnc⟩, ⟨hnc, hnc⟩, hnc, ⟨hlc, hpos, ⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩,
    ⟨hlc, hpos⟩, ⟨hlc, hpos⟩, ⟨hnc, hnc⟩, ⟨hlc, hnc⟩, hlc, trivial, hnc⟩

@[expose] def wireBytesShp (W_cap : ℕ) : ℕ × ℕ := ((W_cap + 31) / 32, 9 * W_cap + 1)

@[expose] def wireFig8CtShp {ℓ : ℕ} {Pt : Type} (W_cap nc : ℕ) :
    Shp (fig8CtT (ℓ := ℓ) (Pt := Pt)) :=
  ((nc, (1, 768)), (nc, ((wireBytesShp W_cap, (1, 64)), (1, 256))))

theorem wireBytesShp_mono {W₁ W₂ : ℕ} (h : W₁ ≤ W₂) :
    (wireBytesShp W₁).1 ≤ (wireBytesShp W₂).1 ∧ (wireBytesShp W₁).2 ≤ (wireBytesShp W₂).2 :=
  ⟨Nat.div_le_div_right (Nat.add_le_add_right h 31), Nat.add_le_add_right (Nat.mul_le_mul_left 9 h) 1⟩

theorem wireFig8CtShp_mono {ℓ : ℕ} {Pt : Type} {W₁ W₂ nc₁ nc₂ : ℕ} (hW : W₁ ≤ W₂) (hnc : nc₁ ≤ nc₂) :
    Shp.Le (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W₁ nc₁) (wireFig8CtShp W₂ nc₂) :=
  ⟨⟨hnc, le_rfl, le_rfl⟩, hnc, ⟨wireBytesShp_mono hW, le_rfl, le_rfl⟩, le_rfl, le_rfl⟩

@[expose] def simBaseShpAmb (ℓ q j ambCap : ℕ) {Pt : Type} : Shp (simBaseT ℓ Pt) :=
  let nc := natCap j
  let lc := listCap q j
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  let chShp : Shp (ghostChainT ℓ Pt) := ((2, 256), (nc, (nc, (2000, nc))))
  (simMirShp ℓ q j, ((pqShp, pqShp), (((1, 32), (1, 32)), ((), ((lc, (honestBytesShp ℓ, honestFig8CtShp ℓ nc)),
     (((5, chShp), (5, chShp)), (ambCap, ())))))))

@[expose] def simFullShpAmb (ℓ q j ambCap : ℕ) {Pt : Type} : Shp (simFullT ℓ Pt) :=
  (simBaseShpAmb ℓ q j ambCap, (simFullShp ℓ q j).2)

/-- Every `Option Pt` satisfies `Sat (aEnc ℓ Pt) (.opt PtT) (1, 768)` when `Pt` encodings have length `≤ 512`. -/
theorem sat_optPt {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (op : Option Pt) :
    Sat (aEnc ℓ Pt) (.opt (PtT (ℓ := ℓ) (Pt := Pt))) (1, 768) op := by
  cases op with
  | none => trivial
  | some p => exact sat_pt768 hPt p


theorem sat_simBaseShpAmb_of_simBaseShp {ℓ q j : ℕ} {Pt : Type} [BitCodec Pt] {s : (simBaseT ℓ Pt).denote}
    (hs : Sat (aEnc ℓ Pt) (simBaseT ℓ Pt) (simBaseShp ℓ q j) s) :
    Sat (aEnc ℓ Pt) (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) s :=
  ⟨hs.1, hs.2.1, hs.2.2.1, trivial, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.1.trans (natCap_mono (Nat.le_succ j)), trivial⟩

theorem sat_simFullShpAmb_of_simFullShp {ℓ q j : ℕ} {Pt : Type} [BitCodec Pt] {s : (simFullT ℓ Pt).denote}
    (hs : Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) s) :
    Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) s :=
  ⟨sat_simBaseShpAmb_of_simBaseShp hs.1, hs.2⟩


theorem sat_simBaseShp_succ_of_simBaseShpAmb {ℓ q j : ℕ} {Pt : Type} [BitCodec Pt] {s : (simBaseT ℓ Pt).denote}
    (hs : Sat (aEnc ℓ Pt) (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) s) :
    Sat (aEnc ℓ Pt) (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) s := by
  have hnc := natCap_mono (Nat.le_succ j)
  have hlc := listCap_mono q (Nat.le_succ j)
  have hchMono : ∀ {cs : List (ghostChainT ℓ Pt).denote}, Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt))
        (5, ((2, 256), (natCap j, (natCap j, (2000, natCap j))))) cs →
      Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt))
        (5, ((2, 256), (natCap (j + 1), (natCap (j + 1), (2000, natCap (j + 1)))))) cs :=
    fun h => ⟨h.1, fun g hg => let sg := h.2 g hg
      ⟨sg.1, sg.2.1.trans hnc, sg.2.2.1.trans hnc, sg.2.2.2.1, fun m hm => (sg.2.2.2.2 m hm).trans hnc⟩⟩
  refine ⟨sat_mono (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j) (simMirShp ℓ q (j + 1)) s.1
      (simMirShp_mono ℓ q (Nat.le_succ j)) hs.1,
    hs.2.1, hs.2.2.1, trivial,
    ⟨hs.2.2.2.2.1.1.trans hlc, fun p hp =>
      ⟨(hs.2.2.2.2.1.2 p hp).1, sat_mono (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt))
          (honestFig8CtShp ℓ (natCap j)) (honestFig8CtShp ℓ (natCap (j + 1))) p.2
          (honestFig8CtShp_mono ℓ hnc) (hs.2.2.2.2.1.2 p hp).2⟩⟩,
    ⟨hchMono hs.2.2.2.2.2.1.1, hchMono hs.2.2.2.2.2.1.2⟩,
    hs.2.2.2.2.2.2.1, trivial⟩

theorem sat_keptShp_mono {ℓ q : ℕ} {Pt : Type} [BitCodec Pt] {j j' : ℕ} (h : j ≤ j') {k : (keptT ℓ Pt).denote}
    (hk : Sat (aEnc ℓ Pt) (keptT ℓ Pt) (keptShp q j) k) : Sat (aEnc ℓ Pt) (keptT ℓ Pt) (keptShp q j') k := by
  have hnc := natCap_mono h
  have hrsMono : ∀ {v : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote},
      Sat (aEnc ℓ Pt) (fsRecvStT (ℓ := ℓ) (Pt := Pt)) ((1, 256), (natCap j, (skCap q, (natCap j, (1, 256))))) v →
      Sat (aEnc ℓ Pt) (fsRecvStT (ℓ := ℓ) (Pt := Pt))
        ((1, 256), (natCap j', (skCap q, (natCap j', (1, 256))))) v :=
    fun hv => ⟨hv.1, hv.2.1.trans hnc, hv.2.2.1, fun p hp =>
      ⟨(hv.2.2.2 p hp).1.trans hnc, (hv.2.2.2 p hp).2⟩⟩
  have hoptRs : ∀ {ov : Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote},
      Sat (aEnc ℓ Pt) (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt)))
        ((1, 256), (natCap j, (skCap q, (natCap j, (1, 256))))) ov →
      Sat (aEnc ℓ Pt) (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt)))
        ((1, 256), (natCap j', (skCap q, (natCap j', (1, 256))))) ov := by
    intro ov hov; cases ov with
    | none => trivial
    | some v => exact hrsMono hov
  rcases k with ⟨k1, k2⟩
  obtain ⟨hst0, hk2⟩ := hk
  refine ⟨?_, fun i => hoptRs (hk2 i)⟩
  cases k1 with
  | none => trivial
  | some st =>
      have hst : Sat (aEnc ℓ Pt) (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 st := hst0
      refine ⟨trivial, hst.2.1, ?_, (fun i => hoptRs (hst.2.2.2.1 i)),
        hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.trans hnc⟩
      rcases st with ⟨_, _, vs?, _⟩
      cases vs? with
      | none => trivial
      | some vs =>
          have hvs : Sat (aEnc ℓ Pt) (fsSendStT (ℓ := ℓ) (Pt := Pt)) ((1, 256), natCap j) vs := hst.2.2.1
          exact ⟨hvs.1, hvs.2.trans hnc⟩

theorem sat_simFullShp_succ_of_simFullShpAmb {ℓ q j : ℕ} {Pt : Type} [BitCodec Pt] {s : (simFullT ℓ Pt).denote}
    (hs : Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) s) :
    Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) s := by
  have hnc := natCap_mono (Nat.le_succ j)
  have hlc := listCap_mono q (Nat.le_succ j)
  refine ⟨sat_simBaseShp_succ_of_simBaseShpAmb hs.1,
    ⟨sat_keptShp_mono (Nat.le_succ j) hs.2.1.1, sat_keptShp_mono (Nat.le_succ j) hs.2.1.2⟩,
    ⟨hs.2.2.1.1.trans hlc, fun e he =>
      ⟨sat_mono (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt))
        (honestFig8CtShp ℓ (natCap j)) (honestFig8CtShp ℓ (natCap (j + 1))) e.1
        (honestFig8CtShp_mono ℓ hnc) (hs.2.2.1.2 e he).1,
       (hs.2.2.1.2 e he).2.1, (hs.2.2.1.2 e he).2.2.trans hnc⟩⟩,
    ⟨hs.2.2.2.1.trans hlc, fun sn hsn =>
      ⟨trivial, (hs.2.2.2.2 sn hsn).2.1.trans hnc, (hs.2.2.2.2 sn hsn).2.2⟩⟩⟩

theorem sat_ex_mono {ℓ q : ℕ} {Pt : Type} [BitCodec Pt] {j j' : ℕ} (h : j ≤ j')
    {ex : List (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hex : Sat (aEnc ℓ Pt) (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) ex) :
    Sat (aEnc ℓ Pt) (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))
      (listCap q j', honestFig8CtShp ℓ (natCap j')) ex := by
  have hnc := natCap_mono h
  have hlc := listCap_mono q h
  exact ⟨hex.1.trans hlc, fun c hc =>
    sat_mono (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt))
      (honestFig8CtShp ℓ (natCap j)) (honestFig8CtShp ℓ (natCap j')) c
      (honestFig8CtShp_mono ℓ hnc) (hex.2 c hc)⟩


private theorem liftRen_bridge {S0 : Sig} {Γ₁ Γ₂ : List (Ty S0)} {a : Ty S0} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) :
    (fun ⦃u : Ty S0⦄ (v : Var (a :: Γ₁) u) =>
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f v) =
    liftRen (fun ⦃_⦄ w => f w) := by
  funext u v; cases v <;> rfl

theorem renExpr_eq_renameM {S0 : Sig} {O0 : Ops S0} :
    ∀ {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O0 Γ₁ t),
      renExpr f e = e.renameM (fun ⦃_⦄ v => f v) := by
  intro Γ₁ Γ₂ t f e; induction e generalizing Γ₂ <;> simp_all only [renExpr, Expr.renameM, liftRen_bridge]

theorem renComp_eq_renameM {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T} :
    ∀ {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O0 I0 Γ₁ t),
      renComp f c = c.renameM (fun ⦃_⦄ v => f v) := by
  intro Γ₁ Γ₂ t f c; induction c generalizing Γ₂ <;> simp_all only [renComp, Comp.renameM, renExpr_eq_renameM, liftRen_bridge]

/-- `SessOK` rule for `wkTop1CompH c` (`[a] → (a :: Γ)`). -/
theorem wkTop1CompH_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {Pa : a.denote → Prop} {Qa : a.denote → t.denote → Prop} {P : Env (a :: Γ) → Prop} {Bc : ℕ}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) [a] t}
    (hc : SessOK w (aEnc ℓ Pt) A WD (fun ρ₀ => Pa (envHd ρ₀)) (liftSessReC C K Dh encPt encT decT lam I hw0 c)
      (fun ρ₀ y => Qa (envHd ρ₀) y) Bc)
    (hP : ∀ ρ, P ρ → Pa (envHd ρ)) : SessOK w (aEnc ℓ Pt) A WD P
      (liftSessReC C K Dh encPt encT decT lam I hw0 (wkTop1CompH c))
      (fun ρ y => Qa (envHd ρ) y) Bc := by
  dsimp only [wkTop1CompH]
  rw [liftSessReC_renameM]
  exact hc.renameM _ fun ρ hp hρ => by
    rcases ρ with (_ | ⟨x, tl⟩)
    refine ⟨.cons x .nil, hP (.cons x tl) hp, ⟨hρ.1, trivial⟩, ?_, fun y hy => hy⟩
    intro u v
    cases v with
    | zero => rfl
    | succ v' => exact nomatch v'

/-- `SessOK` rule for `renComp singletonWk c` (`[a] → (a :: Γ)`). -/
theorem singletonWk_renComp_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {Pa : a.denote → Prop} {Qa : a.denote → t.denote → Prop} {P : Env (a :: Γ) → Prop} {Bc : ℕ}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) [a] t}
    (hc : SessOK w (aEnc ℓ Pt) A WD (fun ρ₀ => Pa (envHd ρ₀)) (liftSessReC C K Dh encPt encT decT lam I hw0 c)
      (fun ρ₀ y => Qa (envHd ρ₀) y) Bc)
    (hP : ∀ ρ, P ρ → Pa (envHd ρ)) : SessOK w (aEnc ℓ Pt) A WD P
      (liftSessReC C K Dh encPt encT decT lam I hw0 (renComp singletonWk c))
      (fun ρ y => Qa (envHd ρ) y) Bc := by
  have heq : renComp (Γ₂ := a :: Γ) singletonWk c = wkTop1CompH c := by
    rw [renComp_eq_renameM]
    dsimp only [wkTop1CompH]
    congr 1; funext u v
    cases v with
    | zero => rfl
    | succ v' => exact nomatch v'
  rw [heq]
  exact wkTop1CompH_sessOK hc hP

end HeadroomAndShapes

/-! ## §3. Compositional `liftSessReC` / `liftSessReE`, Op-Free & No-Grow Walkers -/

section CompositionalCombinators

section AutoVars

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lReE" => liftSessReE C K Dh encPt encT decT lam I
local notation "lReC" => liftSessReC C K Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sTblL" => sessTblL ℓ Pt W C K Dh encPt encT decT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem lReC_eq_of_liftC {hw0 : 0 < w} {Γ : List (Ty (sSig))} {t : Ty (sSig)}
    (c₁ : Comp (aSessOps) (withAtomicSmp I) Γ t)
    (c₂ : Comp (aSessOps) (withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Γ t)
    (hc : (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) c₁ :
      Comp (aSessOps) (withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Γ t) = c₂)
    (h₂ : noSamp (J := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) isSamplePt c₂ = true) :
    lReC hw0 c₁ = reSampC (sReFn hw0) (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) c₂ h₂) :=
  congrArg (reSampC _) (dropSamplePtC_eq_poly (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) hc _ h₂)

private theorem dropReSamp_renameM_poly {hw0 : 0 < w} {Γ Δ : List (Ty (sSig))} {t : Ty (sSig)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (aSessOps) (withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Γ t)
    (hc : noSamp isSamplePt c = true) (hns : noSamp isSamplePt (c.renameM ξ) = true) :
    reSampC (sReFn hw0) (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) (c.renameM ξ) hns) =
      (reSampC (sReFn hw0) (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) c hc)).renameM ξ := by
  rw [dropSamplePtC_renameM_poly (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) ξ c hc hns, reSampC_renameM_poly]

private theorem liftSessReE_unary_poly_sessOK {hw0 : 0 < w}
    {A : AnsPred (reSampI (sBaseI) (sReFn hw0))} {WD : SiteD (aSessOps) (reSampI (sBaseI) (sReFn hw0))}
    {Γ : List (Ty (sSig))} {a t : Ty (sSig)} {P : Env Γ → Prop}
    {e : Expr (aSessOps) Γ a} {wrap : Expr (aSessOps) Γ t} {ret0 : Expr (aSessOps) (a :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Qt : Env Γ → t.denote → Prop} {Ba : ℕ}
    (ha : SOKw A WD P (lReE hw0 e) Qa Ba)
    (hqEq : qFree (sTblL) wrap = qFree (sTblL) e)
    (hLift : qFree (sTblL) wrap = false →
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret wrap) :
        Comp (aSessOps) (withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Γ t) =
        .bind (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret e)) (.ret ret0))
    (hFits : ∀ ρ, exprFitsW w (sEnc) e ρ → exprFitsW w (sEnc) wrap ρ)
    (hWork : ∀ ρ, exprWork WD.f wrap ρ ≤ exprWork WD.f e ρ)
    (hPost : ∀ ρ, Qa ρ (e.eval ρ) → Qt ρ (wrap.eval ρ))
    (hRet0 : SOKw A WD (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (.ret ret0) (fun ρ' y => Qt (envTl ρ') y) 0) :
    SOKw A WD P (lReE hw0 wrap) Qt Ba := by
  by_cases hq : qFree (sTblL) wrap = true
  · rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 wrap hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 e (hqEq ▸ hq)] at ha
    exact SessOK.ret A WD (fun ρ hp hρ => hFits ρ (ha.fits ρ hp hρ))
      (fun ρ hp hρ => hPost ρ (ha.post ρ hp hρ (e.eval ρ) (pure_mem_gsupp_poly _)))
      (fun ρ hp hρ => (hWork ρ).trans (ha.dyn ρ hp hρ))
  · change SOKw A WD P (lReC hw0 (.ret wrap)) Qt Ba
    rw [lReC_eq_of_liftC (.ret wrap) _ (hLift (Bool.eq_false_iff.mpr hq))
      (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret e), rfl⟩)]
    exact (SessOK.bind ha hRet0) <~ (Nat.add_zero Ba).le

/-- Relational `SessOK` rule for `liftSessReC … (.ite b c d)` propagating `Qb ρ true`/`false`. -/
theorem liftSessReC_ite_rel_sessOK {hw0 : 0 < w}
    {A : AnsPred (reSampI (sBaseI) (sReFn hw0))} {WD : SiteD (aSessOps) (reSampI (sBaseI) (sReFn hw0))}
    {Γ : List (Ty (sSig))} {t : Ty (sSig)} {P : Env Γ → Prop}
    {b : Expr (aSessOps) Γ .bool} {c d : Comp (aSessOps) (withAtomicSmp I) Γ t}
    {Qb : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop} {Bb Bbody : ℕ}
    (hb : SOKw A WD P (lReE hw0 b) Qb Bb)
    (hc : SOKw A WD (fun ρ => P ρ ∧ Qb ρ true) (lReC hw0 c) Q Bbody)
    (hd : SOKw A WD (fun ρ => P ρ ∧ Qb ρ false) (lReC hw0 d) Q Bbody) :
    SOKw A WD P (lReC hw0 (.ite b c d)) Q (Bb + Bbody) := by
  by_cases hq : qFree (sTblL) b = true
  · rw [liftSessReC_ite_qFree C K Dh encPt encT decT lam I hw0 b c d hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 b hq] at hb
    exact sessOK_of_envFitsW (SessOK.ite (fun ρ ⟨hp, _⟩ hρ => ⟨hb.fits ρ hp hρ, hb.dyn ρ hp hρ⟩)
      (hc.conseq (fun ρ ⟨⟨hp, hρ⟩, ht⟩ => ⟨hp, ht ▸ hb.post ρ hp hρ (b.eval ρ) (pure_mem_gsupp_poly _)⟩) (fun _ _ _ h => h) le_rfl)
      (hd.conseq (fun ρ ⟨⟨hp, hρ⟩, hf⟩ => ⟨hp, hf ▸ hb.post ρ hp hρ (b.eval ρ) (pure_mem_gsupp_poly _)⟩) (fun _ _ _ h => h) le_rfl))
  · let ξ : ∀ ⦃u⦄, Var Γ u → Var (.bool :: Γ) u := fun ⦃_⦄ v => .succ v
    let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    let lb : Comp _ J0 Γ .bool := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret b)
    let lc : Comp _ J0 Γ t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) c
    let ld : Comp _ J0 Γ t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) d
    have hnsc : noSamp (J := J0) isSamplePt (lc.renameM ξ) = true := (noSamp_renameM_poly (J := J0) isSamplePt ξ lc).trans (noSamplePt_liftC W I (sTblL) c)
    have hnsd : noSamp (J := J0) isSamplePt (ld.renameM ξ) = true := (noSamp_renameM_poly (J := J0) isSamplePt ξ ld).trans (noSamplePt_liftC W I (sTblL) d)
    have heq : lReC hw0 (.ite b c d) = .bind (lReE hw0 b) (.ite (.var .zero) ((lReC hw0 c).renameM ξ) ((lReC hw0 d).renameM ξ)) :=
      (lReC_eq_of_liftC (.ite b c d) (.bind lb (.ite (.var .zero) (lc.renameM ξ) (ld.renameM ξ)))
        (by dsimp only [lb, lc, ld, liftC, Comp.wk1]; rw [Bool.eq_false_iff.mpr hq]; rfl)
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret b), Bool.and_eq_true_iff.mpr ⟨hnsc, hnsd⟩⟩)).trans
        (congrArg (Comp.bind _) (congrArg₂ (Comp.ite (.var .zero))
          (dropReSamp_renameM_poly ξ lc (noSamplePt_liftC W I (sTblL) c) hnsc)
          (dropReSamp_renameM_poly ξ ld (noSamplePt_liftC W I (sTblL) d) hnsd)))
    rw [heq]
    have ren := fun {x : Comp (aSessOps) (withAtomicSmp I) Γ t} (val : Bool) (hx : SOKw A WD (fun ρ => P ρ ∧ Qb ρ val) (lReC hw0 x) Q Bbody) =>
      hx.renameM ξ (P' := fun ρ' : Env (.bool :: Γ) => (P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) ∧ (Expr.var (O := aSessOps) .zero).eval ρ' = val)
        (Q' := fun ρ' y => Q (envTl ρ') y) fun ρ' hp' hρ' => by
          rcases ρ' with (_ | ⟨vb, ρ₀⟩); have hvb : vb = val := hp'.2; subst hvb
          exact ⟨ρ₀, hp'.1, hρ'.2, fun _ _ => rfl, fun _ hy => hy⟩
    exact (SessOK.bind (Qb := Q) hb (SessOK.ite (b := .var .zero) (Bb := 0) (fun _ _ _ => ⟨trivial, le_rfl⟩) (ren true hc) (ren false hd))) <~ (by omega)

/-- Relational `SessOK` rule for `liftSessReC … (.caseOpt e n s)` propagating `Qe ρ none`/`some`. -/
theorem liftSessReC_caseOpt_rel_sessOK {hw0 : 0 < w}
    {A : AnsPred (reSampI (sBaseI) (sReFn hw0))} {WD : SiteD (aSessOps) (reSampI (sBaseI) (sReFn hw0))}
    {Γ : List (Ty (sSig))} {a u : Ty (sSig)} {P : Env Γ → Prop}
    {e : Expr (aSessOps) Γ (.opt a)} {n : Comp (aSessOps) (withAtomicSmp I) Γ u}
    {s : Comp (aSessOps) (withAtomicSmp I) (a :: Γ) u}
    {Qe : Env Γ → Option a.denote → Prop} {Q : Env Γ → u.denote → Prop} {Be Bbody : ℕ}
    (he : SOKw A WD P (lReE hw0 e) Qe Be)
    (hn : SOKw A WD (fun ρ => P ρ ∧ Qe ρ none) (lReC hw0 n) Q Bbody)
    (hs : SOKw A WD (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ'))) (lReC hw0 s) (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SOKw A WD P (lReC hw0 (.caseOpt e n s)) Q (Be + Bbody) := by
  by_cases hq : qFree (sTblL) e = true
  · rw [liftSessReC_caseOpt_qFree C K Dh encPt encT decT lam I hw0 e n s hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 e hq] at he
    exact sessOK_of_envFitsW (SessOK.caseOpt (Qa := fun ρ x => Qe ρ (some x))
      (fun ρ ⟨hp, _⟩ hρ => ⟨he.fits ρ hp hρ, he.dyn ρ hp hρ, fun x hx => hx ▸ he.post ρ hp hρ (e.eval ρ) (pure_mem_gsupp_poly _)⟩)
      (hn.conseq (fun ρ ⟨⟨hp, hρ⟩, h0⟩ => ⟨hp, h0 ▸ he.post ρ hp hρ (e.eval ρ) (pure_mem_gsupp_poly _)⟩) (fun _ _ _ h => h) le_rfl)
      (hs.conseq (fun ρ' ⟨⟨hp, _⟩, h1⟩ => ⟨hp, h1⟩) (fun _ _ _ h => h) le_rfl))
  · let ξn : ∀ ⦃v⦄, Var Γ v → Var (.opt a :: Γ) v := fun ⦃_⦄ v => .succ v
    let ξs : ∀ ⦃v⦄, Var (a :: Γ) v → Var (a :: .opt a :: Γ) v := liftRen ξn
    let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    let le : Comp _ J0 Γ (.opt a) := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret e)
    let ln : Comp _ J0 Γ u := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) n
    let ls : Comp _ J0 (a :: Γ) u := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) s
    have hnsn : noSamp (J := J0) isSamplePt (ln.renameM ξn) = true := (noSamp_renameM_poly (J := J0) isSamplePt ξn ln).trans (noSamplePt_liftC W I (sTblL) n)
    have hnss : noSamp (J := J0) isSamplePt (ls.renameM ξs) = true := (noSamp_renameM_poly (J := J0) isSamplePt ξs ls).trans (noSamplePt_liftC W I (sTblL) s)
    have heq : lReC hw0 (.caseOpt e n s) = .bind (lReE hw0 e) (.caseOpt (.var .zero) ((lReC hw0 n).renameM ξn) ((lReC hw0 s).renameM ξs)) :=
      (lReC_eq_of_liftC (.caseOpt e n s) (.bind le (.caseOpt (.var .zero) (ln.renameM ξn) (ls.renameM ξs)))
        (by dsimp only [le, ln, ls, ξs, ξn, liftC, Comp.wk1]; rw [Bool.eq_false_iff.mpr hq]; rfl)
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret e), Bool.and_eq_true_iff.mpr ⟨hnsn, hnss⟩⟩)).trans
        (congrArg (Comp.bind _) (congrArg₂ (Comp.caseOpt (.var .zero))
          (dropReSamp_renameM_poly ξn ln (noSamplePt_liftC W I (sTblL) n) hnsn)
          (dropReSamp_renameM_poly ξs ls (noSamplePt_liftC W I (sTblL) s) hnss)))
    rw [heq]
    have hn' := hn.renameM ξn (P' := fun ρ' : Env (.opt a :: Γ) => (P (envTl ρ') ∧ Qe (envTl ρ') (envHd ρ')) ∧ (Expr.var (O := aSessOps) .zero).eval ρ' = none)
      (Q' := fun ρ' y => Q (envTl ρ') y) fun ρ' hp' hρ' => by
        rcases ρ' with (_ | ⟨ve, ρ₀⟩); have hve : ve = none := hp'.2; subst hve; exact ⟨ρ₀, hp'.1, hρ'.2, fun _ _ => rfl, fun _ hy => hy⟩
    have hs' := hs.renameM ξs (P' := fun ρ'' : Env (a :: .opt a :: Γ) => (P (envTl (envTl ρ'')) ∧ Qe (envTl (envTl ρ'')) (envHd (envTl ρ''))) ∧ Qe (envTl (envTl ρ'')) (some (envHd ρ'')))
      (Q' := fun ρ'' y => Q (envTl (envTl ρ'')) y) fun ρ'' hp'' hρ'' => by
        rcases ρ'' with (_ | ⟨vx, _ | ⟨_, ρ₀⟩⟩); exact ⟨.cons vx ρ₀, ⟨hp''.1.1, hp''.2⟩, ⟨hρ''.1, hρ''.2.2⟩, fun _ v => by cases v <;> rfl, fun _ hy => hy⟩
    exact (SessOK.bind (Qb := Q) he (SessOK.caseOpt (e := .var .zero) (Qa := fun ρ' x => Qe (envTl ρ') (some x)) (Be := 0)
      (fun ρ' hp' _ => ⟨trivial, le_rfl, fun x hx => by rcases ρ' with (_ | ⟨ve, _⟩); have hve : ve = some x := hx; subst hve; exact hp'.2⟩)
      hn' hs')) <~ (by omega)

theorem liftSessReC_ite_sessOK {hw0 : 0 < w}
    {A : AnsPred (reSampI (sBaseI) (sReFn hw0))} {WD : SiteD (aSessOps) (reSampI (sBaseI) (sReFn hw0))}
    {Γ : List (Ty (sSig))} {t : Ty (sSig)} {P : Env Γ → Prop}
    {b : Expr (aSessOps) Γ .bool} {c d : Comp (aSessOps) (withAtomicSmp I) Γ t}
    {Q : Env Γ → t.denote → Prop} {Bb Bbody : ℕ}
    (hb : SOKw A WD P (lReE hw0 b) (fun _ _ => True) Bb)
    (hc : SOKw A WD P (lReC hw0 c) Q Bbody) (hd : SOKw A WD P (lReC hw0 d) Q Bbody) :
    SOKw A WD P (lReC hw0 (.ite b c d)) Q (Bb + Bbody) :=
  liftSessReC_ite_rel_sessOK hb
    (hc.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl) (hd.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)

/-- Compositional `SessOK` rule for `liftSessReC … (.caseOpt e n s)` (unconditional in `qFree e`). -/
theorem liftSessReC_caseOpt_sessOK {hw0 : 0 < w}
    {A : AnsPred (reSampI (sBaseI) (sReFn hw0))} {WD : SiteD (aSessOps) (reSampI (sBaseI) (sReFn hw0))}
    {Γ : List (Ty (sSig))} {a t : Ty (sSig)} {P : Env Γ → Prop}
    {e : Expr (aSessOps) Γ (.opt a)} {n : Comp (aSessOps) (withAtomicSmp I) Γ t}
    {s : Comp (aSessOps) (withAtomicSmp I) (a :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : SOKw A WD P (lReE hw0 e) (fun ρ y => ∀ x, y = some x → Qa ρ x) Be)
    (hn : SOKw A WD P (lReC hw0 n) Q Bbody)
    (hs : SOKw A WD (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (lReC hw0 s) (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SOKw A WD P (lReC hw0 (.caseOpt e n s)) Q (Be + Bbody) :=
  liftSessReC_caseOpt_rel_sessOK he
    (hn.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hs.conseq (fun _ ⟨hp, hq⟩ => ⟨hp, hq _ rfl⟩) (fun _ _ _ h => h) le_rfl)

theorem liftSessReE_not_sessOK {hw0 : 0 < w}
    {A : AnsPred (reSampI (sBaseI) (sReFn hw0))} {WD : SiteD (aSessOps) (reSampI (sBaseI) (sReFn hw0))}
    {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
    {a : Expr (aSessOps) Γ .bool} {Q : Env Γ → Bool → Prop} {Ba : ℕ}
    (ha : SOKw A WD P (lReE hw0 a) (fun ρ b => Q ρ (!b)) Ba) :
    SOKw A WD P (lReE hw0 (.not a)) Q Ba :=
  liftSessReE_unary_poly_sessOK ha rfl (fun hqf => by dsimp only [liftC, liftE, guardQ]; rw [hqf]; rfl)
    (fun _ h => h) (fun _ => le_rfl) (fun _ h => h)
    (SessOK.ret A WD (e := .not (.var .zero)) (B := 0) (fun _ _ _ => trivial) (fun ρ' hp' _ => by rcases ρ' with (_ | ⟨_, _⟩); exact hp'.2) (fun _ _ _ => le_rfl))

theorem liftSessReE_inl_sessOK {hw0 : 0 < w}
    {A : AnsPred (reSampI (sBaseI) (sReFn hw0))} {WD : SiteD (aSessOps) (reSampI (sBaseI) (sReFn hw0))}
    {Γ : List (Ty (sSig))} {t₁ t₂ : Ty (sSig)} {P : Env Γ → Prop}
    {a : Expr (aSessOps) Γ t₁} {Qa : Env Γ → t₁.denote → Prop} {Ba : ℕ}
    (ha : SOKw A WD P (lReE hw0 a) Qa Ba) :
    SOKw A WD P (lReE hw0 (.inl (u := t₂) a)) (fun ρ s => ∃ x, s = .inl x ∧ Qa ρ x) Ba :=
  liftSessReE_unary_poly_sessOK ha rfl (fun hqf => by dsimp only [liftC, liftE, guardQ]; rw [hqf]; rfl)
    (fun _ h => h) (fun _ => le_rfl) (fun _ h => ⟨_, rfl, h⟩)
    (SessOK.ret A WD (e := .inl (u := t₂) (.var .zero)) (B := 0) (fun _ _ _ => trivial) (fun ρ' hp' _ => by rcases ρ' with (_ | ⟨x, _⟩); exact ⟨x, rfl, hp'.2⟩) (fun _ _ _ => le_rfl))

theorem liftSessReE_inr_sessOK {hw0 : 0 < w}
    {A : AnsPred (reSampI (sBaseI) (sReFn hw0))} {WD : SiteD (aSessOps) (reSampI (sBaseI) (sReFn hw0))}
    {Γ : List (Ty (sSig))} {t₁ t₂ : Ty (sSig)} {P : Env Γ → Prop}
    {a : Expr (aSessOps) Γ t₂} {Qa : Env Γ → t₂.denote → Prop} {Ba : ℕ}
    (ha : SOKw A WD P (lReE hw0 a) Qa Ba) :
    SOKw A WD P (lReE hw0 (.inr (t := t₁) a)) (fun ρ s => ∃ y, s = .inr y ∧ Qa ρ y) Ba :=
  liftSessReE_unary_poly_sessOK ha rfl (fun hqf => by dsimp only [liftC, liftE, guardQ]; rw [hqf]; rfl)
    (fun _ h => h) (fun _ => le_rfl) (fun _ h => ⟨_, rfl, h⟩)
    (SessOK.ret A WD (e := .inr (t := t₁) (.var .zero)) (B := 0) (fun _ _ _ => trivial) (fun ρ' hp' _ => by rcases ρ' with (_ | ⟨y, _⟩); exact ⟨y, rfl, hp'.2⟩) (fun _ _ _ => le_rfl))

theorem liftSessReE_and_sessOK {hw0 : 0 < w}
    {A : AnsPred (reSampI (sBaseI) (sReFn hw0))} {WD : SiteD (aSessOps) (reSampI (sBaseI) (sReFn hw0))}
    {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
    {a b : Expr (aSessOps) Γ .bool} {Qa Qb : Env Γ → Bool → Prop} {Ba Bb : ℕ}
    (ha : SOKw A WD P (lReE hw0 a) Qa Ba) (hb : SOKw A WD P (lReE hw0 b) Qb Bb) :
    SOKw A WD P (lReE hw0 (.and a b)) (fun ρ v => ∃ va vb, v = (va && vb) ∧ Qa ρ va ∧ Qb ρ vb) (Ba + Bb) := by
  by_cases hq : qFree (sTblL) (.and a b) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hq
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 (.and a b) hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 a hqa] at ha
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 b hqb] at hb
    exact SessOK.ret A WD (fun ρ hp hρ => ⟨ha.fits ρ hp hρ, hb.fits ρ hp hρ⟩)
      (fun ρ hp hρ => ⟨a.eval ρ, b.eval ρ, rfl, ha.post ρ hp hρ _ (pure_mem_gsupp_poly _), hb.post ρ hp hρ _ (pure_mem_gsupp_poly _)⟩)
      (fun ρ hp hρ => Nat.add_le_add (ha.dyn ρ hp hρ) (hb.dyn ρ hp hρ))
  · let ξ : ∀ ⦃u⦄, Var Γ u → Var (.bool :: Γ) u := fun ⦃_⦄ v => .succ v
    let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    let la : Comp _ J0 Γ .bool := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret a)
    let lb : Comp _ J0 Γ .bool := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret b)
    have hnsb : noSamp (J := J0) isSamplePt (lb.renameM ξ) = true := (noSamp_renameM_poly (J := J0) isSamplePt ξ lb).trans (noSamplePt_liftC W I (sTblL) (.ret b))
    have heq : lReE hw0 (.and a b) = .bind (lReE hw0 a) (.bind ((lReE hw0 b).renameM ξ) (.ret (.and (.var (.succ .zero)) (.var .zero)))) :=
      (lReC_eq_of_liftC (.ret (.and a b)) (.bind la (.bind (lb.renameM ξ) (.ret (.and (.var (.succ .zero)) (.var .zero)))))
        (by dsimp only [la, lb, liftC, liftE, guardQ, Comp.wk1]; rw [Bool.eq_false_iff.mpr hq]; rfl)
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret a), Bool.and_eq_true_iff.mpr ⟨hnsb, rfl⟩⟩)).trans
        (congrArg (Comp.bind _) (congrArg (fun x => Comp.bind x _) (dropReSamp_renameM_poly ξ lb (noSamplePt_liftC W I (sTblL) (.ret b)) hnsb)))
    rw [heq]
    have hb' : SOKw A WD (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) ((lReE hw0 b).renameM ξ)
        (fun ρ' vb => Qa (envTl ρ') (envHd ρ') ∧ Qb (envTl ρ') vb) Bb :=
      hb.renameM ξ fun ρ' hp' hρ' => by rcases ρ' with (_ | ⟨_, ρ₀⟩); exact ⟨ρ₀, hp'.1, hρ'.2, fun _ _ => rfl, fun _ hvb => ⟨hp'.2, hvb⟩⟩
    exact (SessOK.bind ha (SessOK.bind hb' (SessOK.ret A WD (e := .and (.var (.succ .zero)) (.var .zero)) (B := 0)
      (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ'' hp'' _ => by rcases ρ'' with (_ | ⟨vb, _ | ⟨va, _⟩⟩); exact ⟨va, vb, rfl, hp''.2.1, hp''.2.2⟩) (fun _ _ _ => le_rfl)))) <~ (by omega)

theorem liftSessReE_ite_u_sessOK {hw0 : 0 < w}
    {A : AnsPred (reSampI (sBaseI) (sReFn hw0))} {WD : SiteD (aSessOps) (reSampI (sBaseI) (sReFn hw0))}
    {Γ : List (Ty (sSig))} {t : Ty (sSig)} {P : Env Γ → Prop}
    {c : Expr (aSessOps) Γ .bool} {a b : Expr (aSessOps) Γ t}
    {Qc : Env Γ → Bool → Prop} {Qa Qb : Env Γ → t.denote → Prop} {Bc Bbody : ℕ}
    (hc : SOKw A WD P (lReE hw0 c) Qc Bc)
    (ha : SOKw A WD P (lReE hw0 a) Qa Bbody) (hb : SOKw A WD P (lReE hw0 b) Qb Bbody) :
    SOKw A WD P (lReE hw0 (.ite c a b)) (fun ρ v => (Qc ρ true ∧ Qa ρ v) ∨ (Qc ρ false ∧ Qb ρ v)) (Bc + Bbody) := by
  by_cases hq : qFree (sTblL) (.ite c a b) = true
  · obtain ⟨⟨hqc, hqa⟩, hqb⟩ := (Bool.and_eq_true_iff.mp hq).imp_left Bool.and_eq_true_iff.mp
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 (.ite c a b) hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 c hqc] at hc
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 a hqa] at ha
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 b hqb] at hb
    exact SessOK.ret A WD
      (fun ρ hp hρ => ⟨hc.fits ρ hp hρ, by cases c.eval ρ <;> [exact hb.fits ρ hp hρ; exact ha.fits ρ hp hρ]⟩)
      (fun ρ hp hρ => by
        have hcp := hc.post ρ hp hρ (c.eval ρ) (pure_mem_gsupp_poly _)
        dsimp only [Expr.eval]; cases hcv : c.eval ρ <;> rw [hcv] at hcp
        · exact Or.inr ⟨hcp, hb.post ρ hp hρ _ (pure_mem_gsupp_poly _)⟩
        · exact Or.inl ⟨hcp, ha.post ρ hp hρ _ (pure_mem_gsupp_poly _)⟩)
      (fun ρ hp hρ => Nat.add_le_add (hc.dyn ρ hp hρ) (Nat.max_le.mpr ⟨ha.dyn ρ hp hρ, hb.dyn ρ hp hρ⟩))
  · let ξ : ∀ ⦃u⦄, Var Γ u → Var (.bool :: Γ) u := fun ⦃_⦄ v => .succ v
    let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    let lc : Comp _ J0 Γ .bool := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret c)
    let la : Comp _ J0 Γ t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret a)
    let lb : Comp _ J0 Γ t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret b)
    have hnsa : noSamp (J := J0) isSamplePt (la.renameM ξ) = true := (noSamp_renameM_poly (J := J0) isSamplePt ξ la).trans (noSamplePt_liftC W I (sTblL) (.ret a))
    have hnsb : noSamp (J := J0) isSamplePt (lb.renameM ξ) = true := (noSamp_renameM_poly (J := J0) isSamplePt ξ lb).trans (noSamplePt_liftC W I (sTblL) (.ret b))
    have heq : lReE hw0 (.ite c a b) = .bind (lReE hw0 c) (.ite (.var .zero) ((lReE hw0 a).renameM ξ) ((lReE hw0 b).renameM ξ)) :=
      (lReC_eq_of_liftC (.ret (.ite c a b)) (.bind lc (.ite (.var .zero) (la.renameM ξ) (lb.renameM ξ)))
        (by dsimp only [lc, la, lb, liftC, liftE, guardQ, Comp.wk1]; rw [Bool.eq_false_iff.mpr hq]; rfl)
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret c), Bool.and_eq_true_iff.mpr ⟨hnsa, hnsb⟩⟩)).trans
        (congrArg (Comp.bind _) (congrArg₂ (Comp.ite (.var .zero))
          (dropReSamp_renameM_poly ξ la (noSamplePt_liftC W I (sTblL) (.ret a)) hnsa)
          (dropReSamp_renameM_poly ξ lb (noSamplePt_liftC W I (sTblL) (.ret b)) hnsb)))
    rw [heq]
    have ha' := ha.renameM ξ (P' := fun ρ' : Env (.bool :: Γ) => (P (envTl ρ') ∧ Qc (envTl ρ') (envHd ρ')) ∧ (Expr.var (O := aSessOps) .zero).eval ρ' = true)
      (Q' := fun ρ' v => (Qc (envTl ρ') true ∧ Qa (envTl ρ') v) ∨ (Qc (envTl ρ') false ∧ Qb (envTl ρ') v)) fun ρ' hp' hρ' => by
        rcases ρ' with (_ | ⟨vb, ρ₀⟩); have hvb : vb = true := hp'.2; subst hvb; exact ⟨ρ₀, hp'.1.1, hρ'.2, fun _ _ => rfl, fun _ hv => Or.inl ⟨hp'.1.2, hv⟩⟩
    have hb' := hb.renameM ξ (P' := fun ρ' : Env (.bool :: Γ) => (P (envTl ρ') ∧ Qc (envTl ρ') (envHd ρ')) ∧ (Expr.var (O := aSessOps) .zero).eval ρ' = false)
      (Q' := fun ρ' v => (Qc (envTl ρ') true ∧ Qa (envTl ρ') v) ∨ (Qc (envTl ρ') false ∧ Qb (envTl ρ') v)) fun ρ' hp' hρ' => by
        rcases ρ' with (_ | ⟨vb, ρ₀⟩); have hvb : vb = false := hp'.2; subst hvb; exact ⟨ρ₀, hp'.1.1, hρ'.2, fun _ _ => rfl, fun _ hv => Or.inr ⟨hp'.1.2, hv⟩⟩
    exact (SessOK.bind hc (SessOK.ite (b := .var .zero) (Bb := 0) (fun _ _ _ => ⟨trivial, le_rfl⟩) ha' hb')) <~ (by omega)

theorem liftSessReE_orE_sessOK {hw0 : 0 < w}
    {A : AnsPred (reSampI (sBaseI) (sReFn hw0))} {WD : SiteD (aSessOps) (reSampI (sBaseI) (sReFn hw0))}
    {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
    {a b : Expr (aSessOps) Γ .bool} {Qa Qb : Env Γ → Bool → Prop} {Ba Bb : ℕ}
    (ha : SOKw A WD P (lReE hw0 a) Qa Ba) (hb : SOKw A WD P (lReE hw0 b) Qb Bb) :
    SOKw A WD P (lReE hw0 (orE a b)) (fun ρ v => (v = true ∧ Qa ρ true) ∨ (Qa ρ false ∧ Qb ρ v)) (Ba + Bb) := by
  dsimp only [orE]
  have htrue : SOKw A WD P (lReE hw0 (.bool true)) (fun _ v => v = true) Bb := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => Nat.zero_le _)
  exact (liftSessReE_ite_u_sessOK ha htrue hb).conseq (fun _ h => h) (fun _ _ _ h => h.imp_left fun ⟨h1, h2⟩ => ⟨h2, h1⟩) le_rfl

theorem liftSessReE_tset_sessOK {hw0 : 0 < w}
    {A : AnsPred (reSampI (sBaseI) (sReFn hw0))} {WD : SiteD (aSessOps) (reSampI (sBaseI) (sReFn hw0))}
    {Γ : List (Ty (sSig))} {t : Ty (sSig)} {P : Env Γ → Prop}
    {m : Expr (aSessOps) Γ (.tbl t)} {i : Expr (aSessOps) Γ .nat} {a : Expr (aSessOps) Γ t}
    {Qm : Env Γ → (ℕ → t.denote) → Prop} {Qi : Env Γ → ℕ → Prop} {Qa : Env Γ → t.denote → Prop} {Bm Bi Ba : ℕ}
    (hm : SOKw A WD P (lReE hw0 m) Qm Bm) (hi : SOKw A WD P (lReE hw0 i) Qi Bi) (ha : SOKw A WD P (lReE hw0 a) Qa Ba) :
    SOKw A WD P (lReE hw0 (.tset m i a))
      (fun ρ tbl' => ∃ m₀ k v, tbl' = (fun j => if j = k then v else m₀ j) ∧ Qm ρ m₀ ∧ Qi ρ k ∧ Qa ρ v) (Bm + Bi + Ba) := by
  by_cases hq : qFree (sTblL) (.tset m i a) = true
  · obtain ⟨⟨hqm, hqi⟩, hqa⟩ := (Bool.and_eq_true_iff.mp hq).imp_left Bool.and_eq_true_iff.mp
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 (.tset m i a) hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 m hqm] at hm
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 i hqi] at hi
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 a hqa] at ha
    exact SessOK.ret A WD (fun ρ hp hρ => ⟨hm.fits ρ hp hρ, hi.fits ρ hp hρ, ha.fits ρ hp hρ⟩)
      (fun ρ hp hρ => ⟨m.eval ρ, i.eval ρ, a.eval ρ, rfl, hm.post ρ hp hρ _ (pure_mem_gsupp_poly _), hi.post ρ hp hρ _ (pure_mem_gsupp_poly _), ha.post ρ hp hρ _ (pure_mem_gsupp_poly _)⟩)
      (fun ρ hp hρ => Nat.add_le_add (Nat.add_le_add (hm.dyn ρ hp hρ) (hi.dyn ρ hp hρ)) (ha.dyn ρ hp hρ))
  · let ξ₁ : ∀ ⦃u⦄, Var Γ u → Var (.tbl t :: Γ) u := fun ⦃_⦄ v => .succ v
    let ξ₂ : ∀ ⦃u⦄, Var Γ u → Var (.nat :: .tbl t :: Γ) u := fun ⦃_⦄ v => .succ (.succ v)
    let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    let lm : Comp _ J0 Γ (.tbl t) := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret m)
    let li : Comp _ J0 Γ .nat := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret i)
    let la : Comp _ J0 Γ t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret a)
    have hnsi : noSamp (J := J0) isSamplePt (li.renameM ξ₁) = true := (noSamp_renameM_poly (J := J0) isSamplePt ξ₁ li).trans (noSamplePt_liftC W I (sTblL) (.ret i))
    have hnsa : noSamp (J := J0) isSamplePt (la.renameM ξ₂) = true := (noSamp_renameM_poly (J := J0) isSamplePt ξ₂ la).trans (noSamplePt_liftC W I (sTblL) (.ret a))
    have heq : lReE hw0 (.tset m i a) = .bind (lReE hw0 m) (.bind ((lReE hw0 i).renameM ξ₁) (.bind ((lReE hw0 a).renameM ξ₂) (.ret (.tset (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero))))) :=
      (lReC_eq_of_liftC (.ret (.tset m i a)) (.bind lm (.bind (li.renameM ξ₁) (.bind (la.renameM ξ₂) (.ret (.tset (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero))))))
        (by dsimp only [lm, li, la, liftC, liftE, guardQ, Comp.wk1, Comp.wk2]; rw [Bool.eq_false_iff.mpr hq]; rfl)
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret m), Bool.and_eq_true_iff.mpr ⟨hnsi, Bool.and_eq_true_iff.mpr ⟨hnsa, rfl⟩⟩⟩)).trans
        (congrArg (Comp.bind _) (congrArg₂ Comp.bind
          (dropReSamp_renameM_poly ξ₁ li (noSamplePt_liftC W I (sTblL) (.ret i)) hnsi)
          (congrArg (fun x => Comp.bind x _) (dropReSamp_renameM_poly ξ₂ la (noSamplePt_liftC W I (sTblL) (.ret a)) hnsa))))
    rw [heq]
    have hi' := hi.renameM ξ₁ (P' := fun ρ₁ => P (envTl ρ₁) ∧ Qm (envTl ρ₁) (envHd ρ₁))
      (Q' := fun ρ₁ vi => Qm (envTl ρ₁) (envHd ρ₁) ∧ Qi (envTl ρ₁) vi) fun ρ₁ hp₁ hρ₁ => by
        rcases ρ₁ with (_ | ⟨_, ρ₀⟩); exact ⟨ρ₀, hp₁.1, hρ₁.2, fun _ _ => rfl, fun _ hvi => ⟨hp₁.2, hvi⟩⟩
    have ha' := ha.renameM ξ₂ (P' := fun ρ₂ : Env (.nat :: .tbl t :: Γ) => (P (envTl (envTl ρ₂)) ∧ Qm (envTl (envTl ρ₂)) (envHd (envTl ρ₂))) ∧ (Qm (envTl (envTl ρ₂)) (envHd (envTl ρ₂)) ∧ Qi (envTl (envTl ρ₂)) (envHd ρ₂)))
      (Q' := fun ρ₂ va => Qm (envTl (envTl ρ₂)) (envHd (envTl ρ₂)) ∧ Qi (envTl (envTl ρ₂)) (envHd ρ₂) ∧ Qa (envTl (envTl ρ₂)) va) fun ρ₂ hp₂ hρ₂ => by
        rcases ρ₂ with (_ | ⟨_, _ | ⟨_, ρ₀⟩⟩); exact ⟨ρ₀, hp₂.1.1, hρ₂.2.2, fun _ _ => rfl, fun _ hva => ⟨hp₂.2.1, hp₂.2.2, hva⟩⟩
    exact (SessOK.bind hm (SessOK.bind hi' (SessOK.bind ha' (SessOK.ret A WD (e := .tset (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero)) (B := 0)
      (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ₃ hp₃ _ => by rcases ρ₃ with (_ | ⟨va, _ | ⟨vi, _ | ⟨vm, _⟩⟩⟩); exact ⟨vm, vi, va, rfl, hp₃.2.1, hp₃.2.2.1, hp₃.2.2.2⟩) (fun _ _ _ => le_rfl))))) <~ (by omega)

end AutoVars

private theorem list_sum_le_mul {xs : List ℕ} {B : ℕ} (h : ∀ x ∈ xs, x ≤ B) : xs.sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have h1 := h x List.mem_cons_self
      have h2 := ih fun y hy => h y (List.mem_cons_of_mem x hy)
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

private theorem gsupp_findML_some_true {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) {α : Type} (p : α → OracleComp (unifSpec + wireSpec I) Bool) :
    ∀ (xs : List α) (v : α),
      some v ∈ gsupp I A (findML p xs) → v ∈ xs ∧ true ∈ gsupp I A (p v)
  | [], _, h => by simp only [findML] at h; cases mem_gsupp_pure h
  | x :: xs, v, h => by
      simp only [findML] at h
      obtain ⟨b, hb, h⟩ := mem_gsupp_bind h
      cases b
      · obtain ⟨hm, ht⟩ := gsupp_findML_some_true A p xs v h
        exact ⟨List.mem_cons_of_mem x hm, ht⟩
      · cases mem_gsupp_pure h
        exact ⟨List.mem_cons_self, hb⟩


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseIM" => sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I
local notation "sReFnM" => sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w
local notation "lReEM" => liftSessReE C K_ml Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "aSessOpsM" => atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam
local notation "sTblLM" => sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

theorem liftSessReE_findB_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseIM) (sReFnM hw0))}
 {WD : SiteD (aSessOpsM)
 (reSampI (sBaseIM) (sReFnM hw0))}
 {Γ : List (Ty (sSig))} {a : Ty (sSig)}
 {P : Env Γ → Prop}
 (K cap : ℕ) (hK : Fits w K)
 {l : Expr (aSessOpsM) Γ (.list a)}
 {p : Expr (aSessOpsM) (a :: Γ) .bool}
 {Inv : Env Γ → a.denote → Prop} {Qp : Env (a :: Γ) → Bool → Prop} {Bl Bp : ℕ}
 (hl : SOKw A WD P (lReEM hw0 l) (fun ρ xs => (xs.take K).length ≤ cap ∧ ∀ x ∈ xs.take K, Inv ρ x) Bl)
 (hp : SOKw A WD (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') (envHd ρ')) (lReEM hw0 p) Qp Bp) :
    SOKw A WD P (lReEM hw0 (.findB K l p)) (fun ρ res => ∀ x, res = some x → Inv ρ x ∧ Qp (.cons x ρ) true)
      (Bl + cap * Bp) := by
  by_cases hq : qFree (sTblLM) (.findB K l p) = true
  · obtain ⟨hql, hqp⟩ := Bool.and_eq_true_iff.mp hq
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I hw0 (.findB K l p) hq]
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I hw0 l hql] at hl
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I hw0 p hqp] at hp
    have hElem : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → ∀ x ∈ (l.eval ρ).take K,
        (P ρ ∧ Inv ρ x) ∧ EnvFitsW w (sEnc) (.cons x ρ) := fun ρ hP hρ x hx =>
      ⟨⟨hP, (hl.post ρ hP hρ _ (pure_mem_gsupp_poly _)).2 x hx⟩,
       ⟨(exprFitsW_val w (sEnc) l ρ hρ (hl.fits ρ hP hρ)).2 x (List.mem_of_mem_take hx), hρ⟩⟩
    exact SessOK.ret A WD
      (fun ρ hP hρ => ⟨hK, hl.fits ρ hP hρ, fun x hx => let ⟨hp', hρ'⟩ := hElem ρ hP hρ x hx; hp.fits (.cons x ρ) hp' hρ'⟩)
      (fun ρ hP hρ x hx => by
        dsimp only [Expr.eval] at hx
        have hxTake : x ∈ (l.eval ρ).take K := List.mem_of_find?_eq_some hx
        have hpx : p.eval (.cons x ρ) = true := List.find?_some (p := fun y => p.eval (.cons y ρ)) hx
        let ⟨hp', hρ'⟩ := hElem ρ hP hρ x hxTake
        have hqp' := hp.post (.cons x ρ) hp' hρ' _ (pure_mem_gsupp_poly _)
        rw [hpx] at hqp'; exact ⟨hp'.2, hqp'⟩)
      (fun ρ hP hρ => by
        dsimp only [exprWork, loopX]
        refine Nat.add_le_add (hl.dyn ρ hP hρ) ((by
          simpa using list_sum_le_mul (xs := ((l.eval ρ).take K).map fun x => exprWork WD.f p (.cons x ρ)) (B := Bp)
            fun y hy => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; let ⟨hp', hρ'⟩ := hElem ρ hP hρ x hx; exact hp.dyn (.cons x ρ) hp' hρ' :
            (((l.eval ρ).take K).map fun x => exprWork WD.f p (.cons x ρ)).sum ≤ ((l.eval ρ).take K).length * Bp).trans
          (Nat.mul_le_mul_right Bp (hl.post ρ hP hρ _ (pure_mem_gsupp_poly _)).1)))
  · let ξ : ∀ ⦃u⦄, Var Γ u → Var (.list a :: Γ) u := fun ⦃_⦄ v => .succ v
    let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
    let ll : Comp _ J0 Γ (.list a) := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblLM) (ptStbl ℓ Pt W I) (.ret l)
    let lp : Comp _ J0 (a :: Γ) .bool := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblLM) (ptStbl ℓ Pt W I) (.ret p)
    have hnsp : noSamp (J := J0) isSamplePt (lp.renameM (liftRen ξ)) = true :=
      (noSamp_renameM_poly (J := J0) isSamplePt (liftRen ξ) lp).trans (noSamplePt_liftC W I (sTblLM) (.ret p))
    have heq : lReEM hw0 (.findB K l p) = .bind (lReEM hw0 l) (.findM K (.var .zero) ((lReEM hw0 p).renameM (liftRen ξ))) :=
      (lReC_eq_of_liftC (.ret (.findB K l p)) (.bind ll (.findM K (.var .zero) (lp.renameM (liftRen ξ))))
        (by dsimp only [ll, lp, liftC, liftE, guardQ]; rw [Bool.eq_false_iff.mpr hq]; rfl)
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblLM) (.ret l), hnsp⟩)).trans
        (congrArg (Comp.bind _) (congrArg (Comp.findM K (.var .zero)) (dropReSamp_renameM_poly (liftRen ξ) lp (noSamplePt_liftC W I (sTblLM) (.ret p)) hnsp)))
    rw [heq]
    let pRen := (lReEM hw0 p).renameM (liftRen ξ)
    have hp' : SOKw A WD (fun ρ'' : Env (a :: .list a :: Γ) => (P (envTl (envTl ρ'')) ∧ ((envHd (envTl ρ'')).take K).length ≤ cap ∧ ∀ x ∈ (envHd (envTl ρ'')).take K, Inv (envTl (envTl ρ'')) x) ∧ Inv (envTl (envTl ρ'')) (envHd ρ''))
        pRen (fun ρ'' b => Qp (.cons (envHd ρ'') (envTl (envTl ρ''))) b) Bp :=
      hp.renameM (liftRen ξ) fun ρ'' hp'' hρ'' => by
        rcases ρ'' with (_ | ⟨vx, _ | ⟨_, ρ₀⟩⟩); exact ⟨.cons vx ρ₀, ⟨hp''.1.1, hp''.2⟩, ⟨hρ''.1, hρ''.2.2⟩, fun _ v => by cases v <;> rfl, fun _ hb => hb⟩
    have hfind0 := SessOK.findM (P := fun ρ' : Env (.list a :: Γ) => P (envTl ρ') ∧ ((envHd ρ').take K).length ≤ cap ∧ ∀ x ∈ (envHd ρ').take K, Inv (envTl ρ') x)
      (Bl := 0) K cap (.var .zero) pRen (ElemOK := fun ρ' x => Inv (envTl ρ') x) hK
      (fun ρ' hp1 _ => by rcases ρ' with (_ | ⟨_, _⟩); exact ⟨trivial, le_rfl, hp1.2.1, hp1.2.2⟩) (hp' <~T le_rfl)
    exact (SessOK.bind hl (SessOK.mk hfind0.fits (fun ρ' hp1 hρ' res hres x hx => by
      subst hx; rcases ρ' with (_ | ⟨xs, ρ₀⟩)
      obtain ⟨hxTake, htrue⟩ := gsupp_findML_some_true A (fun y => wireEval pRen (.cons y (.cons xs ρ₀))) (xs.take K) x hres
      exact ⟨hp1.2.2 x hxTake, hp'.post (.cons x (.cons xs ρ₀)) ⟨hp1, hp1.2.2 x hxTake⟩ ⟨hρ'.1.2 x (List.mem_of_mem_take hxTake), hρ'⟩ true htrue⟩) hfind0.dyn)) <~ (by omega)

theorem liftSessReE_anyB_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseIM) (sReFnM hw0))}
 {WD : SiteD (aSessOpsM)
 (reSampI (sBaseIM) (sReFnM hw0))}
 {Γ : List (Ty (sSig))} {a : Ty (sSig)}
 {P : Env Γ → Prop}
 (K cap : ℕ) (hK : Fits w K)
 {l : Expr (aSessOpsM) Γ (.list a)}
 {p : Expr (aSessOpsM) (a :: Γ) .bool}
 {Inv : Env Γ → a.denote → Prop} {Bl Bp : ℕ}
 (hl : SOKw A WD P (lReEM hw0 l) (fun ρ xs => (xs.take K).length ≤ cap ∧ ∀ x ∈ xs.take K, Inv ρ x) Bl)
 (hp : SOKw A WD (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') (envHd ρ')) (lReEM hw0 p) (fun _ _ => True) Bp) :
    SOKw A WD P (lReEM hw0 (.anyB K l p))
      (fun _ _ => True) (Bl + cap * Bp) := by
  by_cases hq : qFree (sTblLM) (.anyB K l p) = true
  · obtain ⟨hql, hqp⟩ := Bool.and_eq_true_iff.mp hq
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I hw0 (.anyB K l p) hq]
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I hw0 l hql] at hl
    rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I hw0 p hqp] at hp
    have hElem : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → ∀ x ∈ (l.eval ρ).take K,
        (P ρ ∧ Inv ρ x) ∧ EnvFitsW w (sEnc) (.cons x ρ) := fun ρ hP hρ x hx =>
      ⟨⟨hP, (hl.post ρ hP hρ _ (pure_mem_gsupp_poly _)).2 x hx⟩,
       ⟨(exprFitsW_val w (sEnc) l ρ hρ (hl.fits ρ hP hρ)).2 x (List.mem_of_mem_take hx), hρ⟩⟩
    exact SessOK.ret A WD
      (fun ρ hP hρ => ⟨hK, hl.fits ρ hP hρ, fun x hx => let ⟨hp', hρ'⟩ := hElem ρ hP hρ x hx; hp.fits (.cons x ρ) hp' hρ'⟩)
      (fun _ _ _ => trivial)
      (fun ρ hP hρ => by
        dsimp only [exprWork, loopX]
        refine Nat.add_le_add (hl.dyn ρ hP hρ) ((by
          simpa using list_sum_le_mul (xs := ((l.eval ρ).take K).map fun x => exprWork WD.f p (.cons x ρ)) (B := Bp)
            fun y hy => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; let ⟨hp', hρ'⟩ := hElem ρ hP hρ x hx; exact hp.dyn (.cons x ρ) hp' hρ' :
            (((l.eval ρ).take K).map fun x => exprWork WD.f p (.cons x ρ)).sum ≤ ((l.eval ρ).take K).length * Bp).trans
          (Nat.mul_le_mul_right Bp (hl.post ρ hP hρ _ (pure_mem_gsupp_poly _)).1)))
  · let ξ : ∀ ⦃u⦄, Var Γ u → Var (.list a :: Γ) u := fun ⦃_⦄ v => .succ v
    let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
    let ll : Comp _ J0 Γ (.list a) := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblLM) (ptStbl ℓ Pt W I) (.ret l)
    let lp : Comp _ J0 (a :: Γ) .bool := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblLM) (ptStbl ℓ Pt W I) (.ret p)
    have hnsp : noSamp (J := J0) isSamplePt (lp.renameM (liftRen ξ)) = true :=
      (noSamp_renameM_poly (J := J0) isSamplePt (liftRen ξ) lp).trans (noSamplePt_liftC W I (sTblLM) (.ret p))
    have heq : lReEM hw0 (.anyB K l p) = .bind (lReEM hw0 l) (.anyM K (.var .zero) ((lReEM hw0 p).renameM (liftRen ξ))) :=
      (lReC_eq_of_liftC (.ret (.anyB K l p)) (.bind ll (.anyM K (.var .zero) (lp.renameM (liftRen ξ))))
        (by dsimp only [ll, lp, liftC, liftE, guardQ]; rw [Bool.eq_false_iff.mpr hq]; rfl)
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblLM) (.ret l), hnsp⟩)).trans
        (congrArg (Comp.bind _) (congrArg (Comp.anyM K (.var .zero)) (dropReSamp_renameM_poly (liftRen ξ) lp (noSamplePt_liftC W I (sTblLM) (.ret p)) hnsp)))
    rw [heq]
    have hp' := hp.renameM (liftRen ξ) (P' := fun ρ'' : Env (a :: .list a :: Γ) => (P (envTl (envTl ρ'')) ∧ ((envHd (envTl ρ'')).take K).length ≤ cap ∧ ∀ x ∈ (envHd (envTl ρ'')).take K, Inv (envTl (envTl ρ'')) x) ∧ Inv (envTl (envTl ρ'')) (envHd ρ''))
      (Q' := fun _ _ => True) fun ρ'' hp'' hρ'' => by
        rcases ρ'' with (_ | ⟨vx, _ | ⟨_, ρ₀⟩⟩); exact ⟨.cons vx ρ₀, ⟨hp''.1.1, hp''.2⟩, ⟨hρ''.1, hρ''.2.2⟩, fun _ v => by cases v <;> rfl, fun _ _ => trivial⟩
    exact (SessOK.bind (Qb := fun _ _ => True) hl (SessOK.anyM (Bl := 0) K cap (.var .zero) _ (ElemOK := fun ρ' x => Inv (envTl ρ') x) hK
      (fun ρ' hp1 _ => by rcases ρ' with (_ | ⟨_, _⟩); exact ⟨trivial, le_rfl, hp1.2.1, hp1.2.2⟩) hp')) <~T (by omega)

end AutoVars


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lReE" => liftSessReE C K Dh encPt encT decT lam I
local notation "lReC" => liftSessReC C K Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sTblL" => sessTblL ℓ Pt W C K Dh encPt encT decT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

theorem liftSessReC_caseSum_qFree_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 {Γ : List (Ty (sSig))} {a b t : Ty (sSig)}
 {P : Env Γ → Prop}
 {e : Expr (aSessOps) Γ (.sum a b)}
 {l : Comp (aSessOps) (withAtomicSmp I) (a :: Γ) t}
 {r : Comp (aSessOps) (withAtomicSmp I) (b :: Γ) t}
 {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
 {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
 (hqe : qFree (sTblL) e = true)
 (he : SOKw A WD P (lReE hw0 e) (fun ρ v => (∀ x, v = .inl x → Qa ρ x) ∧ (∀ y, v = .inr y → Qb ρ y)) Be)
 (hl : SOKw A WD (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
 (lReC hw0 l) (fun ρ' z => Q (envTl ρ') z) Bbody)
 (hr : SOKw A WD (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
 (lReC hw0 r) (fun ρ' z => Q (envTl ρ') z) Bbody) :
    SOKw A WD P
      (lReC hw0 (.caseSum e l r)) Q (Be + Bbody) := by
  rw [liftSessReC_caseSum_qFree C K Dh encPt encT decT lam I hw0 e l r hqe]
  rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 e hqe] at he
  exact SessOK.caseSum
    (fun ρ hp hρ =>
      let hpst := he.post ρ hp hρ (e.eval ρ) (pure_mem_gsupp_poly _)
      ⟨he.fits ρ hp hρ, he.dyn ρ hp hρ, hpst.1, hpst.2⟩)
    hl hr

/-! ### `liftFig8Expr` = `inlOpsE ∘ inlOpsE` & `runFig8WithIds_df_sessOK` -/


theorem liftSessReE_caseSum_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 {Γ : List (Ty (sSig))} {a b t : Ty (sSig)}
 {P : Env Γ → Prop}
 {e : Expr (aSessOps) Γ (.sum a b)}
 {l : Expr (aSessOps) (a :: Γ) t}
 {r : Expr (aSessOps) (b :: Γ) t}
 {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
 {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
 (he : SOKw A WD P (lReE hw0 e) (fun ρ y => (∀ x, y = .inl x → Qa ρ x) ∧ (∀ y', y = .inr y' → Qb ρ y')) Be)
 (hl : SOKw A WD (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
 (lReE hw0 l) (fun ρ' y => Q (envTl ρ') y) Bbody)
 (hr : SOKw A WD (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
 (lReE hw0 r) (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SOKw A WD P
      (lReE hw0 (.caseSum e l r)) Q (Be + Bbody) := by
  by_cases hq : qFree (sTblL) (.caseSum e l r) = true
  · obtain ⟨⟨hqe, hql⟩, hqr⟩ := (Bool.and_eq_true_iff.mp hq).imp_left Bool.and_eq_true_iff.mp
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 (.caseSum e l r) hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 e hqe] at he
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 l hql] at hl
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 r hqr] at hr
    have hL : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → ∀ x, e.eval ρ = .inl x → (P ρ ∧ Qa ρ x) ∧ EnvFitsW w (sEnc) (.cons x ρ) :=
      fun ρ hp hρ x hx => by have hve := exprFitsW_val w (sEnc) e ρ hρ (he.fits ρ hp hρ); rw [hx] at hve; exact ⟨⟨hp, (he.post ρ hp hρ _ (pure_mem_gsupp_poly _)).1 x hx⟩, ⟨hve, hρ⟩⟩
    have hR : ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ → ∀ y, e.eval ρ = .inr y → (P ρ ∧ Qb ρ y) ∧ EnvFitsW w (sEnc) (.cons y ρ) :=
      fun ρ hp hρ y hy => by have hve := exprFitsW_val w (sEnc) e ρ hρ (he.fits ρ hp hρ); rw [hy] at hve; exact ⟨⟨hp, (he.post ρ hp hρ _ (pure_mem_gsupp_poly _)).2 y hy⟩, ⟨hve, hρ⟩⟩
    exact SessOK.ret A WD
      (fun ρ hp hρ => ⟨he.fits ρ hp hρ, by cases hev : e.eval ρ with | inl x => let ⟨hp', hρ'⟩ := hL ρ hp hρ x hev; exact hl.fits (.cons x ρ) hp' hρ' | inr y => let ⟨hp', hρ'⟩ := hR ρ hp hρ y hev; exact hr.fits (.cons y ρ) hp' hρ'⟩)
      (fun ρ hp hρ => by dsimp only [Expr.eval]; cases hev : e.eval ρ with | inl x => let ⟨hp', hρ'⟩ := hL ρ hp hρ x hev; exact hl.post (.cons x ρ) hp' hρ' _ (pure_mem_gsupp_poly _) | inr y => let ⟨hp', hρ'⟩ := hR ρ hp hρ y hev; exact hr.post (.cons y ρ) hp' hρ' _ (pure_mem_gsupp_poly _))
      (fun ρ hp hρ => by dsimp only [exprWork]; cases hev : e.eval ρ with | inl x => let ⟨hp', hρ'⟩ := hL ρ hp hρ x hev; exact Nat.add_le_add (he.dyn ρ hp hρ) (hl.dyn (.cons x ρ) hp' hρ') | inr y => let ⟨hp', hρ'⟩ := hR ρ hp hρ y hev; exact Nat.add_le_add (he.dyn ρ hp hρ) (hr.dyn (.cons y ρ) hp' hρ'))
  · let ξ : ∀ ⦃u⦄, Var Γ u → Var (.sum a b :: Γ) u := fun ⦃_⦄ v => .succ v
    let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    let le : Comp _ J0 Γ (.sum a b) := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret e)
    let ll : Comp _ J0 (a :: Γ) t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret l)
    let lr : Comp _ J0 (b :: Γ) t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret r)
    have hnsl : noSamp (J := J0) isSamplePt (ll.renameM (liftRen ξ)) = true := (noSamp_renameM_poly (J := J0) isSamplePt (liftRen ξ) ll).trans (noSamplePt_liftC W I (sTblL) (.ret l))
    have hnsr : noSamp (J := J0) isSamplePt (lr.renameM (liftRen ξ)) = true := (noSamp_renameM_poly (J := J0) isSamplePt (liftRen ξ) lr).trans (noSamplePt_liftC W I (sTblL) (.ret r))
    have heq : lReE hw0 (.caseSum e l r) = .bind (lReE hw0 e) (.caseSum (.var .zero) ((lReE hw0 l).renameM (liftRen ξ)) ((lReE hw0 r).renameM (liftRen ξ))) :=
      (lReC_eq_of_liftC (.ret (.caseSum e l r)) (.bind le (.caseSum (.var .zero) (ll.renameM (liftRen ξ)) (lr.renameM (liftRen ξ))))
        (by dsimp only [le, ll, lr, liftC, liftE, guardQ]; rw [Bool.eq_false_iff.mpr hq]; rfl)
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret e), Bool.and_eq_true_iff.mpr ⟨hnsl, hnsr⟩⟩)).trans
        (congrArg (Comp.bind _) (congrArg₂ (Comp.caseSum (.var .zero))
          (dropReSamp_renameM_poly (liftRen ξ) ll (noSamplePt_liftC W I (sTblL) (.ret l)) hnsl)
          (dropReSamp_renameM_poly (liftRen ξ) lr (noSamplePt_liftC W I (sTblL) (.ret r)) hnsr)))
    rw [heq]
    have ren := fun {u : Ty (sSig)} {Qu : Env Γ → u.denote → Prop} {x : Expr (aSessOps) (u :: Γ) t}
        (hx : SOKw A WD (fun ρ' => P (envTl ρ') ∧ Qu (envTl ρ') (envHd ρ')) (lReE hw0 x) (fun ρ' y => Q (envTl ρ') y) Bbody) =>
      hx.renameM (liftRen ξ) (P' := fun ρ'' : Env (u :: .sum a b :: Γ) => (P (envTl (envTl ρ'')) ∧ (∀ x, envHd (envTl ρ'') = .inl x → Qa (envTl (envTl ρ'')) x) ∧ (∀ y, envHd (envTl ρ'') = .inr y → Qb (envTl (envTl ρ'')) y)) ∧ Qu (envTl (envTl ρ'')) (envHd ρ''))
        (Q' := fun ρ'' y => Q (envTl (envTl ρ'')) y) fun ρ'' hp'' hρ'' => by
          rcases ρ'' with (_ | ⟨vu, _ | ⟨_, ρ₀⟩⟩); exact ⟨.cons vu ρ₀, ⟨hp''.1.1, hp''.2⟩, ⟨hρ''.1, hρ''.2.2⟩, fun _ v => by cases v <;> rfl, fun _ hy => hy⟩
    exact (SessOK.bind he (SessOK.caseSum (Qa := fun ρ' x => Qa (envTl ρ') x) (Qb := fun ρ' y => Qb (envTl ρ') y) (Be := 0)
      (fun ρ' hp' _ => by rcases ρ' with (_ | ⟨_, _⟩); exact ⟨trivial, le_rfl, hp'.2.1, hp'.2.2⟩) (ren hl) (ren hr))) <~ (by omega)

end AutoVars

/-- Syntactic `Bool` check that an expression contains no `Expr.op` nodes (allowing `.add`,
`.mulK`, `.cons`, `.appendL`, `.foldrB`, etc.): implies `qFree = true` and `exprWork = 0`. -/
@[expose] def noOpE {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noOpE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => noOpE a && noOpE b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => noOpE a && noOpE b && noOpE c

theorem qFree_of_noOpE {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (tbl : OpQTbl O T) : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      noOpE e = true → qFree tbl e = true := by
  intro Γ t e h; induction e <;> simp_all [noOpE, qFree]

theorem exprWork_of_noOpE {S : Sig} {O : Ops S} (wf : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      noOpE e = true → ∀ ρ : Env Γ, exprWork wf e ρ = 0 := by
  intro Γ t e h ρ
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil | op _ _
  | mulK _ _ _ | divK _ _ _ | modK _ _ _ | not _ _ | fst _ _ | snd _ _ | inl _ _ | inr _ _ | some _ _ | len _ _ | tconst _ _
  | add _ _ _ _ | sub _ _ _ _ | lt _ _ _ _ | eqN _ _ _ _ | and _ _ _ _ | pair _ _ _ _ | cons _ _ _ _ | take _ _ _ _
  | appendL _ _ _ _ _ | tget _ _ _ _ | letE _ _ _ _ | ite _ _ _ _ _ _ | tset _ _ _ _ _ _ =>
      simp_all [noOpE, exprWork]
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h; dsimp only [exprWork]
      have := loopX_le_mul K 0 (l.eval ρ) (f := fun x => exprWork wf p (.cons x ρ)) (fun x => Nat.le_of_eq (ihp h2 (.cons x ρ)))
      rw [ihl h1 ρ]; omega
  | caseOpt e b c ihe ihb ihc =>
      obtain ⟨⟨h1, h2⟩, h3⟩ := (Bool.and_eq_true_iff.mp h).imp_left Bool.and_eq_true_iff.mp
      dsimp only [exprWork]; rw [ihe h1 ρ, Nat.zero_add]; cases e.eval ρ with | none => exact ihb h2 ρ | some x => exact ihc h3 (.cons x ρ)
  | caseSum e b c ihe ihb ihc =>
      obtain ⟨⟨h1, h2⟩, h3⟩ := (Bool.and_eq_true_iff.mp h).imp_left Bool.and_eq_true_iff.mp
      dsimp only [exprWork]; rw [ihe h1 ρ, Nat.zero_add]; cases e.eval ρ with | inl x => exact ihb h2 (.cons x ρ) | inr y => exact ihc h3 (.cons y ρ)
  | foldrB K l z f ihl ihz ihf =>
      obtain ⟨⟨h1, h2⟩, h3⟩ := (Bool.and_eq_true_iff.mp h).imp_left Bool.and_eq_true_iff.mp; dsimp only [exprWork]
      have := foldrX_le_mul (fun x acc => f.eval (.cons x (.cons acc ρ))) (g := fun x acc => exprWork wf f (.cons x (.cons acc ρ))) K 0 (l.eval ρ) (z.eval ρ)
        (fun x acc => Nat.le_of_eq (ihf h3 (.cons x (.cons acc ρ))))
      rw [ihl h1 ρ, ihz h2 ρ]; omega

abbrev exprNoOp := @noOpE
abbrev qFree_of_exprNoOp := @qFree_of_noOpE
abbrev exprWork_of_exprNoOp := @exprWork_of_noOpE

/-- Syntactic predicate for `O`-polymorphic expressions free of `.op`, `.add`, `.mulK`, and
`.cons`, with all `.nat` literals and loop/division bounds `≤ M`. -/
@[expose] def exprNoOpArithCons {S : Sig} {O : Ops S} (M : ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => True
  | _, _, .nat n => n ≤ M
  | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .cons _ _ | _, _, .op _ _ => False
  | _, _, .divK k a | _, _, .modK k a => k ≤ M ∧ exprNoOpArithCons M a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => exprNoOpArithCons M a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b
  | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      exprNoOpArithCons M a ∧ exprNoOpArithCons M b
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      K ≤ M ∧ exprNoOpArithCons M a ∧ exprNoOpArithCons M b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      exprNoOpArithCons M a ∧ exprNoOpArithCons M b ∧ exprNoOpArithCons M c
  | _, _, .foldrB K a b c =>
      K ≤ M ∧ exprNoOpArithCons M a ∧ exprNoOpArithCons M b ∧ exprNoOpArithCons M c

private theorem noOpE_of_noOpArithCons {S : Sig} {O : Ops S} {M : ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprNoOpArithCons M e → noOpE e = true := by
  intro Γ t e h; induction e <;> simp_all [exprNoOpArithCons, noOpE]

theorem qFree_of_noOpArithCons {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (tbl : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O T) {M : ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprNoOpArithCons M e → qFree tbl e = true :=
  fun e h => qFree_of_noOpE tbl e (noOpE_of_noOpArithCons e h)

theorem exprFitsW_of_noOpArithCons {S : Sig} {O : Ops S} {w M : ℕ}
    (enc : (b : S.Base) → S.den b → List Bool) (hM : Fits w M) : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprNoOpArithCons M e → ∀ ρ : Env Γ, exprFitsW w enc e ρ := by
  intro Γ t e h ρ
  induction e with
  | nat _ => exact lt_of_le_of_lt h hM
  | divK _ _ ih | modK _ _ ih => exact ⟨lt_of_le_of_lt h.1 hM, ih h.2 ρ⟩
  | appendL _ _ _ iha ihb => exact ⟨lt_of_le_of_lt h.1 hM, iha h.2.1 ρ, ihb h.2.2 ρ⟩
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      exact ⟨lt_of_le_of_lt h.1 hM, iha h.2.1 ρ, fun x _ => ihb h.2.2 (.cons x ρ)⟩
  | foldrB _ _ _ _ iha ihb ihc =>
      exact ⟨lt_of_le_of_lt h.1 hM, iha h.2.1 ρ, ihb h.2.2.1 ρ, fun _ x _ => ihc h.2.2.2 (.cons x (.cons _ ρ))⟩
  | ite c _ _ ihc iha ihb => refine ⟨ihc h.1 ρ, ?_⟩; cases c.eval ρ <;> [exact ihb h.2.2 ρ; exact iha h.2.1 ρ]
  | caseOpt e _ _ ihe iha ihb => refine ⟨ihe h.1 ρ, ?_⟩; cases e.eval ρ with | none => exact iha h.2.1 ρ | some x => exact ihb h.2.2 (.cons x ρ)
  | caseSum e _ _ ihe iha ihb => refine ⟨ihe h.1 ρ, ?_⟩; cases e.eval ρ with | inl x => exact iha h.2.1 (.cons x ρ) | inr y => exact ihb h.2.2 (.cons y ρ)
  | _ => simp_all [exprNoOpArithCons, exprFitsW]

theorem exprWork_of_noOpArithCons {S : Sig} {O : Ops S} {M : ℕ} (wf : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprNoOpArithCons M e → ∀ ρ : Env Γ, exprWork wf e ρ = 0 :=
  fun e h => exprWork_of_noOpE wf e (noOpE_of_noOpArithCons e h)

/-- Zero-work `SessOK` certificate for any `exprNoOpArithCons M e` expression. -/
theorem sessOK_liftSessReE_noOpArithCons {ℓ w M : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hM : Fits w M) (he : exprNoOpArithCons M e) (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 e) Q B := by
  rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 e (qFree_of_noOpArithCons _ e he)]
  exact SessOK.ret A WD (fun ρ _ _ => exprFitsW_of_noOpArithCons (aEnc ℓ Pt) hM e he ρ) hpost
    (fun ρ _ _ => by rw [exprWork_of_noOpArithCons WD.f e he ρ]; exact Nat.zero_le B)

/-- Polymorphic `exprWork` step on `sOpPure p a` without unfolding `spqrSiteD1600`. -/
theorem exprWork_pureOp_step {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (p.dom ℓ Pt)) (ρ : Env Γ) :
    exprWork (spqrSiteD1600 (w := w) (by omega) qc).f (sOpPure p a) ρ ≤
      exprWork (spqrSiteD1600 (w := w) (by omega) qc).f a ρ +
        1600 * ((atomicPureOps ℓ Pt).cost p + (atomicPureOps ℓ Pt).ioW p (a.eval ρ)) :=
  Nat.add_le_add le_rfl (pureOp_siteD1600_le hw64 qc p (a.eval ρ))

private theorem liftC_ret_sOpPure_poly {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (p.dom ℓ Pt)) : liftC (withAtomicSmp I)
        (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt W I) (.ret (sOpPure p a)) =
      guardQ (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (sOpPure p a)
        (.bind (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
            (ptStbl ℓ Pt W I) (.ret a))
          (.ret (sOpPure p (.var .zero)))) :=
  rfl

@[simp] private theorem env_get_zero {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) : (Env.cons x ρ).get Var.zero = x := rfl

@[simp] private theorem env_get_succ {S : Sig} {a b : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ b) : (Env.cons x ρ).get v.succ = ρ.get v := rfl

private theorem eval_var_zero_eq_envHd {S : Sig} {O : Ops S} {a : Ty S} {Γ : List (Ty S)} (ρ' : Env (a :: Γ)) :
    (Expr.var .zero : Expr O (a :: Γ) a).eval ρ' = envHd ρ' := by
  cases ρ'
  rfl

private theorem exprFitsW_sOpPure_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Δ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Δ (p.dom ℓ Pt)) (ρ : Env Δ) :
    exprFitsW w (aEnc ℓ Pt) (sOpPure p e) ρ =
      (exprFitsW w (aEnc ℓ Pt) e ρ ∧ ValFitsW w (aEnc ℓ Pt) (p.cod ℓ Pt) (AtomicPureOp.eval ℓ Pt p (e.eval ρ)) ∧
        Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW p (e.eval ρ) + 1))) :=
  rfl

/-- Compositional `SessOK` rule for `sOpPure p a` (unconditional in `qFree a`). -/
theorem liftSessReE_pureOp_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (p : AtomicPureOp)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (p.dom ℓ Pt)}
    {Qa : Env Γ → (p.dom ℓ Pt).denote → Prop} {Q : Env Γ → (p.cod ℓ Pt).denote → Prop} {Ba Bp : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) a) Qa Ba)
    (hp : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w (aEnc ℓ Pt) (p.cod ℓ Pt) (AtomicPureOp.eval ℓ Pt p x) ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW p x + 1)) ∧
      Q ρ (AtomicPureOp.eval ℓ Pt p x) ∧
      1600 * ((atomicPureOps ℓ Pt).cost p + (atomicPureOps ℓ Pt).ioW p x) ≤ Bp) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (sOpPure p a))
      Q (Ba + Bp) := by
  by_cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (sOpPure p a) = true
  · have hqa : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) a = true :=
      (Bool.and_eq_true_iff.mp hq).2
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) (sOpPure p a) hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I (by omega) a hqa] at ha
    refine SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ hP hρ => ?_) (fun ρ hP hρ => ?_) (fun ρ hP hρ => ?_)
    · have hqa_post := ha.post ρ hP hρ (a.eval ρ) (pure_mem_gsupp_poly _)
      obtain ⟨hv, hio, _, _⟩ := hp ρ (a.eval ρ) hP hqa_post
      exact ⟨ha.fits ρ hP hρ, hv, hio⟩
    · have hqa_post := ha.post ρ hP hρ (a.eval ρ) (pure_mem_gsupp_poly _)
      exact (hp ρ (a.eval ρ) hP hqa_post).2.2.1
    · have hqa_post := ha.post ρ hP hρ (a.eval ρ) (pure_mem_gsupp_poly _)
      have hstep := exprWork_pureOp_step hw64 qc p a ρ
      exact hstep.trans (Nat.add_le_add (ha.dyn ρ hP hρ) (hp ρ (a.eval ρ) hP hqa_post).2.2.2)
  · have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (sOpPure p a) = false :=
      Bool.eq_false_iff.mpr hq
    have heq : liftSessReE (w := w) C K Dh encPt encT decT lam I (by omega) (sOpPure p a) =
        .bind (liftSessReE (w := w) C K Dh encPt encT decT lam I (by omega) a)
          (.ret (sOpPure p (.var .zero))) := by
      dsimp only [liftSessReE, liftSessReC]
      exact congrArg (reSampC _)
        (dropSamplePtC_eq_poly (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) (c₂ := .bind
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
              (ptStbl ℓ Pt W I) (.ret a))
            (.ret (sOpPure p (.var .zero))))
          (by rw [liftC_ret_sOpPure_poly]; dsimp only [guardQ]; rw [hqf]; rfl)
          _
          (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (.ret a), rfl⟩))
    rw [heq]
    refine SessOK.bind ha ?_
    refine SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ' hp' _ => ?_) (fun ρ' hp' _ => ?_) (fun ρ' hp' _ => ?_)
    · rw [exprFitsW_sOpPure_eq, eval_var_zero_eq_envHd]
      obtain ⟨hv, hio, _, _⟩ := hp (envTl ρ') (envHd ρ') hp'.1 hp'.2
      exact ⟨trivial, hv, hio⟩
    · rw [Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eval_sOpPure, eval_var_zero_eq_envHd]
      exact (hp (envTl ρ') (envHd ρ') hp'.1 hp'.2).2.2.1
    · have hstep := exprWork_pureOp_step hw64 qc p (.var .zero) ρ'
      have hw0_v : exprWork (spqrSiteD1600 (w := w) (by omega) qc).f
          (Expr.var Var.zero : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _)
          ρ' = 0 := rfl
      rw [hw0_v, Nat.zero_add, eval_var_zero_eq_envHd] at hstep
      exact hstep.trans (hp (envTl ρ') (envHd ρ') hp'.1 hp'.2).2.2.2

/-- Executable `Bool` checker for `exprNoOpArithCons M e` (expressions free of `.op`, `.add`,
`.mulK`, and `.cons` with all numeric literals and loop bounds `≤ M`). -/
@[expose] def exprNoOpArithConsB {S : Sig} {O : Ops S} (M : ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .nat n => decide (n ≤ M)
  | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .cons _ _ | _, _, .op _ _ => false
  | _, _, .divK k a | _, _, .modK k a => decide (k ≤ M) && exprNoOpArithConsB M a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => exprNoOpArithConsB M a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b
  | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      exprNoOpArithConsB M a && exprNoOpArithConsB M b
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      decide (K ≤ M) && exprNoOpArithConsB M a && exprNoOpArithConsB M b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      exprNoOpArithConsB M a && exprNoOpArithConsB M b && exprNoOpArithConsB M c
  | _, _, .foldrB K a b c =>
      decide (K ≤ M) && exprNoOpArithConsB M a && exprNoOpArithConsB M b && exprNoOpArithConsB M c

theorem exprNoOpArithCons_of_B_aux {S : Sig} {O : Ops S} {M : ℕ} : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprNoOpArithConsB M e = true → exprNoOpArithCons M e := by
  intro Γ t e h; induction e <;> simp_all [exprNoOpArithConsB, exprNoOpArithCons]

theorem exprNoOpArithCons_of_B {S : Sig} {O : Ops S} {M : ℕ} {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t}
    (h : exprNoOpArithConsB M e = true) : exprNoOpArithCons M e :=
  exprNoOpArithCons_of_B_aux e h

theorem exprNoOp_of_noOpArithConsB {S : Sig} {O : Ops S} {M : ℕ} : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprNoOpArithConsB M e = true → exprNoOp e = true :=
  fun e h => noOpE_of_noOpArithCons e (exprNoOpArithCons_of_B_aux e h)

theorem sessOK_poly_pure {ℓ w M : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hM : Fits w M) (he : exprNoOpArithCons M e) (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) e) Q B :=
  sessOK_liftSessReE_noOpArithCons A (spqrSiteD1600 (w := w) (by omega) qc) e hM he hpost

theorem sessOK_poly_pureB {ℓ w M : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hM : Fits w M) (he : exprNoOpArithConsB M e = true)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) e) Q B :=
  sessOK_poly_pure hw64 hM (exprNoOpArithCons_of_B he) hpost

theorem sat_bytes_of_len_le {ℓ L : ℕ} {Pt : Type} [BitCodec Pt] (m : ℕ+) {bs : Bytes} (hlen : bs.length ≤ L) :
    Sat (aEnc ℓ Pt) (B m) ((L + m.1 - 1) / m.1, 9 * L + 1) bs := by
  refine ⟨?_, ?_⟩
  · show (bs.length + m.1 - 1) / m.1 ≤ (L + m.1 - 1) / m.1
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hlen m.1) 1)
  · show (aEnc ℓ Pt (.bytes m) bs).length ≤ 9 * L + 1
    rw [aEnc_bytes_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 9 hlen) 1

theorem bytes_len_le_of_sat {ℓ sb se : ℕ} {Pt : Type} [BitCodec Pt] {m : ℕ+} {bs : Bytes}
    (hs : Sat (aEnc ℓ Pt) (B m) (sb, se) bs) : bs.length ≤ (se - 1) / 9 := by
  have h1 : (aEnc ℓ Pt (.bytes m) bs).length ≤ se := hs.2
  rw [aEnc_bytes_length] at h1
  omega

theorem sLayPtK_spqr_cod_le {ℓ : ℕ} {Pt : Type} (o : AtomicSpqrKemOp) : sLayPtK (o.cod ℓ Pt) ≤ 3500 := by
  cases o <;> dsimp only [AtomicSpqrKemOp.cod, B, BV256, BV512, U64, sLayPtK] <;> decide

theorem liftSessReE_spqrOp_nonAdd_poly_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
    (o : AtomicSpqrKemOp) (ho : (o == .spqrChainAddEpoch) = false)
    (sh : Shp (o.dom ℓ Pt)) {D : ℕ} (hD : tyDomBits (o.dom ℓ Pt) sh ≤ D)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) a)
      (fun _ va => Sat (aEnc ℓ Pt) (o.dom ℓ Pt) sh va) Ba) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (sessSpqrKemOp o a))
      (fun _ y => Sat (aEnc ℓ Pt) (o.cod ℓ Pt) (primAnsShp ℓ (outerPrimCap ℓ) 0 (o.cod ℓ Pt)) y)
      (Ba + (97 * (24 + D) + 28 * 2 ^ 30)) := by
  refine (liftSessReE_spqrOp_poly_sessOK hw64 hPt hℓ A qc hSuite o sh ha).conseq
    (fun _ hp => hp) (fun _ _ _ h => h.1) ?_
  simp only [ho, Bool.false_eq_true, ↓reduceIte]
  have hK := sLayPtK_spqr_cod_le (ℓ := ℓ) (Pt := Pt) o
  have hmD : 97 * (24 + tyDomBits (o.dom ℓ Pt) sh) ≤ 97 * (24 + D) :=
    Nat.mul_le_mul_left 97 (Nat.add_le_add_left hD 24)
  have hTail : (sLayPtK (o.cod ℓ Pt) + 2) * 2 ^ 23 + sLayPtK (o.cod ℓ Pt) + w + 33000 ≤ 28 * 2 ^ 30 := by
    have h1 : (sLayPtK (o.cod ℓ Pt) + 2) * 2 ^ 23 ≤ 3502 * 2 ^ 23 :=
      Nat.mul_le_mul_right (2 ^ 23) (Nat.add_le_add_right hK 2)
    have h2 : (sLayPtK (o.cod ℓ Pt) + 2) * 2 ^ 23 + sLayPtK (o.cod ℓ Pt) + w + 33000 ≤
        3502 * 2 ^ 23 + 3500 + 192 + 33000 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h1 hK) hw192) 33000
    exact h2.trans (by norm_num)
  calc Ba + 97 * (24 + tyDomBits (o.dom ℓ Pt) sh) +
        (sLayPtK (o.cod ℓ Pt) + 2) * 2 ^ 23 + sLayPtK (o.cod ℓ Pt) + w + 33000
      = Ba + (97 * (24 + tyDomBits (o.dom ℓ Pt) sh) +
          ((sLayPtK (o.cod ℓ Pt) + 2) * 2 ^ 23 + sLayPtK (o.cod ℓ Pt) + w + 33000)) := by ac_rfl
    _ ≤ Ba + (97 * (24 + D) + 28 * 2 ^ 30) := Nat.add_le_add_left (Nat.add_le_add hmD hTail) Ba


theorem liftFig8Expr_eq_inlOpsE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a),
      liftFig8Expr (K := K) (decT := decT) e = inlOpsE (inlOpsE e) := by
  intro Γ a e; induction e <;> simp_all only [liftFig8Expr, inlOpsE]; exact congrArg _ ‹_›

theorem liftSessReE_liftFig8Expr_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a) :
    liftSessReE C K Dh encPt encT decT lam I hw0 (liftFig8Expr (K := K) (decT := decT) e) =
      liftReE C K Dh encPt encT decT lam I hw0 e := by
  dsimp only [liftSessReE, liftSessReC, liftReE, liftReC]
  rw [liftFig8Expr_eq_inlOpsE e]
  rfl

@[expose] def noGrowE {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .nat _ | _, _, .op _ _ | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .divK _ _
  | _, _, .modK _ _ | _, _, .cons _ _ | _, _, .appendL _ _ _ | _, _, .findB _ _ _
  | _, _, .anyB _ _ _ | _, _, .mapB _ _ _ | _, _, .foldrB _ _ _ _ => false
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a => noGrowE a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b
  | _, _, .take a b | _, _, .tget a b | _, _, .letE a b => noGrowE a && noGrowE b
  | _, _, .ite a b c | _, _, .tset a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c =>
      noGrowE a && noGrowE b && noGrowE c

theorem noOpE_of_noGrowE {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), noGrowE e = true → noOpE e = true := by
  intro Γ t e h; induction e <;> simp_all [noGrowE, noOpE]

theorem exprFitsW_of_noGrowE {S : Sig} {O : Ops S} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), noGrowE e = true → ∀ ρ, exprFitsW w enc e ρ := by
  intro Γ t e h ρ
  induction e with
  | ite c _ _ ihc iha ihb =>
      obtain ⟨⟨ha, hb⟩, hc⟩ := (Bool.and_eq_true_iff.mp h).imp_left Bool.and_eq_true_iff.mp
      refine ⟨ihc ha ρ, ?_⟩; split_ifs <;> [exact iha hb ρ; exact ihb hc ρ]
  | caseOpt a _ _ iha ihb ihc =>
      obtain ⟨⟨ha, hb⟩, hc⟩ := (Bool.and_eq_true_iff.mp h).imp_left Bool.and_eq_true_iff.mp
      refine ⟨iha ha ρ, ?_⟩; cases a.eval ρ with | none => exact ihb hb ρ | some v => exact ihc hc (.cons v ρ)
  | caseSum a _ _ iha ihb ihc =>
      obtain ⟨⟨ha, hb⟩, hc⟩ := (Bool.and_eq_true_iff.mp h).imp_left Bool.and_eq_true_iff.mp
      refine ⟨iha ha ρ, ?_⟩; cases a.eval ρ with | inl x => exact ihb hb (.cons x ρ) | inr y => exact ihc hc (.cons y ρ)
  | _ => simp_all [noGrowE, exprFitsW]

theorem noGrow_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) {Q : Env Γ → t.denote → Prop}
    (hng : noGrowE e = true) (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    SessOK w (aEnc ℓ Pt) A WD P
      (liftSessReE C K Dh encPt encT decT lam I hw0 e) Q 0 := by
  have hno := noOpE_of_noGrowE e hng
  rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 e
    (qFree_of_noOpE (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e hno)]
  exact SessOK.ret A WD (fun ρ _ _ => exprFitsW_of_noGrowE w (aEnc ℓ Pt) e hng ρ) hpost
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpE WD.f e hno ρ))

theorem noOp_fits_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) {Q : Env Γ → t.denote → Prop}
    (hno : noOpE e = true) (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) : SessOK w (aEnc ℓ Pt) A WD P
      (liftSessReE C K Dh encPt encT decT lam I hw0 e) Q 0 := by
  rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 e
    (qFree_of_noOpE (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e hno)]
  exact SessOK.ret A WD hfit hpost (fun ρ _ _ => le_of_eq (exprWork_of_noOpE WD.f e hno ρ))

/-- Universal budget-weakening combinator for `SessOK`. -/
theorem sokWB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {WD : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (hB : B ≤ B') (h : SessOK w enc A WD P cm Q B) : SessOK w enc A WD P cm Q B' :=
  h <~ hB

/-- `Fits w (opFitsK * w * (k + 1))` whenever `64 ≤ w ≤ 192` and `k ≤ 2 ^ 40`. -/
theorem fits_opFitsK {w k : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hk : k ≤ 2 ^ 40) :
    Fits w (opFitsK * w * (k + 1)) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  dsimp only [opFitsK]
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (Nat.succ_le_succ hk))
    (lt_of_lt_of_le (by norm_num) h2pow)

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
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- Generic 1-arg pure-op `SessOK` wrapper (`sOpPure op a`) with automatic `fits_opFitsK` & cost arithmetic. -/
theorem sOpPure_small_poly_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseIM) (sReFnM (by omega))))
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (sSig))} (op : AtomicPureOp)
 {P : Env Γ → Prop} {Qa : Env Γ → (op.dom ℓ Pt).denote → Prop}
 {Q : Env Γ → (op.cod ℓ Pt).denote → Prop}
 {e : Expr (aSessOpsM) Γ (op.dom ℓ Pt)} {Ba Bp K M : ℕ}
 (hK : K ≤ 2 ^ 40) (hB : 1600 * M ≤ Bp)
 (ha : SOKw A (WD16 (by omega) qc) P (lReEM (by omega) e) Qa Ba)
 (hok : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w (sEnc) (op.cod ℓ Pt) (AtomicPureOp.eval ℓ Pt op x) ∧
 (atomicPureOps ℓ Pt).ioW op x ≤ K ∧
 (atomicPureOps ℓ Pt).cost op + (atomicPureOps ℓ Pt).ioW op x ≤ M ∧
 Q ρ (AtomicPureOp.eval ℓ Pt op x)) :
    SOKw A (WD16 (by omega) qc) P (lReEM (by omega) (sOpPure op e)) Q (Ba + Bp) :=
  liftSessReE_pureOp_sessOK hw64 A qc op ha fun ρ x hp hqa =>
    let ⟨hv, hio, hcm, hq⟩ := hok ρ x hp hqa
    ⟨hv, fits_opFitsK hw64 hw192 (hio.trans hK), hq, (Nat.mul_le_mul_left 1600 hcm).trans hB⟩

/-- Generic pure-arg (`sOpPure op e`, e.g. `.unit` or `.var`) `SessOK` wrapper. -/
theorem sOpPure_unit_poly_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseIM) (sReFnM (by omega))))
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (sSig))} (op : AtomicPureOp)
 (e : Expr (aSessOpsM) Γ (op.dom ℓ Pt))
 {P : Env Γ → Prop} {Q : Env Γ → (op.cod ℓ Pt).denote → Prop} {Bp K M : ℕ}
 (hK : K ≤ 2 ^ 40) (hB : 1600 * M ≤ Bp)
 (he : exprNoOpArithConsB 1 e = true := by rfl)
 (hok : ∀ ρ, P ρ → ValFitsW w (sEnc) (op.cod ℓ Pt) (AtomicPureOp.eval ℓ Pt op (e.eval ρ)) ∧
 (atomicPureOps ℓ Pt).ioW op (e.eval ρ) ≤ K ∧
 (atomicPureOps ℓ Pt).cost op + (atomicPureOps ℓ Pt).ioW op (e.eval ρ) ≤ M ∧
 Q ρ (AtomicPureOp.eval ℓ Pt op (e.eval ρ))) :
    SOKw A (WD16 (by omega) qc) P (lReEM (by omega) (sOpPure op e)) Q Bp :=
  (sOpPure_small_poly_sessOK hw64 hw192 A qc op hK hB (sessOK_poly_pureB (M := 1) (B := 0) hw64
      (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by decide) hw64))
      he fun _ _ _ => rfl)
    fun ρ _ hp hx => by rw [← hx]; exact hok ρ hp) |> sokWB (Nat.zero_add _).le

end AutoVars

end CompositionalCombinators

end Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase
