/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import liftExpr, liftCompEmpty, renExpr, wk1Expr, and atomic op constructors appear in exported SessOK combinators
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit  -- proof-setup: allow-public-import SpkLiftCtx, Hop2LiftCtx, and GhostSnapWFW appear in exported SessOK combinators
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.NatRangeHooks
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Specifications.Session.PrimOracle
import Mathlib.Tactic.Linarith

/-!
# Non-`qFree`-Safe `SpkLiftCtx` / `Hop2LiftCtx` Combinators & Per-Operator `SessOK` Wrappers (`Session/SpkHop2LiftKit`)

**Not trusted.** Provides reusable `SpkLiftCtx` and `Hop2LiftCtx` `SessOK` combinators for Hop-2:
1. Universal `noPtEq` & renaming alignment lemmas (`§1`).
2. Unified `ptEqTag?`-parametric non-`qFree`-safe combinators instantiated for both
   `SpkLiftCtxExt` (`ptEqTag? = none`) and `Hop2LiftCtxExt` (`hctx.ptEqTag?`) (`§2`).
3. Encoding-length / `Ty.io` bridges, `GhostSnapWFW`, wire parsers, & SPQR state ops (`§3`).
4. Pre-packaged `ctx.OK` wrappers for tabled `SessOp`s (`§4`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPtDecOp AtomicPtEncOp AtomicPureOp
  AtomicSort AtomicSpqrKemOp AtomicSymOp B BV128 BV256 BV512 Comp Env Expr GhostStT IdKey Iface
  Ops PK PU32 PlainT PtT Sig Ty U32 U64 U8 Var atomicCurveCheckOps atomicFig8Ops atomicFsOps
  atomicPtDecOps atomicPtEncOps atomicPureOps atomicSessionOps atomicSig bits ghostJoinEval
  ghostPartsT ghostSplitEval liftRen
  signalHdrT signalParsedT spqrChainT spqrDirT spqrEpochLinkT spqrJoinEval spqrParamsT
  spqrPrevEntryT spqrSplitEval spqrStatePartsT spqrVnT)
open SessionPrim (SessOp curveOpList grpOpList instBitCodecAtomicCurveCheckOp
  instBitCodecAtomicGroupOp instBitCodecAtomicSpqrKemOp instBitCodecAtomicSymOp instBitCodecSessOp
  listIdxCodec spqrOpList symOpList)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (emptyE2EIface
  eval_sessPureOp liftCompEmpty liftCryptoOpExpr liftCtx liftCurveOpExpr liftExpr liftOpExpr
  liftPureOpExpr liftTy renComp renExpr sessCurveOp sessGroupOp sessPtDecOp sessPtEncOp sessPureOp
  sessSpqrKemOp sessSymOp wk1Comp wk1Expr wk1Ren zeroPqxdhPrims)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_unit_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree
  withOpQ)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eOps e2eSig)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bv8_list_len
  encode_option_len_le encode_option_none_len encode_plain_len encode_prod_len)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat Shp valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (ofB sat_of_fits)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sessDomTy sessDom_noTbl sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessPureOpSz_le_ioW)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessPureOpSz)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC isSamplePt noSamp
  withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (outerOpHooks outerOpHooks_sound
  outerPureHooks outerPureHooks_sound spqrStatePartsConstShp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  dynX_caseOpt_le dynX_caseSum_le dynX_ite_le sessCap sessCap_sound)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (Hop2LiftCtx PtEqTagWit noPtEqC oPtEq
  unqueryPtEqC unqueryPtEqC_renameM_eq)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW SpkLiftCtx
  dropSamplePtC_renameM_eq ghostJoinEval_wfW_and_fits ghostJoinPartsShpW ghostSnapPartsShpW
  ghostSnapWFW_ioW_split ghostSnapWFW_sat_parts ghostSnapWFW_valFitsW_parts isPtEqOp
  liftC_renameM_eq liftE_renameM_eq noPtEqE noSamp_liftC_local noSamp_liftE_local
  noSamp_renameM_eq reSampC_renameM_eq spkCod_adm spkOpCapTight spkOpDomSlope spkOpQConst
  spkPureOnlyE spkSessOpOf)

namespace Computational.Proofs.WordRAM.Session.SpkHop2LiftKit

/-! ## §1. Universal `noPtEq` & Renaming Alignment Lemmas -/

section NoPtEqAndRename

private theorem liftRen_eta {S : Sig} {a : Ty S} {Γ Δ : List (Ty S)}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) :
    (fun ⦃u⦄ (v : Var (a :: Γ) u) =>
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen ξ v) =
    liftRen (fun ⦃_⦄ w => ξ w) := by
  funext u v; rcases v with _ | w' <;> rfl

theorem renExpr_eq_renameM {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    renExpr ξ e = e.renameM (fun ⦃_⦄ v => ξ v) := by
  induction e generalizing Δ <;>
    simp only [renExpr, Expr.renameM, liftRen_eta, *]

theorem wk1Expr_eq_renameM {S : Sig} {O : Ops S} {a b : Ty S} {Γ : List (Ty S)}
    (e : Expr O [a] b) :
    wk1Expr (Γ := Γ) e = e.renameM (fun ⦃_⦄ v => wk1Ren v) :=
  renExpr_eq_renameM wk1Ren e

theorem renComp_eq_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    renComp ξ c = c.renameM (fun ⦃_⦄ v => ξ v) := by
  induction c generalizing Δ <;>
    simp only [renComp, Comp.renameM, renExpr_eq_renameM, liftRen_eta, *]

theorem noPtEqE_renameM {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      noPtEqE (e.renameM ξ) = noPtEqE e := by
  intro Γ Δ t e ξ
  induction e generalizing Δ <;> simp only [Expr.renameM, noPtEqE, *]

theorem spkPureOnlyE_renameM {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      spkPureOnlyE (e.renameM ξ) = spkPureOnlyE e := by
  intro Γ Δ t e ξ
  induction e generalizing Δ <;> simp only [Expr.renameM, spkPureOnlyE, *]

theorem noPtEqC_renameM {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t)
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      noPtEqC (c.renameM ξ) = noPtEqC c := by
  intro Γ Δ t c ξ
  induction c generalizing Δ <;> simp only [Comp.renameM, noPtEqC, noPtEqE_renameM, *]

private theorem noPtEqE_liftOpExpr {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (e2eOps ℓ zeroPqxdhPrims C K decT encT).Op)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (liftTy (Pt := Pt) ((e2eOps ℓ zeroPqxdhPrims C K decT encT).dom o)))
    (ha : noPtEqE a = true) :
    noPtEqE (liftOpExpr (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) o a) = true := by
  rcases o with p | (cc | c)
  · cases p <;> exact ha
  · cases cc <;> exact ha
  · cases c <;> simp only [liftOpExpr, liftCryptoOpExpr, sessSymOp, sessSpqrKemOp, sessPureOp,
      noPtEqE, isPtEqOp, Bool.not_false, Bool.true_and, Bool.and_true] <;> exact ha

theorem noPtEqE_liftExpr {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t),
      noPtEqE (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) e) = true := by
  intro Γ t e
  induction e with
  | op o a ih => exact noPtEqE_liftOpExpr o _ ih
  | _ => simp only [liftExpr, noPtEqE, Bool.and_self, *]

theorem noPtEqC_liftCompEmpty {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT) (emptyE2EIface I') Γ t),
      noPtEqC (liftCompEmpty (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I' := I') c) = true := by
  intro Γ t c
  induction c with
  | sample s _ => exact s.elim
  | query g _ => exact g.elim
  | _ => simp only [liftCompEmpty, noPtEqC, noPtEqE_liftExpr, Bool.and_self, *]

end NoPtEqAndRename

/-! ## §2. Unified `ptEqTag?`-Parametric Non-`qFree`-Safe Combinators -/

section UnifiedLiftHelpers

private theorem unqueryPtEqC_none {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t),
      unqueryPtEqC (fun _ => none) c = c := by
  intro Γ t c; induction c <;> simp only [unqueryPtEqC, *]

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)

private theorem liftRe_congr_aux'
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : c₁ = c₂)
    (h₁ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₁ = true)
    (h₂ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true) :
    reSampC ctx.f (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₁ h₁) =
    reSampC ctx.f (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₂ h₂) := by
  subst heq; rfl

private theorem noSamp_of_eq'
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : c₁ = c₂)
    (h₁ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₁ = true) :
    noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true := by
  subst heq; exact h₁

private theorem liftReE_congr' {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e = c₂)
    (h₂ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true) :
    ctx.liftReE e =
      reSampC ctx.f (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₂ h₂) :=
  liftRe_congr_aux' ctx heq _ h₂

private theorem liftReC_congr' {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    {c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl c = c₂)
    (h₂ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true) :
    ctx.liftReC c =
      reSampC ctx.f (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₂ h₂) :=
  liftRe_congr_aux' ctx heq _ h₂

private theorem noSamp_wk_e {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ∃ hno : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt
        ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e).renameM ξ) = true,
      reSampC ctx.f
        (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
          ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e).renameM ξ) hno) =
        (ctx.liftReE e).renameM ξ := by
  have heq := liftE_renameM_eq (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e ξ
  refine ⟨noSamp_of_eq' ctx heq
    (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (e.renameM ξ)),
    (liftReE_congr' ctx (e.renameM ξ) heq _).symm.trans (ctx.liftReE_renameM e ξ)⟩

private theorem noSamp_wk_c {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ∃ hno : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt
        ((liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl c).renameM ξ) = true,
      reSampC ctx.f
        (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
          ((liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl c).renameM ξ) hno) =
        (ctx.liftReC c).renameM ξ := by
  have heq := liftC_renameM_eq (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl c ξ
  refine ⟨noSamp_of_eq' ctx heq
    (noSamp_liftC_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt ctx.hbad (c.renameM ξ)),
    (liftReC_congr' ctx (c.renameM ξ) heq _).symm.trans (ctx.liftReC_renameM c ξ)⟩

private theorem ok_ite_any_gen
    (ptEqTag? : (g : ctx.J_rs.Tag) → Option (PtEqTagWit (ctx.J_rs.dom g) (ctx.J_rs.cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (eb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (c d : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    {Qb : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop} {Bb Bbody : ℕ}
    (hb : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (unqueryPtEqC ptEqTag? (ctx.liftReE eb)) Qb Bb)
    (hc : SessOK w (aEnc ℓ Pt) ctx.A ctx.W (fun ρ => P ρ ∧ Qb ρ true)
      (unqueryPtEqC ptEqTag? (ctx.liftReC c)) Q Bbody)
    (hd : SessOK w (aEnc ℓ Pt) ctx.A ctx.W (fun ρ => P ρ ∧ Qb ρ false)
      (unqueryPtEqC ptEqTag? (ctx.liftReC d)) Q Bbody) :
    SessOK w (aEnc ℓ Pt) ctx.A ctx.W P
      (unqueryPtEqC ptEqTag? (ctx.liftReC (.ite eb c d))) Q (Bb + Bbody) := by
  by_cases hq : qFree ctx.tbl eb = true
  · rw [ctx.liftReC_ite_of_qFree eb c d hq]
    have hb' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret eb) Qb Bb := by
      simpa only [ctx.liftReE_of_qFree eb hq, unqueryPtEqC] using hb
    exact
      { fits := fun ρ hp hρ => by
          have hqb := hb'.post ρ hp hρ (eb.eval ρ) (by simp [wireEval, gsupp])
          refine ⟨hb'.fits ρ hp hρ, ?_⟩
          cases hx : eb.eval ρ <;> rw [hx] at hqb
          · exact hd.fits ρ ⟨hp, hqb⟩ hρ
          · exact hc.fits ρ ⟨hp, hqb⟩ hρ
        post := fun ρ hp hρ y hy => by
          have hqb := hb'.post ρ hp hρ (eb.eval ρ) (by simp [wireEval, gsupp])
          dsimp only [unqueryPtEqC, wireEval] at hy
          cases hx : eb.eval ρ <;> rw [hx] at hqb hy
          · exact hd.post ρ ⟨hp, hqb⟩ hρ y hy
          · exact hc.post ρ ⟨hp, hqb⟩ hρ y hy
        dyn := fun ρ hp hρ => by
          have hqb := hb'.post ρ hp hρ (eb.eval ρ) (by simp [wireEval, gsupp])
          exact dynX_ite_le ctx.A ctx.W eb _ _ ρ (hb'.dyn ρ hp hρ)
            (fun hx => by rw [hx] at hqb; exact hc.dyn ρ ⟨hp, hqb⟩ hρ)
            (fun hx => by rw [hx] at hqb; exact hd.dyn ρ ⟨hp, hqb⟩ hρ) }
  · simp only [Bool.not_eq_true] at hq
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (.bool :: Γ) u := fun ⦃_⦄ v => .succ v
    have hl : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.ite eb c d) =
        .bind (liftE _ _ _ _ eb)
          (.ite (.var .zero) ((liftC _ _ _ _ c).renameM ξ_wk) ((liftC _ _ _ _ d).renameM ξ_wk)) := by
      dsimp only [liftC]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl
    have hno := noSamp_of_eq' ctx hl
      (noSamp_liftC_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt ctx.hbad (.ite eb c d))
    obtain ⟨_, hwkc⟩ := noSamp_wk_c ctx c ξ_wk
    obtain ⟨_, hwkd⟩ := noSamp_wk_c ctx d ξ_wk
    have h1 : unqueryPtEqC ptEqTag? (ctx.liftReC (.ite eb c d)) =
        .bind (unqueryPtEqC ptEqTag? (ctx.liftReE eb))
          (.ite (.var .zero) ((unqueryPtEqC ptEqTag? (ctx.liftReC c)).renameM ξ_wk)
            ((unqueryPtEqC ptEqTag? (ctx.liftReC d)).renameM ξ_wk)) := by
      rw [liftReC_congr' ctx (.ite eb c d) hl hno]
      dsimp only [dropSamplePtC, reSampC, unqueryPtEqC]
      rw [hwkc, hwkd, unqueryPtEqC_renameM_eq ptEqTag? _ ξ_wk, unqueryPtEqC_renameM_eq ptEqTag? _ ξ_wk]; rfl
    rw [h1]
    refine SessOK.bind hb ((SessOK.ite (w := w) (enc := aEnc ℓ Pt) (A := ctx.A) (W := ctx.W)
      (b := .var .zero) (Bb := 0) (P := fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
      (Q := fun ρ' y => Q (envTl ρ') y) (fun _ _ _ => ⟨trivial, le_rfl⟩)
      (SessOK.renameM ξ_wk hc fun ρ' ⟨⟨hp, hqb⟩, ht⟩ hρ' => by
        rcases ρ' with _ | ⟨bv, ρ⟩; dsimp only [Expr.eval, Env.get] at ht; subst ht
        exact ⟨ρ, ⟨hp, hqb⟩, hρ'.2, (fun _ _ => rfl), fun _ h => h⟩)
      (SessOK.renameM ξ_wk hd fun ρ' ⟨⟨hp, hqb⟩, hf⟩ hρ' => by
        rcases ρ' with _ | ⟨bv, ρ⟩; dsimp only [Expr.eval, Env.get] at hf; subst hf
        exact ⟨ρ, ⟨hp, hqb⟩, hρ'.2, (fun _ _ => rfl), fun _ h => h⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega))

private theorem ok_caseOpt_any_gen
    (ptEqTag? : (g : ctx.J_rs.Tag) → Option (PtEqTagWit (ctx.J_rs.dom g) (ctx.J_rs.cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ee : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    (cn : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    (cs : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: Γ) t)
    {Qe : Env Γ → Option a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (unqueryPtEqC ptEqTag? (ctx.liftReE ee)) Qe Be)
    (hn : SessOK w (aEnc ℓ Pt) ctx.A ctx.W (fun ρ => P ρ ∧ Qe ρ none)
      (unqueryPtEqC ptEqTag? (ctx.liftReC cn)) Q Bbody)
    (hs : SessOK w (aEnc ℓ Pt) ctx.A ctx.W (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ')))
      (unqueryPtEqC ptEqTag? (ctx.liftReC cs)) (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SessOK w (aEnc ℓ Pt) ctx.A ctx.W P
      (unqueryPtEqC ptEqTag? (ctx.liftReC (.caseOpt ee cn cs))) Q (Be + Bbody) := by
  by_cases hq : qFree ctx.tbl ee = true
  · rw [ctx.liftReC_caseOpt_of_qFree ee cn cs hq]
    have he' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ee) Qe Be := by
      simpa only [ctx.liftReE_of_qFree ee hq, unqueryPtEqC] using he
    exact
      { fits := fun ρ hp hρ => by
          have hfe := he'.fits ρ hp hρ
          have hve := exprFitsW_val w (aEnc ℓ Pt) ee ρ hρ hfe
          have hqe := he'.post ρ hp hρ (ee.eval ρ) (by simp [wireEval, gsupp])
          refine ⟨hfe, ?_⟩
          cases hx : ee.eval ρ with
          | none => rw [hx] at hqe; exact hn.fits ρ ⟨hp, hqe⟩ hρ
          | some x => rw [hx] at hqe hve; exact hs.fits (.cons x ρ) ⟨hp, hqe⟩ ⟨hve, hρ⟩
        post := fun ρ hp hρ y hy => by
          have hfe := he'.fits ρ hp hρ
          have hve := exprFitsW_val w (aEnc ℓ Pt) ee ρ hρ hfe
          have hqe := he'.post ρ hp hρ (ee.eval ρ) (by simp [wireEval, gsupp])
          dsimp only [unqueryPtEqC, wireEval] at hy
          cases hx : ee.eval ρ with
          | none => rw [hx] at hqe hy; exact hn.post ρ ⟨hp, hqe⟩ hρ y hy
          | some x => rw [hx] at hqe hy hve; exact hs.post (.cons x ρ) ⟨hp, hqe⟩ ⟨hve, hρ⟩ y hy
        dyn := fun ρ hp hρ => by
          have hfe := he'.fits ρ hp hρ
          have hve := exprFitsW_val w (aEnc ℓ Pt) ee ρ hρ hfe
          have hqe := he'.post ρ hp hρ (ee.eval ρ) (by simp [wireEval, gsupp])
          exact dynX_caseOpt_le ctx.A ctx.W ee _ _ ρ (he'.dyn ρ hp hρ)
            (fun hx => by rw [hx] at hqe; exact hn.dyn ρ ⟨hp, hqe⟩ hρ)
            (fun x hx => by rw [hx] at hqe hve; exact hs.dyn (.cons x ρ) ⟨hp, hqe⟩ ⟨hve, hρ⟩) }
  · simp only [Bool.not_eq_true] at hq
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (.opt a :: Γ) u := fun ⦃_⦄ v => .succ v
    let ξ_s : ∀ ⦃u⦄, Var (a :: Γ) u → Var (a :: .opt a :: Γ) u := liftRen ξ_wk
    have hl : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.caseOpt ee cn cs) =
        .bind (liftE _ _ _ _ ee)
          (.caseOpt (.var .zero) ((liftC _ _ _ _ cn).renameM ξ_wk) ((liftC _ _ _ _ cs).renameM ξ_s)) := by
      dsimp only [liftC]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl
    have hno := noSamp_of_eq' ctx hl
      (noSamp_liftC_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt ctx.hbad (.caseOpt ee cn cs))
    obtain ⟨_, hwkn⟩ := noSamp_wk_c ctx cn ξ_wk
    obtain ⟨_, hwks⟩ := noSamp_wk_c ctx cs ξ_s
    have h1 : unqueryPtEqC ptEqTag? (ctx.liftReC (.caseOpt ee cn cs)) =
        .bind (unqueryPtEqC ptEqTag? (ctx.liftReE ee))
          (.caseOpt (.var .zero) ((unqueryPtEqC ptEqTag? (ctx.liftReC cn)).renameM ξ_wk)
            ((unqueryPtEqC ptEqTag? (ctx.liftReC cs)).renameM ξ_s)) := by
      rw [liftReC_congr' ctx (.caseOpt ee cn cs) hl hno]
      dsimp only [dropSamplePtC, reSampC, unqueryPtEqC]
      rw [hwkn, hwks, unqueryPtEqC_renameM_eq ptEqTag? _ ξ_wk, unqueryPtEqC_renameM_eq ptEqTag? _ ξ_s]; rfl
    rw [h1]
    refine SessOK.bind he ((SessOK.caseOpt (w := w) (enc := aEnc ℓ Pt) (A := ctx.A) (W := ctx.W)
      (e := .var .zero) (P := fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (envHd ρ'))
      (Qa := fun ρ' x => Qe (envTl ρ') (some x)) (Q := fun ρ' y => Q (envTl ρ') y) (Be := 0)
      (fun ρ' ⟨_, hqe⟩ _ => ⟨trivial, le_rfl, fun x hx => by
        rcases ρ' with _ | ⟨opt, ρ⟩; dsimp only [Expr.eval, Env.get] at hx; subst hx; exact hqe⟩)
      (SessOK.renameM ξ_wk hn fun ρ' ⟨⟨hp, hqe⟩, hnone⟩ hρ' => by
        rcases ρ' with _ | ⟨opt, ρ⟩; dsimp only [Expr.eval, Env.get] at hnone; subst hnone
        exact ⟨ρ, ⟨hp, hqe⟩, hρ'.2, (fun _ _ => rfl), fun _ h => h⟩)
      (SessOK.renameM ξ_s hs fun ρ'' ⟨⟨hp, _⟩, hsome⟩ hρ'' => by
        rcases ρ'' with _ | ⟨x, _ | ⟨opt, ρ⟩⟩
        exact ⟨.cons x ρ, ⟨hp, hsome⟩, ⟨hρ''.1, hρ''.2.2⟩,
          (fun ⦃_⦄ v => by rcases v with _ | v' <;> rfl), fun _ h => h⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega))

private theorem ok_caseSum_any_gen
    (ptEqTag? : (g : ctx.J_rs.Tag) → Option (PtEqTagWit (ctx.J_rs.dom g) (ctx.J_rs.cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ee : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.sum a b))
    (cl : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: Γ) t)
    (cr : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (b :: Γ) t)
    {Qe : Env Γ → (a.denote ⊕ b.denote) → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (unqueryPtEqC ptEqTag? (ctx.liftReE ee)) Qe Be)
    (hl_br : SessOK w (aEnc ℓ Pt) ctx.A ctx.W (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ')))
      (unqueryPtEqC ptEqTag? (ctx.liftReC cl)) (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr_br : SessOK w (aEnc ℓ Pt) ctx.A ctx.W (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ')))
      (unqueryPtEqC ptEqTag? (ctx.liftReC cr)) (fun ρ' z => Q (envTl ρ') z) Bbody) :
    SessOK w (aEnc ℓ Pt) ctx.A ctx.W P
      (unqueryPtEqC ptEqTag? (ctx.liftReC (.caseSum ee cl cr))) Q (Be + Bbody) := by
  by_cases hq : qFree ctx.tbl ee = true
  · rw [ctx.liftReC_caseSum_of_qFree ee cl cr hq]
    have he' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ee) Qe Be := by
      simpa only [ctx.liftReE_of_qFree ee hq, unqueryPtEqC] using he
    exact
      { fits := fun ρ hp hρ => by
          have hfe := he'.fits ρ hp hρ
          have hve := exprFitsW_val w (aEnc ℓ Pt) ee ρ hρ hfe
          have hqe := he'.post ρ hp hρ (ee.eval ρ) (by simp [wireEval, gsupp])
          refine ⟨hfe, ?_⟩
          cases hx : ee.eval ρ with
          | inl x => rw [hx] at hqe hve; exact hl_br.fits (.cons x ρ) ⟨hp, hqe⟩ ⟨hve, hρ⟩
          | inr y => rw [hx] at hqe hve; exact hr_br.fits (.cons y ρ) ⟨hp, hqe⟩ ⟨hve, hρ⟩
        post := fun ρ hp hρ z hz => by
          have hfe := he'.fits ρ hp hρ
          have hve := exprFitsW_val w (aEnc ℓ Pt) ee ρ hρ hfe
          have hqe := he'.post ρ hp hρ (ee.eval ρ) (by simp [wireEval, gsupp])
          dsimp only [unqueryPtEqC, wireEval] at hz
          cases hx : ee.eval ρ with
          | inl x => rw [hx] at hqe hz hve; exact hl_br.post (.cons x ρ) ⟨hp, hqe⟩ ⟨hve, hρ⟩ z hz
          | inr y => rw [hx] at hqe hz hve; exact hr_br.post (.cons y ρ) ⟨hp, hqe⟩ ⟨hve, hρ⟩ z hz
        dyn := fun ρ hp hρ => by
          have hfe := he'.fits ρ hp hρ
          have hve := exprFitsW_val w (aEnc ℓ Pt) ee ρ hρ hfe
          have hqe := he'.post ρ hp hρ (ee.eval ρ) (by simp [wireEval, gsupp])
          exact dynX_caseSum_le ctx.A ctx.W ee _ _ ρ (he'.dyn ρ hp hρ)
            (fun x hx => by rw [hx] at hqe hve; exact hl_br.dyn (.cons x ρ) ⟨hp, hqe⟩ ⟨hve, hρ⟩)
            (fun y hx => by rw [hx] at hqe hve; exact hr_br.dyn (.cons y ρ) ⟨hp, hqe⟩ ⟨hve, hρ⟩) }
  · simp only [Bool.not_eq_true] at hq
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (.sum a b :: Γ) u := fun ⦃_⦄ v => .succ v
    let ξ_l : ∀ ⦃u⦄, Var (a :: Γ) u → Var (a :: .sum a b :: Γ) u := liftRen ξ_wk
    let ξ_r : ∀ ⦃u⦄, Var (b :: Γ) u → Var (b :: .sum a b :: Γ) u := liftRen ξ_wk
    have hl : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.caseSum ee cl cr) =
        .bind (liftE _ _ _ _ ee)
          (.caseSum (.var .zero) ((liftC _ _ _ _ cl).renameM ξ_l) ((liftC _ _ _ _ cr).renameM ξ_r)) := by
      dsimp only [liftC]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl
    have hno := noSamp_of_eq' ctx hl
      (noSamp_liftC_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt ctx.hbad (.caseSum ee cl cr))
    obtain ⟨_, hwkl⟩ := noSamp_wk_c ctx cl ξ_l
    obtain ⟨_, hwkr⟩ := noSamp_wk_c ctx cr ξ_r
    have h1 : unqueryPtEqC ptEqTag? (ctx.liftReC (.caseSum ee cl cr)) =
        .bind (unqueryPtEqC ptEqTag? (ctx.liftReE ee))
          (.caseSum (.var .zero) ((unqueryPtEqC ptEqTag? (ctx.liftReC cl)).renameM ξ_l)
            ((unqueryPtEqC ptEqTag? (ctx.liftReC cr)).renameM ξ_r)) := by
      rw [liftReC_congr' ctx (.caseSum ee cl cr) hl hno]
      dsimp only [dropSamplePtC, reSampC, unqueryPtEqC]
      rw [hwkl, hwkr, unqueryPtEqC_renameM_eq ptEqTag? _ ξ_l, unqueryPtEqC_renameM_eq ptEqTag? _ ξ_r]; rfl
    rw [h1]
    refine SessOK.bind he ((SessOK.caseSum (w := w) (enc := aEnc ℓ Pt) (A := ctx.A) (W := ctx.W)
      (e := .var .zero) (P := fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (envHd ρ'))
      (Qa := fun ρ' x => Qe (envTl ρ') (.inl x)) (Qb := fun ρ' y => Qe (envTl ρ') (.inr y))
      (Q := fun ρ' z => Q (envTl ρ') z) (Be := 0)
      (fun ρ' ⟨_, hqe⟩ _ => ⟨trivial, le_rfl,
        (fun x hx => by rcases ρ' with _ | ⟨sv, ρ⟩; dsimp only [Expr.eval, Env.get] at hx; subst hx; exact hqe),
        (fun y hy => by rcases ρ' with _ | ⟨sv, ρ⟩; dsimp only [Expr.eval, Env.get] at hy; subst hy; exact hqe)⟩)
      (SessOK.renameM ξ_l hl_br fun ρ'' ⟨⟨hp, _⟩, hinl⟩ hρ'' => by
        rcases ρ'' with _ | ⟨x, _ | ⟨sv, ρ⟩⟩
        exact ⟨.cons x ρ, ⟨hp, hinl⟩, ⟨hρ''.1, hρ''.2.2⟩,
          (fun ⦃_⦄ v => by rcases v with _ | v' <;> rfl), fun _ h => h⟩)
      (SessOK.renameM ξ_r hr_br fun ρ'' ⟨⟨hp, _⟩, hinr⟩ hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨sv, ρ⟩⟩
        exact ⟨.cons y ρ, ⟨hp, hinr⟩, ⟨hρ''.1, hρ''.2.2⟩,
          (fun ⦃_⦄ v => by rcases v with _ | v' <;> rfl), fun _ h => h⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega))

private theorem ok_unaryE {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (wrap : ∀ {Δ}, Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Δ a →
      Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Δ b)
    (f : a.denote → b.denote)
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
    {Qa : Env Γ → a.denote → Prop} {Ba : ℕ}
    (ha : ctx.OK P (.ret ea) Qa Ba)
    (hqEq : qFree ctx.tbl (wrap ea) = qFree ctx.tbl ea)
    (hEval : ∀ {Δ} (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Δ a) (ρ : Env Δ),
      (wrap e).eval ρ = f (e.eval ρ))
    (hFits : ∀ {Δ} (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Δ a) (ρ : Env Δ),
      exprFitsW w (aEnc ℓ Pt) (wrap e) ρ ↔ exprFitsW w (aEnc ℓ Pt) e ρ)
    (hWork : ∀ {Δ} (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Δ a) (ρ : Env Δ),
      exprWork ctx.W.f (wrap e) ρ = exprWork ctx.W.f e ρ)
    (hLift : qFree ctx.tbl ea = false →
      liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (wrap ea) =
        .bind (liftE _ _ _ _ ea) (.ret (wrap (.var .zero)))) :
    ctx.OK P (.ret (wrap ea)) (fun ρ y => ∃ p, y = f p ∧ Qa ρ p) Ba := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (wrap ea)) _ Ba
  by_cases hq : qFree ctx.tbl ea = true
  · rw [ctx.liftReE_of_qFree (wrap ea) (hqEq.trans hq)]
    have ha' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ea) Qa Ba := by
      simpa only [SpkLiftCtx.OK, SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree ea hq] using ha
    exact SessOK.ret ctx.A ctx.W
      (fun ρ hp hρ => (hFits ea ρ).2 (ha'.fits ρ hp hρ))
      (fun ρ hp hρ => ⟨ea.eval ρ, hEval ea ρ, ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp])⟩)
      (fun ρ hp hρ => (hWork ea ρ).symm ▸ ha'.dyn ρ hp hρ)
  · simp only [Bool.not_eq_true] at hq
    have hl := hLift hq
    have hno := noSamp_of_eq' ctx hl
      (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (wrap ea))
    rw [liftReE_congr' ctx (wrap ea) hl hno]
    exact (SessOK.bind ha (SessOK.ret ctx.A ctx.W (e := wrap (.var .zero)) (B := 0)
      (fun _ _ _ => (hFits _ _).2 trivial)
      (fun ρ' ⟨_, hqa⟩ _ => by cases ρ'; exact ⟨_, hEval _ _, hqa⟩)
      (fun _ _ _ => (hWork _ _).symm ▸ le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

end UnifiedLiftHelpers

namespace SpkLiftCtxExt

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)

theorem ok_bind {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ a}
    {k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Bc Bk : ℕ}
    (hc : ctx.OK P c Qa Bc)
    (hk : ctx.OK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y) Bk) :
    ctx.OK P (.bind c k) Qb (Bc + Bk) :=
  SessOK.bind hc hk

theorem ok_var {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (v : Var Γ t) : ctx.OK P (.ret (.var v)) (fun ρ y => y = ρ.get v) 0 :=
  SessOK.ret ctx.A ctx.W (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem ok_unit {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    ctx.OK P (.ret .unit) (fun _ y => y = ()) 0 :=
  SessOK.ret ctx.A ctx.W (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem ok_bool {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (b : Bool) :
    ctx.OK P (.ret (.bool b)) (fun _ y => y = b) 0 :=
  SessOK.ret ctx.A ctx.W (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem ok_none {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} :
    ctx.OK P (.ret (.none : Expr _ Γ (.opt a))) (fun _ y => y = none) 0 :=
  SessOK.ret ctx.A ctx.W (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem ok_nil {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} :
    ctx.OK P (.ret (.nil : Expr _ Γ (.list a))) (fun _ y => y = []) 0 :=
  SessOK.ret ctx.A ctx.W (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem ok_nat {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (k : ℕ) (hk : Fits w k) :
    ctx.OK P (.ret (.nat k)) (fun _ y => y = k) 0 :=
  SessOK.ret ctx.A ctx.W (fun _ _ _ => hk) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem ok_renExpr {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : ctx.OK P (.ret e) Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧ (∀ y, Q ρ y → Q' ρ' y)) :
    ctx.OK P' (.ret (renExpr ξ e)) Q' B := by
  rw [renExpr_eq_renameM]; exact ctx.ok_renameM (fun ⦃_⦄ v => ξ v) h hpull

theorem ok_wk1Expr {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : a.denote → Prop} {P' : Env (a :: Γ) → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [a] b)
    {Q : a.denote → b.denote → Prop} {Q' : Env (a :: Γ) → b.denote → Prop} {B : ℕ}
    (h : ctx.OK (fun ρ₀ => P (ρ₀.get .zero)) (.ret e) (fun ρ₀ y => Q (ρ₀.get .zero) y) B)
    (hP : ∀ ρ', P' ρ' → P (envHd ρ')) (hQ : ∀ ρ' y, P' ρ' → Q (envHd ρ') y → Q' ρ' y) :
    ctx.OK P' (.ret (wk1Expr (Γ := Γ) e)) Q' B :=
  ok_renExpr ctx wk1Ren h fun ρ' hp' hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨.cons x .nil, hP (.cons x ρ) hp', ⟨hρ'.1, trivial⟩,
      (fun ⦃_⦄ v => by rcases v with _ | w'; rfl; exact nomatch w'),
      fun y hy => hQ (.cons x ρ) y hp' hy⟩

theorem ok_renComp {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : ctx.OK P cm Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧ (∀ y, Q ρ y → Q' ρ' y)) :
    ctx.OK P' (renComp ξ cm) Q' B := by
  rw [renComp_eq_renameM]; exact ctx.ok_renameM (fun ⦃_⦄ v => ξ v) h hpull

theorem ok_fstE {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod a b))
    {Qa : Env Γ → (a.prod b).denote → Prop} {Ba : ℕ} (ha : ctx.OK P (.ret ea) Qa Ba) :
    ctx.OK P (.ret (.fst ea)) (fun ρ x => ∃ p, x = p.1 ∧ Qa ρ p) Ba :=
  ok_unaryE ctx Expr.fst Prod.fst ea ha rfl (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
    (fun hq => by dsimp only [liftE, guardQ, qFree]; simp only [hq, Bool.false_eq_true, ↓reduceIte])

theorem ok_sndE {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod a b))
    {Qa : Env Γ → (a.prod b).denote → Prop} {Ba : ℕ} (ha : ctx.OK P (.ret ea) Qa Ba) :
    ctx.OK P (.ret (.snd ea)) (fun ρ y => ∃ p, y = p.2 ∧ Qa ρ p) Ba :=
  ok_unaryE ctx Expr.snd Prod.snd ea ha rfl (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
    (fun hq => by dsimp only [liftE, guardQ, qFree]; simp only [hq, Bool.false_eq_true, ↓reduceIte])

theorem ok_notE {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    {Qa : Env Γ → Bool → Prop} {Ba : ℕ} (ha : ctx.OK P (.ret ea) Qa Ba) :
    ctx.OK P (.ret (.not ea)) (fun ρ b => ∃ v, b = !v ∧ Qa ρ v) Ba :=
  ok_unaryE ctx Expr.not (! ·) ea ha rfl (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
    (fun hq => by dsimp only [liftE, guardQ, qFree]; simp only [hq, Bool.false_eq_true, ↓reduceIte])

theorem ok_consE {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
    (eb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list a))
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → List a.denote → Prop} {Ba Bb : ℕ}
    (ha : ctx.OK P (.ret ea) Qa Ba) (hb : ctx.OK P (.ret eb) Qb Bb)
    (hfit : ∀ ρ xs, P ρ → Qb ρ xs → Fits w (xs.length + 1)) :
    ctx.OK P (.ret (.cons ea eb))
      (fun ρ ys => ∃ x xs, ys = x :: xs ∧ Qa ρ x ∧ Qb ρ xs) (Ba + Bb) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.cons ea eb)) _ (Ba + Bb)
  by_cases hq : qFree ctx.tbl (.cons ea eb) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hq
    rw [ctx.liftReE_of_qFree (.cons ea eb) hq]
    have ha' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ea) Qa Ba := by
      simpa only [SpkLiftCtx.OK, SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree ea hqa] using ha
    have hb' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret eb) Qb Bb := by
      simpa only [SpkLiftCtx.OK, SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree eb hqb] using hb
    exact SessOK.ret ctx.A ctx.W
      (fun ρ hp hρ => ⟨ha'.fits ρ hp hρ, hb'.fits ρ hp hρ,
        hfit ρ (eb.eval ρ) hp (hb'.post ρ hp hρ (eb.eval ρ) (by simp [wireEval, gsupp]))⟩)
      (fun ρ hp hρ => ⟨ea.eval ρ, eb.eval ρ, rfl,
        ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp]),
        hb'.post ρ hp hρ (eb.eval ρ) (by simp [wireEval, gsupp])⟩)
      (fun ρ hp hρ => Nat.add_le_add (ha'.dyn ρ hp hρ) (hb'.dyn ρ hp hρ))
  · simp only [Bool.not_eq_true] at hq
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (a :: Γ) u := fun ⦃_⦄ v => .succ v
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.cons ea eb) =
        .bind (liftE _ _ _ _ ea) (.bind ((liftE _ _ _ _ eb).renameM ξ_wk) (.ret (.cons (.var (.succ .zero)) (.var .zero)))) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl
    have hno := noSamp_of_eq' ctx hl
      (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (.cons ea eb))
    obtain ⟨_, hwk⟩ := noSamp_wk_e ctx eb ξ_wk
    have h1 : ctx.liftReE (.cons ea eb) =
        .bind (ctx.liftReE ea) (.bind ((ctx.liftReE eb).renameM ξ_wk) (.ret (.cons (.var (.succ .zero)) (.var .zero)))) := by
      rw [liftReE_congr' ctx (.cons ea eb) hl hno]; dsimp only [dropSamplePtC, reSampC]; rw [hwk]; rfl
    rw [h1]
    exact (SessOK.bind ha (SessOK.bind
      (SessOK.renameM (Q' := fun ρ' y => Qb (envTl ρ') y) ξ_wk hb fun ρ' ⟨hp, _⟩ hρ' => by
        rcases ρ' with _ | ⟨va, ρ⟩; exact ⟨ρ, hp, hρ'.2, (fun _ _ => rfl), fun _ h => h⟩)
      (SessOK.ret ctx.A ctx.W (e := .cons (.var (.succ .zero)) (.var .zero)) (B := 0)
        (fun ρ'' ⟨⟨hp, _⟩, hqb⟩ _ => by rcases ρ'' with _ | ⟨vb, _ | ⟨va, ρ0⟩⟩; exact ⟨trivial, trivial, hfit ρ0 vb hp hqb⟩)
        (fun ρ'' ⟨⟨_, hqa⟩, hqb⟩ _ => by rcases ρ'' with _ | ⟨vb, _ | ⟨va, ρ0⟩⟩; exact ⟨va, vb, rfl, hqa, hqb⟩)
        (fun _ _ _ => le_rfl)))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Generic `qFree`-agnostic `ctx.OK` for any untabled operator `o` (`(ctx.tbl o).isSome = false`). -/
theorem ok_untabled_op
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (hne : o ≠ .inl (.inl (.inr .ptEq))) (htbl : (ctx.tbl o).isSome = false)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o))
    {Qa : Env Γ → ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).denote → Prop}
    {Q : Env Γ → ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o).denote → Prop}
    {Ba Bp : ℕ} (ha : ctx.OK P (.ret ea) Qa Ba)
    (hob : ∀ ρ x, P ρ → Qa ρ x →
      ValFitsW w (aEnc ℓ Pt) ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o) x →
      Fits w (opFitsK * w * ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).ioW o x + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o)
        ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).eval o x) ∧
      1600 * (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost o +
        1600 * (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).ioW o x ≤ Bp ∧
      Q ρ ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).eval o x)) :
    ctx.OK P (.ret (.op o ea)) Q (Ba + Bp) := by
  have hwf : ∀ x, ctx.W.f o x ≤
      1600 * (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost o +
        1600 * (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).ioW o x := fun x =>
    (ctx.wf_le_nonPtEq o hne x).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 1600
      (sessPureOpSz_le_ioW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) ctx.hw64 o x)) _)
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.op o ea)) Q (Ba + Bp)
  by_cases hq : qFree ctx.tbl ea = true
  · have hqo : qFree ctx.tbl (.op o ea) = true := by dsimp only [qFree]; rw [htbl, hq]; rfl
    rw [ctx.liftReE_of_qFree (.op o ea) hqo]
    have ha' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ea) Qa Ba := by
      simpa only [SpkLiftCtx.OK, SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree ea hq] using ha
    have hstep := fun ρ hp hρ =>
      hob ρ (ea.eval ρ) hp (ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp]))
        (exprFitsW_val w (aEnc ℓ Pt) ea ρ hρ (ha'.fits ρ hp hρ))
    exact SessOK.ret ctx.A ctx.W
      (fun ρ hp hρ => ⟨ha'.fits ρ hp hρ, (hstep ρ hp hρ).2.1, (hstep ρ hp hρ).1⟩)
      (fun ρ hp hρ => (hstep ρ hp hρ).2.2.2)
      (fun ρ hp hρ => Nat.add_le_add (ha'.dyn ρ hp hρ) ((hwf _).trans (hstep ρ hp hρ).2.2.1))
  · simp only [Bool.not_eq_true] at hq
    have hqo : qFree ctx.tbl (.op o ea) = false := by dsimp only [qFree]; rw [htbl, hq]; rfl
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.op o ea) =
        .bind (liftE _ _ _ _ ea) (.ret (.op o (.var .zero))) := by
      dsimp only [liftE, guardQ]; simp only [htbl, hqo, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    have hno := noSamp_of_eq' ctx hl
      (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (.op o ea))
    rw [liftReE_congr' ctx (.op o ea) hl hno]
    exact SessOK.bind ha (SessOK.ret ctx.A ctx.W (e := .op o (.var .zero)) (B := Bp)
      (fun ρ' ⟨hp, hqa⟩ hρ' => by rcases ρ' with _ | ⟨x, ρ⟩; obtain ⟨hfio, hvc, _⟩ := hob ρ x hp hqa hρ'.1; exact ⟨trivial, hvc, hfio⟩)
      (fun ρ' ⟨hp, hqa⟩ hρ' => by rcases ρ' with _ | ⟨x, ρ⟩; exact (hob ρ x hp hqa hρ'.1).2.2.2)
      (fun ρ' ⟨hp, hqa⟩ hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩; dsimp only [exprWork, Expr.eval, Env.get]
        exact (Nat.zero_add _).le.trans ((hwf x).trans (hob ρ x hp hqa hρ'.1).2.2.1)))

/-- Compositional `SessOK` for any pure operator `sessPureOp p ea` regardless of `qFree`! -/
theorem ok_pureOpE {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (p : AtomicPureOp)
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (p.dom ℓ Pt))
    {Qa : Env Γ → (p.dom ℓ Pt).denote → Prop} {Q : Env Γ → (p.cod ℓ Pt).denote → Prop} {Ba Bp : ℕ}
    (ha : ctx.OK P (.ret ea) Qa Ba)
    (hValFit : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w (aEnc ℓ Pt) (p.cod ℓ Pt) (p.eval ℓ Pt x))
    (hIoFit : ∀ ρ x, P ρ → Qa ρ x → Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW p x + 1)))
    (hWork : ∀ ρ x, P ρ → Qa ρ x → 1600 * (p.cost ℓ + (atomicPureOps ℓ Pt).ioW p x) ≤ Bp)
    (hQ : ∀ ρ x, P ρ → Qa ρ x → Q ρ (p.eval ℓ Pt x)) :
    ctx.OK P (.ret (sessPureOp p ea)) Q (Ba + Bp) := by
  have hob : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w (aEnc ℓ Pt) (p.dom ℓ Pt) x →
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW p x + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (p.cod ℓ Pt) (p.eval ℓ Pt x) ∧
      1600 * p.cost ℓ + 1600 * (atomicPureOps ℓ Pt).ioW p x ≤ Bp ∧ Q ρ (p.eval ℓ Pt x) :=
    fun ρ x hp hqa _ =>
      ⟨hIoFit ρ x hp hqa, hValFit ρ x hp hqa,
        (Nat.mul_add 1600 (p.cost ℓ) ((atomicPureOps ℓ Pt).ioW p x)).symm.trans_le
          (hWork ρ x hp hqa),
        hQ ρ x hp hqa⟩
  exact ok_untabled_op ctx (.inl (.inl (.inl (.inl p)))) (by rintro ⟨⟩)
    (ctx.tbl_isSome_nonPtEq _ (by rintro ⟨⟩)) ea ha hob

/-- Compositional `SessOK` for `Expr.ite ec ea eb` regardless of `qFree`! -/
theorem ok_iteE {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ec : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (ea eb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {Qc : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop} {Bc Bbody : ℕ}
    (hc : ctx.OK P (.ret ec) Qc Bc)
    (ha : ctx.OK P (.ret ea) (fun ρ y => Qc ρ true → Q ρ y) Bbody)
    (hb : ctx.OK P (.ret eb) (fun ρ y => Qc ρ false → Q ρ y) Bbody) :
    ctx.OK P (.ret (.ite ec ea eb)) Q (Bc + Bbody) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.ite ec ea eb)) Q (Bc + Bbody)
  by_cases hq : qFree ctx.tbl (.ite ec ea eb) = true
  · have hqc' := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hq).1).1
    have hqa' := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hq).1).2
    have hqb' := (Bool.and_eq_true_iff.mp hq).2
    rw [ctx.liftReE_of_qFree (.ite ec ea eb) hq]
    have hc' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ec) Qc Bc := by
      simpa only [SpkLiftCtx.OK, SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree ec hqc'] using hc
    have ha' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ea) (fun ρ y => Qc ρ true → Q ρ y) Bbody := by
      simpa only [SpkLiftCtx.OK, SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree ea hqa'] using ha
    have hb' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret eb) (fun ρ y => Qc ρ false → Q ρ y) Bbody := by
      simpa only [SpkLiftCtx.OK, SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree eb hqb'] using hb
    exact SessOK.ret (w := w) (enc := aEnc ℓ Pt) ctx.A ctx.W
      (fun ρ hp hρ => ⟨hc'.fits ρ hp hρ, by cases ec.eval ρ <;> [exact hb'.fits ρ hp hρ; exact ha'.fits ρ hp hρ]⟩)
      (fun ρ hp hρ => by
        have hqc_v := hc'.post ρ hp hρ (ec.eval ρ) (by simp [wireEval, gsupp])
        dsimp only [Expr.eval]; cases hev : ec.eval ρ <;> rw [hev] at hqc_v
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hb'.post ρ hp hρ (eb.eval ρ) (by simp [wireEval, gsupp]) hqc_v
        · simp only [↓reduceIte]; exact ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp]) hqc_v)
      (fun ρ hp hρ => Nat.add_le_add (hc'.dyn ρ hp hρ) (Nat.max_le.mpr ⟨ha'.dyn ρ hp hρ, hb'.dyn ρ hp hρ⟩))
  · simp only [Bool.not_eq_true] at hq
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (.bool :: Γ) u := fun ⦃_⦄ v => .succ v
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.ite ec ea eb) =
        .bind (liftE _ _ _ _ ec) (.ite (.var .zero) ((liftE _ _ _ _ ea).renameM ξ_wk) ((liftE _ _ _ _ eb).renameM ξ_wk)) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl
    have hno := noSamp_of_eq' ctx hl
      (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (.ite ec ea eb))
    obtain ⟨_, hwka⟩ := noSamp_wk_e ctx ea ξ_wk
    obtain ⟨_, hwkb⟩ := noSamp_wk_e ctx eb ξ_wk
    have h1 : ctx.liftReE (.ite ec ea eb) =
        .bind (ctx.liftReE ec) (.ite (.var .zero) ((ctx.liftReE ea).renameM ξ_wk) ((ctx.liftReE eb).renameM ξ_wk)) := by
      rw [liftReE_congr' ctx (.ite ec ea eb) hl hno]; dsimp only [dropSamplePtC, reSampC]; rw [hwka, hwkb]; rfl
    rw [h1]
    exact SessOK.bind hc ((SessOK.ite (w := w) (enc := aEnc ℓ Pt) (A := ctx.A) (W := ctx.W)
      (b := .var .zero) (Bb := 0) (P := fun ρ' => P (envTl ρ') ∧ Qc (envTl ρ') (envHd ρ'))
      (Q := fun ρ' y => Q (envTl ρ') y) (fun _ _ _ => ⟨trivial, le_rfl⟩)
      (SessOK.renameM ξ_wk ha fun ρ' ⟨⟨hp, hqc_v⟩, ht⟩ hρ' => by
        rcases ρ' with _ | ⟨bv, ρ⟩; dsimp only [Expr.eval, Env.get] at ht; subst ht
        exact ⟨ρ, hp, hρ'.2, (fun _ _ => rfl), fun _ hy => hy hqc_v⟩)
      (SessOK.renameM ξ_wk hb fun ρ' ⟨⟨hp, hqc_v⟩, hf⟩ hρ' => by
        rcases ρ' with _ | ⟨bv, ρ⟩; dsimp only [Expr.eval, Env.get] at hf; subst hf
        exact ⟨ρ, hp, hρ'.2, (fun _ _ => rfl), fun _ hy => hy hqc_v⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega))

/-- Compositional `SessOK` for `Expr.caseOpt ee en es` regardless of `qFree`! -/
theorem ok_caseOptE {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ee : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    (en : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (es : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (a :: Γ) t)
    {Qe : Env Γ → Option a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : ctx.OK P (.ret ee) Qe Be) (hn : ctx.OK (fun ρ => P ρ ∧ Qe ρ none) (.ret en) Q Bbody)
    (hs : ctx.OK (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ'))) (.ret es)
      (fun ρ' y => Q (envTl ρ') y) Bbody) :
    ctx.OK P (.ret (.caseOpt ee en es)) Q (Be + Bbody) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.caseOpt ee en es)) Q (Be + Bbody)
  by_cases hq : qFree ctx.tbl (.caseOpt ee en es) = true
  · have hqe := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hq).1).1
    have hqn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hq).1).2
    have hqs := (Bool.and_eq_true_iff.mp hq).2
    rw [ctx.liftReE_of_qFree (.caseOpt ee en es) hq]
    have he' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ee) Qe Be := by
      simpa only [SpkLiftCtx.OK, SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree ee hqe] using he
    have hn' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W (fun ρ => P ρ ∧ Qe ρ none) (.ret en) Q Bbody := by
      simpa only [SpkLiftCtx.OK, SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree en hqn] using hn
    have hs' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ')))
        (.ret es) (fun ρ' y => Q (envTl ρ') y) Bbody := by
      simpa only [SpkLiftCtx.OK, SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree es hqs] using hs
    exact SessOK.ret (w := w) (enc := aEnc ℓ Pt) ctx.A ctx.W
      (fun ρ hp hρ => by
        have hfe := he'.fits ρ hp hρ; have hve := exprFitsW_val w (aEnc ℓ Pt) ee ρ hρ hfe
        have hqe_v := he'.post ρ hp hρ (ee.eval ρ) (by simp [wireEval, gsupp]); refine ⟨hfe, ?_⟩
        cases hev : ee.eval ρ with
        | none => rw [hev] at hqe_v; exact hn'.fits ρ ⟨hp, hqe_v⟩ hρ
        | some x => rw [hev] at hqe_v hve; exact hs'.fits (.cons x ρ) ⟨hp, hqe_v⟩ ⟨hve, hρ⟩)
      (fun ρ hp hρ => by
        have hfe := he'.fits ρ hp hρ; have hve := exprFitsW_val w (aEnc ℓ Pt) ee ρ hρ hfe
        have hqe_v := he'.post ρ hp hρ (ee.eval ρ) (by simp [wireEval, gsupp]); dsimp only [Expr.eval]
        cases hev : ee.eval ρ with
        | none => rw [hev] at hqe_v; exact hn'.post ρ ⟨hp, hqe_v⟩ hρ (en.eval ρ) (by simp [wireEval, gsupp])
        | some x => rw [hev] at hqe_v hve; exact hs'.post (.cons x ρ) ⟨hp, hqe_v⟩ ⟨hve, hρ⟩ (es.eval (.cons x ρ)) (by simp [wireEval, gsupp]))
      (fun ρ hp hρ => by
        have hfe := he'.fits ρ hp hρ; have hve := exprFitsW_val w (aEnc ℓ Pt) ee ρ hρ hfe
        have hqe_v := he'.post ρ hp hρ (ee.eval ρ) (by simp [wireEval, gsupp]); dsimp only [exprWork]
        cases hev : ee.eval ρ with
        | none => rw [hev] at hqe_v; exact Nat.add_le_add (he'.dyn ρ hp hρ) (hn'.dyn ρ ⟨hp, hqe_v⟩ hρ)
        | some x => rw [hev] at hqe_v hve; exact Nat.add_le_add (he'.dyn ρ hp hρ) (hs'.dyn (.cons x ρ) ⟨hp, hqe_v⟩ ⟨hve, hρ⟩))
  · simp only [Bool.not_eq_true] at hq
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (.opt a :: Γ) u := fun ⦃_⦄ v => .succ v
    let ξ_s : ∀ ⦃u⦄, Var (a :: Γ) u → Var (a :: .opt a :: Γ) u := liftRen ξ_wk
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.caseOpt ee en es) =
        .bind (liftE _ _ _ _ ee) (.caseOpt (.var .zero) ((liftE _ _ _ _ en).renameM ξ_wk) ((liftE _ _ _ _ es).renameM ξ_s)) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl
    have hno := noSamp_of_eq' ctx hl
      (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (.caseOpt ee en es))
    obtain ⟨_, hwkn⟩ := noSamp_wk_e ctx en ξ_wk
    obtain ⟨_, hwks⟩ := noSamp_wk_e ctx es ξ_s
    have h1 : ctx.liftReE (.caseOpt ee en es) =
        .bind (ctx.liftReE ee) (.caseOpt (.var .zero) ((ctx.liftReE en).renameM ξ_wk) ((ctx.liftReE es).renameM ξ_s)) := by
      rw [liftReE_congr' ctx (.caseOpt ee en es) hl hno]; dsimp only [dropSamplePtC, reSampC]; rw [hwkn, hwks]; rfl
    rw [h1]
    exact SessOK.bind he ((SessOK.caseOpt (w := w) (enc := aEnc ℓ Pt) (A := ctx.A) (W := ctx.W)
      (e := .var .zero) (P := fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (envHd ρ'))
      (Qa := fun ρ' x => Qe (envTl ρ') (some x)) (Q := fun ρ' y => Q (envTl ρ') y) (Be := 0)
      (fun ρ' ⟨_, hqe_v⟩ _ => ⟨trivial, le_rfl, fun x hx => by
        rcases ρ' with _ | ⟨opt, ρ⟩; dsimp only [Expr.eval, Env.get] at hx; subst hx; exact hqe_v⟩)
      (SessOK.renameM ξ_wk hn fun ρ' ⟨⟨hp, hqe_v⟩, hnone⟩ hρ' => by
        rcases ρ' with _ | ⟨opt, ρ⟩; dsimp only [Expr.eval, Env.get] at hnone; subst hnone
        exact ⟨ρ, ⟨hp, hqe_v⟩, hρ'.2, (fun _ _ => rfl), fun _ h => h⟩)
      (SessOK.renameM ξ_s hs fun ρ'' ⟨⟨hp, _⟩, hsome⟩ hρ'' => by
        rcases ρ'' with _ | ⟨x, _ | ⟨opt, ρ⟩⟩
        exact ⟨.cons x ρ, ⟨hp, hsome⟩, ⟨hρ''.1, hρ''.2.2⟩,
          (fun ⦃_⦄ v => by rcases v with _ | v' <;> rfl), fun _ h => h⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega))

/-- Compositional `SessOK` for `Comp.ite eb c d` regardless of `qFree`! -/
theorem ok_ite_any {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (eb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (c d : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    {Qb : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop} {Bb Bbody : ℕ}
    (hb : ctx.OK P (.ret eb) Qb Bb)
    (hc : ctx.OK (fun ρ => P ρ ∧ Qb ρ true) c Q Bbody)
    (hd : ctx.OK (fun ρ => P ρ ∧ Qb ρ false) d Q Bbody) :
    ctx.OK P (.ite eb c d) Q (Bb + Bbody) := by
  have h := ok_ite_any_gen ctx (fun _ => none) eb c d
    (by rwa [unqueryPtEqC_none]) (by rwa [unqueryPtEqC_none]) (by rwa [unqueryPtEqC_none])
  rwa [unqueryPtEqC_none] at h

/-- Compositional `SessOK` for `Comp.caseOpt ee cn cs` regardless of `qFree`! -/
theorem ok_caseOpt_any {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ee : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    (cn : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    (cs : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: Γ) t)
    {Qe : Env Γ → Option a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : ctx.OK P (.ret ee) Qe Be)
    (hn : ctx.OK (fun ρ => P ρ ∧ Qe ρ none) cn Q Bbody)
    (hs : ctx.OK (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ'))) cs
      (fun ρ' y => Q (envTl ρ') y) Bbody) :
    ctx.OK P (.caseOpt ee cn cs) Q (Be + Bbody) := by
  have h := ok_caseOpt_any_gen ctx (fun _ => none) ee cn cs
    (by rwa [unqueryPtEqC_none]) (by rwa [unqueryPtEqC_none]) (by rwa [unqueryPtEqC_none])
  rwa [unqueryPtEqC_none] at h

/-- Compositional `SessOK` for `Comp.caseSum ee cl cr` regardless of `qFree`! -/
theorem ok_caseSum_any {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ee : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.sum a b))
    (cl : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: Γ) t)
    (cr : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (b :: Γ) t)
    {Qe : Env Γ → (a.denote ⊕ b.denote) → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : ctx.OK P (.ret ee) Qe Be)
    (hl_br : ctx.OK (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ'))) cl (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr_br : ctx.OK (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ'))) cr (fun ρ' z => Q (envTl ρ') z) Bbody) :
    ctx.OK P (.caseSum ee cl cr) Q (Be + Bbody) := by
  have h := ok_caseSum_any_gen ctx (fun _ => none) ee cl cr
    (by rwa [unqueryPtEqC_none]) (by rwa [unqueryPtEqC_none]) (by rwa [unqueryPtEqC_none])
  rwa [unqueryPtEqC_none] at h

theorem ok_ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (b : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (hno : noPtEqE b = true) (hpure : spkPureOnlyE b = true)
    {c d : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {Bb Bbody : ℕ}
    (hb : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) b ρ ∧ exprWork ctx.W.f b ρ ≤ Bb)
    (hc : ctx.OK (fun ρ => P ρ ∧ b.eval ρ = true) c Q Bbody)
    (hd : ctx.OK (fun ρ => P ρ ∧ b.eval ρ = false) d Q Bbody) :
    ctx.OK P (.ite b c d) Q (Bb + Bbody) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReC (.ite b c d)) Q (Bb + Bbody)
  rw [ctx.liftReC_ite_of_qFree b c d (ctx.qFree_of_pure b hno hpure)]
  exact SessOK.ite hb hc hd

theorem ok_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    (hno : noPtEqE e = true) (hpure : spkPureOnlyE e = true)
    {n : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t}
    {s : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ Be ∧ ∀ x, e.eval ρ = some x → Qa ρ x)
    (hn : ctx.OK (fun ρ => P ρ ∧ e.eval ρ = none) n Q Bbody)
    (hs : ctx.OK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s (fun ρ' y => Q (envTl ρ') y) Bbody) :
    ctx.OK P (.caseOpt e n s) Q (Be + Bbody) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReC (.caseOpt e n s)) Q (Be + Bbody)
  rw [ctx.liftReC_caseOpt_of_qFree e n s (ctx.qFree_of_pure e hno hpure)]
  exact SessOK.caseOpt he hn hs

theorem ok_caseSum {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.sum a b))
    (hno : noPtEqE e = true) (hpure : spkPureOnlyE e = true)
    {l : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: Γ) t}
    {r : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (b :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ Be ∧
        (∀ x, e.eval ρ = .inl x → Qa ρ x) ∧ (∀ y, e.eval ρ = .inr y → Qb ρ y))
    (hl : ctx.OK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) l (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : ctx.OK (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) r (fun ρ' z => Q (envTl ρ') z) Bbody) :
    ctx.OK P (.caseSum e l r) Q (Be + Bbody) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReC (.caseSum e l r)) Q (Be + Bbody)
  rw [ctx.liftReC_caseSum_of_qFree e l r (ctx.qFree_of_pure e hno hpure)]
  exact SessOK.caseSum he hl hr

end SpkLiftCtxExt

/-! ## §2b. Non-`qFree`-Safe `Hop2LiftCtx` Combinators -/

namespace Hop2LiftCtxExt

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)

theorem ok_renExpr {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : hctx.OK P (.ret e) Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧ (∀ y, Q ρ y → Q' ρ' y)) :
    hctx.OK P' (.ret (renExpr ξ e)) Q' B := by
  rw [renExpr_eq_renameM]; exact hctx.ok_renameM (fun ⦃_⦄ v => ξ v) h hpull

theorem ok_wk1Expr {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : a.denote → Prop} {P' : Env (a :: Γ) → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [a] b)
    {Q : a.denote → b.denote → Prop} {Q' : Env (a :: Γ) → b.denote → Prop} {B : ℕ}
    (h : hctx.OK (fun ρ₀ => P (ρ₀.get .zero)) (.ret e) (fun ρ₀ y => Q (ρ₀.get .zero) y) B)
    (hP : ∀ ρ', P' ρ' → P (envHd ρ')) (hQ : ∀ ρ' y, P' ρ' → Q (envHd ρ') y → Q' ρ' y) :
    hctx.OK P' (.ret (wk1Expr (Γ := Γ) e)) Q' B :=
  ok_renExpr hctx wk1Ren h fun ρ' hp' hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨.cons x .nil, hP (.cons x ρ) hp', ⟨hρ'.1, trivial⟩,
      (fun ⦃_⦄ v => by rcases v with _ | w'; rfl; exact nomatch w'),
      fun y hy => hQ (.cons x ρ) y hp' hy⟩

theorem ok_renComp {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : hctx.OK P cm Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧ (∀ y, Q ρ y → Q' ρ' y)) :
    hctx.OK P' (renComp ξ cm) Q' B := by
  rw [renComp_eq_renameM]; exact hctx.ok_renameM (fun ⦃_⦄ v => ξ v) h hpull

theorem ok_letE {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
    (eb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (a :: Γ) u)
    {Qa : Env Γ → a.denote → Prop} {Qu : Env Γ → u.denote → Prop} {Ba Bb : ℕ}
    (ha : hctx.OK P (.ret ea) Qa Ba)
    (hb : hctx.OK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (.ret eb)
      (fun ρ' y => Qu (envTl ρ') y) Bb) :
    hctx.OK P (.ret (.letE ea eb)) Qu (Ba + Bb) := by
  change SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W P
    (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReE (.letE ea eb))) Qu (Ba + Bb)
  by_cases hq : qFree hctx.base.tbl (.letE ea eb) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hq
    rw [hctx.base.liftReE_of_qFree (.letE ea eb) hq]
    have ha' : SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W P (.ret ea) Qa Ba := by
      simpa only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC, SpkLiftCtx.liftReC_ret,
        hctx.base.liftReE_of_qFree ea hqa, unqueryPtEqC] using ha
    have hb' : SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W
        (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (.ret eb) (fun ρ' y => Qu (envTl ρ') y) Bb := by
      simpa only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC, SpkLiftCtx.liftReC_ret,
        hctx.base.liftReE_of_qFree eb hqb, unqueryPtEqC] using hb
    exact SessOK.ret (w := w) (enc := aEnc ℓ Pt) hctx.base.A hctx.base.W
      (fun ρ hp hρ => by
        have hfa := ha'.fits ρ hp hρ
        exact ⟨hfa, hb'.fits (.cons (ea.eval ρ) ρ) ⟨hp, ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp])⟩
          ⟨exprFitsW_val w (aEnc ℓ Pt) ea ρ hρ hfa, hρ⟩⟩)
      (fun ρ hp hρ => by
        have hfa := ha'.fits ρ hp hρ
        exact hb'.post (.cons (ea.eval ρ) ρ) ⟨hp, ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp])⟩
          ⟨exprFitsW_val w (aEnc ℓ Pt) ea ρ hρ hfa, hρ⟩ (eb.eval (.cons (ea.eval ρ) ρ)) (by simp [wireEval, gsupp]))
      (fun ρ hp hρ => by
        have hfa := ha'.fits ρ hp hρ
        exact Nat.add_le_add (ha'.dyn ρ hp hρ)
          (hb'.dyn (.cons (ea.eval ρ) ρ) ⟨hp, ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp])⟩
            ⟨exprFitsW_val w (aEnc ℓ Pt) ea ρ hρ hfa, hρ⟩))
  · simp only [Bool.not_eq_true] at hq
    have hl : liftE (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl (.letE ea eb) =
        .bind (liftE _ _ _ _ ea) (liftE _ _ _ _ eb) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
    have hno := noSamp_of_eq' hctx.base hl
      (noSamp_liftE_local (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl isSamplePt (.letE ea eb))
    rw [liftReE_congr' hctx.base (.letE ea eb) hl hno]; exact SessOK.bind ha hb

theorem ok_pairE {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
    (eb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ b)
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Ba Bb : ℕ}
    (ha : hctx.OK P (.ret ea) Qa Ba) (hb : hctx.OK P (.ret eb) Qb Bb) :
    hctx.OK P (.ret (.pair ea eb)) (fun ρ p => Qa ρ p.1 ∧ Qb ρ p.2) (Ba + Bb) := by
  change SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W P
    (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReE (.pair ea eb))) _ (Ba + Bb)
  by_cases hq : qFree hctx.base.tbl (.pair ea eb) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hq
    rw [hctx.base.liftReE_of_qFree (.pair ea eb) hq]
    have ha' : SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W P (.ret ea) Qa Ba := by
      simpa only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC, SpkLiftCtx.liftReC_ret,
        hctx.base.liftReE_of_qFree ea hqa, unqueryPtEqC] using ha
    have hb' : SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W P (.ret eb) Qb Bb := by
      simpa only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC, SpkLiftCtx.liftReC_ret,
        hctx.base.liftReE_of_qFree eb hqb, unqueryPtEqC] using hb
    exact SessOK.ret (w := w) (enc := aEnc ℓ Pt) hctx.base.A hctx.base.W
      (fun ρ hp hρ => ⟨ha'.fits ρ hp hρ, hb'.fits ρ hp hρ⟩)
      (fun ρ hp hρ => ⟨ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp]),
        hb'.post ρ hp hρ (eb.eval ρ) (by simp [wireEval, gsupp])⟩)
      (fun ρ hp hρ => Nat.add_le_add (ha'.dyn ρ hp hρ) (hb'.dyn ρ hp hρ))
  · simp only [Bool.not_eq_true] at hq
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (a :: Γ) u := fun ⦃_⦄ v => .succ v
    have hl : liftE (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl (.pair ea eb) =
        .bind (liftE _ _ _ _ ea) (.bind ((liftE _ _ _ _ eb).renameM ξ_wk) (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl
    have hno := noSamp_of_eq' hctx.base hl
      (noSamp_liftE_local (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl isSamplePt (.pair ea eb))
    obtain ⟨_, hwk⟩ := noSamp_wk_e hctx.base eb ξ_wk
    have h1 : unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReE (.pair ea eb)) =
        .bind (hctx.liftUqC (.ret ea))
          (.bind ((hctx.liftUqC (.ret eb)).renameM ξ_wk) (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
      rw [liftReE_congr' hctx.base (.pair ea eb) hl hno]
      dsimp only [dropSamplePtC, reSampC, unqueryPtEqC, Hop2LiftCtx.liftUqC, SpkLiftCtx.liftReC_ret]
      rw [hwk, unqueryPtEqC_renameM_eq hctx.ptEqTag? _ ξ_wk]; rfl
    rw [h1]
    exact (SessOK.bind ha (SessOK.bind
      (SessOK.renameM (Q' := fun ρ' y => Qb (envTl ρ') y) ξ_wk hb fun ρ' ⟨hp, _⟩ hρ' => by
        rcases ρ' with _ | ⟨va, ρ⟩; exact ⟨ρ, hp, hρ'.2, (fun _ _ => rfl), fun _ h => h⟩)
      (SessOK.ret (w := w) (enc := aEnc ℓ Pt) hctx.base.A hctx.base.W
        (e := .pair (.var (.succ .zero)) (.var .zero)) (B := 0)
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ'' ⟨⟨_, hqa⟩, hqb⟩ _ => by rcases ρ'' with _ | ⟨vb, _ | ⟨va, ρ0⟩⟩; exact ⟨hqa, hqb⟩)
        (fun _ _ _ => le_rfl)))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_ite_any {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (eb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (c d : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t)
    {Qb : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop} {Bb Bbody : ℕ}
    (hb : hctx.OK P (.ret eb) Qb Bb)
    (hc : hctx.OK (fun ρ => P ρ ∧ Qb ρ true) c Q Bbody)
    (hd : hctx.OK (fun ρ => P ρ ∧ Qb ρ false) d Q Bbody) :
    hctx.OK P (.ite eb c d) Q (Bb + Bbody) :=
  ok_ite_any_gen hctx.base hctx.ptEqTag? eb c d hb hc hd

theorem ok_caseOpt_any {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ee : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    (cn : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t)
    (cs : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) (a :: Γ) t)
    {Qe : Env Γ → Option a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : hctx.OK P (.ret ee) Qe Be)
    (hn : hctx.OK (fun ρ => P ρ ∧ Qe ρ none) cn Q Bbody)
    (hs : hctx.OK (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ'))) cs
      (fun ρ' y => Q (envTl ρ') y) Bbody) :
    hctx.OK P (.caseOpt ee cn cs) Q (Be + Bbody) :=
  ok_caseOpt_any_gen hctx.base hctx.ptEqTag? ee cn cs he hn hs

theorem ok_caseSum_any {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ee : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.sum a b))
    (cl : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) (a :: Γ) t)
    (cr : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) (b :: Γ) t)
    {Qe : Env Γ → (a.denote ⊕ b.denote) → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : hctx.OK P (.ret ee) Qe Be)
    (hl_br : hctx.OK (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ'))) cl (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr_br : hctx.OK (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ'))) cr (fun ρ' z => Q (envTl ρ') z) Bbody) :
    hctx.OK P (.caseSum ee cl cr) Q (Be + Bbody) :=
  ok_caseSum_any_gen hctx.base hctx.ptEqTag? ee cl cr he hl_br hr_br

end Hop2LiftCtxExt

/-! ## §3. Encoding-Length / `Ty.io` Bridges, `GhostSnapWFW`, Wire Parsers, & SPQR State Ops -/

section EncIoAndPureOps

theorem sLayPt_layEnc_eq_bitCodec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (y : t.denote) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) y = (t.bitCodec h).encode y :=
  (sLayPt_layEnc_eq_sLay t h y).trans (sLay_layEnc t h y)

/-- Static bit-length ceiling on `(t.bitCodec h).encode v` from `Sat (aEnc ℓ Pt) t s v`. -/
@[expose] def shpEncCap {ℓ : ℕ} {Pt : Type} : (t : Ty (atomicSig ℓ Pt)) → Shp t → ℕ
  | .base _, s => s.2
  | .unit, _ => 0
  | .bool, _ => 1
  | .nat, s => 2 * bits s + 4
  | .opt t, s => 1 + shpEncCap t s
  | .prod t u, s => shpEncCap t s.1 + shpEncCap u s.2
  | .sum t u, s => 1 + max (shpEncCap t s.1) (shpEncCap u s.2)
  | .list t, s => s.1 * (1 + shpEncCap t s.2) + 1
  | .tbl _, _ => 0

/-- Tighter static bit-length ceiling on `(t.bitCodec h).encode v` from `Sat (aEnc ℓ Pt) t s v`. -/
@[expose] def shpEncCapTight {ℓ : ℕ} {Pt : Type} : (t : Ty (atomicSig ℓ Pt)) → Shp t → ℕ
  | .base _, s => s.2
  | .unit, _ => 0
  | .bool, _ => 1
  | .nat, s => 2 * bits s + 2
  | .opt t, s => 1 + shpEncCapTight t s
  | .prod t u, s => shpEncCapTight t s.1 + shpEncCapTight u s.2
  | .sum t u, s => 1 + max (shpEncCapTight t s.1) (shpEncCapTight u s.2)
  | .list t, s => 1 + s.1 * (1 + shpEncCapTight t s.2)
  | .tbl _, _ => 0

private theorem shpEncCapTight_le_shpEncCap {ℓ : ℕ} {Pt : Type} :
    ∀ (t : Ty (atomicSig ℓ Pt)) (s : Shp t), shpEncCapTight t s ≤ shpEncCap t s
  | .base _, _ | .unit, _ | .bool, _ | .tbl _, _ => le_rfl
  | .nat, s => Nat.add_le_add_left (by decide) (2 * bits s)
  | .opt t, s => Nat.add_le_add_left (shpEncCapTight_le_shpEncCap t s) 1
  | .prod t u, s => Nat.add_le_add (shpEncCapTight_le_shpEncCap t s.1) (shpEncCapTight_le_shpEncCap u s.2)
  | .sum t u, s =>
      Nat.add_le_add_left (max_le_max (shpEncCapTight_le_shpEncCap t s.1) (shpEncCapTight_le_shpEncCap u s.2)) 1
  | .list t, s =>
      (Nat.add_comm 1 _).le.trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left s.1 (Nat.add_le_add_left (shpEncCapTight_le_shpEncCap t s.2) 1)) 1)

/-- Tight encoding-length bound for any `NoTbl` type satisfying `Sat (aEnc ℓ Pt) t s v`. -/
theorem bitCodec_encode_len_le_shpEncCapTight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (s : Shp t) (v : t.denote),
      Sat (aEnc ℓ Pt) t s v → ((t.bitCodec h).encode v).length ≤ shpEncCapTight t s
  | .base _, _, _, _, hv => hv.2
  | .unit, _, _, _, _ => le_rfl
  | .bool, _, _, _, _ => by change (BitCodec.encode _).length ≤ 1; rw [encode_bool_length]
  | .nat, _, s, v, hv => by
      have h1 := encode_nat_length_le v
      have h2 := bits_mono (show v ≤ s from hv)
      change (BitCodec.encode v).length ≤ 2 * bits s + 2
      omega
  | .opt _, _, _, none, _ => Nat.le_add_right 1 _
  | .opt t, h, s, some a, hv => by
      have ih := bitCodec_encode_len_le_shpEncCapTight t h s a hv
      change (true :: (t.bitCodec h).encode a).length ≤ 1 + shpEncCapTight t s
      rw [List.length_cons]
      omega
  | .prod t u, h, s, v, hv => by
      change ((t.bitCodec h.1).encode v.1 ++ (u.bitCodec h.2).encode v.2).length ≤ _
      rw [List.length_append]
      exact Nat.add_le_add (bitCodec_encode_len_le_shpEncCapTight t h.1 s.1 v.1 hv.1)
        (bitCodec_encode_len_le_shpEncCapTight u h.2 s.2 v.2 hv.2)
  | .sum t u, h, s, .inl a, hv => by
      have ih := (bitCodec_encode_len_le_shpEncCapTight t h.1 s.1 a hv).trans (Nat.le_max_left _ (shpEncCapTight u s.2))
      change (false :: (t.bitCodec h.1).encode a).length ≤ 1 + max (shpEncCapTight t s.1) (shpEncCapTight u s.2)
      rw [List.length_cons]
      omega
  | .sum t u, h, s, .inr b, hv => by
      have ih := (bitCodec_encode_len_le_shpEncCapTight u h.2 s.2 b hv).trans (Nat.le_max_right (shpEncCapTight t s.1) _)
      change (true :: (u.bitCodec h.2).encode b).length ≤ 1 + max (shpEncCapTight t s.1) (shpEncCapTight u s.2)
      rw [List.length_cons]
      omega
  | .list t, h, s, xs, ⟨hlen, hel⟩ => by
      have hrec : ∀ l : List t.denote,
          (∀ x ∈ l, ((t.bitCodec h).encode x).length ≤ shpEncCapTight t s.2) →
          (((Ty.list t).bitCodec h).encode l).length ≤ 1 + l.length * (1 + shpEncCapTight t s.2) := by
        intro l hl
        induction l with
        | nil =>
            change [false].length ≤ 1 + 0 * (1 + shpEncCapTight t s.2)
            rw [List.length_singleton]
            omega
        | cons a l' ih =>
            change (true :: ((t.bitCodec h).encode a ++ ((Ty.list t).bitCodec h).encode l')).length ≤ _
            rw [List.length_cons, List.length_append, List.length_cons, Nat.succ_mul]
            have ha := hl a List.mem_cons_self
            have hl' := ih fun x hx => hl x (List.mem_cons_of_mem a hx)
            omega
      exact (hrec xs fun x hx => bitCodec_encode_len_le_shpEncCapTight t h s.2 x (hel x hx)).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) 1)
  | .tbl _, h, _, _, _ => h.elim

theorem bitCodec_encode_len_le_shpEncCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (s : Shp t) (v : t.denote),
      Sat (aEnc ℓ Pt) t s v → ((t.bitCodec h).encode v).length ≤ shpEncCap t s :=
  fun t h s v hv =>
    (bitCodec_encode_len_le_shpEncCapTight t h s v hv).trans (shpEncCapTight_le_shpEncCap t s)

/-- Types built from non-empty-encoding sorts: every value encodes in `≥ 1` bit and satisfies
`t.io v ≤ 2 * |encode v| - 1`. -/
@[expose] def noPtUnit {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Bool
  | .base (.bytes _) | .base (.pbytes _)
  | .base .u8 | .base .u32 | .base .pu32 | .base .u64
  | .base .bv128 | .base .bv256 | .base .bv512 | .base .pk | .base .idKey => true
  | .base _ => false
  | .bool => true
  | .unit | .nat | .tbl _ => false
  | .opt t | .list t => noPtUnit t
  | .prod t u | .sum t u => noPtUnit t && noPtUnit u

theorem noPtUnit_noTbl {ℓ : ℕ} {Pt : Type} :
    ∀ (t : Ty (atomicSig ℓ Pt)), noPtUnit t = true → t.NoTbl
  | .base _, _ | .bool, _ => trivial
  | .unit, h | .nat, h | .tbl _, h => Bool.noConfusion h
  | .opt t, h | .list t, h => noPtUnit_noTbl t h
  | .prod t u, h | .sum t u, h =>
      ⟨noPtUnit_noTbl t (Bool.and_eq_true_iff.mp h).1, noPtUnit_noTbl u (Bool.and_eq_true_iff.mp h).2⟩

theorem noPtUnit_io_le_two_mul_encode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)), noPtUnit t = true → ∀ (h : t.NoTbl) (y : t.denote),
      1 ≤ ((t.bitCodec h).encode y).length ∧ t.io y ≤ 2 * ((t.bitCodec h).encode y).length - 1
  | .base b, hno, _, y => by
      cases b <;> first | exact Bool.noConfusion hno | skip
      · change 1 ≤ (aEnc ℓ Pt (.pbytes _) y).length ∧
          (y.length + 31) / 32 + 1 ≤ 2 * (aEnc ℓ Pt (.pbytes _) y).length - 1
        rw [aEnc_pbytes_length]; omega
      · change 1 ≤ (BitCodec.encode y.toBitVec).length ∧ 1 ≤ 2 * (BitCodec.encode y.toBitVec).length - 1
        rw [encode_bv_length]; decide
      · change 1 ≤ (aEnc ℓ Pt (.bytes _) y).length ∧
          (y.length + 31) / 32 + 1 ≤ 2 * (aEnc ℓ Pt (.bytes _) y).length - 1
        rw [aEnc_bytes_length]; omega
      all_goals
        first
        | (change 1 ≤ (BitCodec.encode y).length ∧ 1 ≤ 2 * (BitCodec.encode y).length - 1; rw [encode_bv_length]; decide)
        | (change 1 ≤ (BitCodec.encode y).length ∧ 2 ≤ 2 * (BitCodec.encode y).length - 1; rw [encode_bv_length]; decide)
        | (change 1 ≤ (BitCodec.encode y).length ∧ 2 ≤ 2 * (BitCodec.encode y).length - 1; rw [pk_len]; decide)
        | (change 1 ≤ (BitCodec.encode y).length ∧ 2 ≤ 2 * (BitCodec.encode y).length - 1; rw [encode_identityKey_len]; decide)
  | .bool, _, _, y => by
      change 1 ≤ (BitCodec.encode y).length ∧ 1 ≤ 2 * (BitCodec.encode y).length - 1
      rw [encode_bool_length]; decide
  | .unit, hno, _, _ | .nat, hno, _, _ | .tbl _, hno, _, _ => Bool.noConfusion hno
  | .opt _, _, _, none => ⟨le_rfl, le_rfl⟩
  | .opt t, hno, h, some a => by
      obtain ⟨h1, h2⟩ := noPtUnit_io_le_two_mul_encode t hno h a
      change 1 ≤ (true :: (t.bitCodec h).encode a).length ∧
        1 + t.io a ≤ 2 * (true :: (t.bitCodec h).encode a).length - 1
      rw [List.length_cons]; omega
  | .prod t u, hno, h, y => by
      obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.mp hno
      obtain ⟨h1, h2⟩ := noPtUnit_io_le_two_mul_encode t ht h.1 y.1
      obtain ⟨h3, h4⟩ := noPtUnit_io_le_two_mul_encode u hu h.2 y.2
      change 1 ≤ ((t.bitCodec h.1).encode y.1 ++ (u.bitCodec h.2).encode y.2).length ∧
        1 + t.io y.1 + u.io y.2 ≤ 2 * ((t.bitCodec h.1).encode y.1 ++ (u.bitCodec h.2).encode y.2).length - 1
      rw [List.length_append]; omega
  | .sum t _, hno, h, .inl a => by
      obtain ⟨h1, h2⟩ := noPtUnit_io_le_two_mul_encode t (Bool.and_eq_true_iff.mp hno).1 h.1 a
      change 1 ≤ (false :: (t.bitCodec h.1).encode a).length ∧
        1 + t.io a ≤ 2 * (false :: (t.bitCodec h.1).encode a).length - 1
      rw [List.length_cons]; omega
  | .sum _ u, hno, h, .inr b => by
      obtain ⟨h1, h2⟩ := noPtUnit_io_le_two_mul_encode u (Bool.and_eq_true_iff.mp hno).2 h.2 b
      change 1 ≤ (true :: (u.bitCodec h.2).encode b).length ∧
        1 + u.io b ≤ 2 * (true :: (u.bitCodec h.2).encode b).length - 1
      rw [List.length_cons]; omega
  | .list t, hno, h, xs => by
      induction xs with
      | nil => exact ⟨le_rfl, le_rfl⟩
      | cons a l ih =>
          obtain ⟨ha1, ha2⟩ := noPtUnit_io_le_two_mul_encode t hno h a
          obtain ⟨hl1, hl2⟩ := ih
          change 1 ≤ (true :: ((t.bitCodec h).encode a ++ ((Ty.list t).bitCodec h).encode l)).length ∧
            1 + (t.io a + (l.map t.io).sum) ≤
              2 * (true :: ((t.bitCodec h).encode a ++ ((Ty.list t).bitCodec h).encode l)).length - 1
          change 1 + (l.map t.io).sum ≤ _ at hl2
          rw [List.length_cons, List.length_append]; omega

theorem spqrChain_noTbl {ℓ : ℕ} {Pt : Type} : (spqrChainT (ℓ := ℓ) (Pt := Pt)).NoTbl :=
  noPtUnit_noTbl _ rfl

theorem spqrStateParts_noTbl {ℓ : ℕ} {Pt : Type} : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).NoTbl :=
  noPtUnit_noTbl _ rfl

theorem spqrStatePartsConstShp_enc_le {ℓ : ℕ} {Pt : Type} :
    shpEncCap (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)) spqrStatePartsConstShp ≤ 6000000 := by
  dsimp only [spqrStatePartsT, spqrVnT, spqrChainT, spqrEpochLinkT, spqrDirT, spqrPrevEntryT,
    spqrParamsT, U32, U64, BV256, B, spqrStatePartsConstShp, shpEncCap]
  decide

theorem caps_spqrStatePartsConstShp {ℓ w : ℕ} {Pt : Type} (hw64 : 64 ≤ w) :
    Caps w (.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))) spqrStatePartsConstShp := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun k hk => lt_of_lt_of_le hk h2pow
  dsimp only [spqrStatePartsT, spqrVnT, spqrChainT, spqrEpochLinkT, spqrDirT, spqrPrevEntryT,
    spqrParamsT, U32, U64, BV256, B, spqrStatePartsConstShp, Caps]
  repeat' constructor
  all_goals exact hf _ (by decide)

/-- Direct `SessOK` for `sessPureOp .ghostStateJoin ep` (`Ba + 2 ^ 32`). -/
theorem ok_ghostStateJoin {ℓ w epMax : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) (hep144 : epMax ≤ 2 ^ 144)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ep : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ ghostPartsT)
    {Qp : Env Γ → (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote → Prop} {Ba : ℕ}
    (hp : ctx.OK P (.ret ep)
      (fun ρ p => Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostJoinPartsShpW epMax) p ∧ Qp ρ p) Ba) :
    ctx.OK P (.ret (sessPureOp .ghostStateJoin ep))
      (fun ρ g => GhostSnapWFW epMax g ∧ ∃ p, g = ghostJoinEval p ∧ Qp ρ p) (Ba + 2 ^ 32) :=
  SpkLiftCtxExt.ok_pureOpE ctx .ghostStateJoin ep hp
    (fun _ _ _ ⟨hsat, _⟩ => (ghostJoinEval_wfW_and_fits ctx.hw64 ctx.hw192 hep144 hsat).2.1)
    (fun _ _ _ ⟨hsat, _⟩ => (ghostJoinEval_wfW_and_fits ctx.hw64 ctx.hw192 hep144 hsat).2.2.2)
    (fun _ p _ ⟨hsat, _⟩ => by
      have hio := (ghostJoinEval_wfW_and_fits ctx.hw64 ctx.hw192 hep144 hsat).2.2.1
      have hc : AtomicPureOp.cost ℓ .ghostStateJoin = 16 := rfl; rw [hc]; omega)
    (fun _ p _ ⟨hsat, hqp⟩ =>
      ⟨(ghostJoinEval_wfW_and_fits ctx.hw64 ctx.hw192 hep144 hsat).1, p, rfl, hqp⟩)

/-- I/O size bound for an option value given a uniform bound `c` on `some` payloads. -/
theorem opt_io_le_c {S : Sig} {t : Ty S} {c : ℕ} (o : Option t.denote)
    (h : ∀ a, o = some a → t.io a ≤ c) : (Ty.opt t).io o ≤ 1 + c := by
  cases o with | none => exact Nat.le_add_right 1 c | some a => exact Nat.add_le_add_left (h a rfl) 1

/-- I/O size bound for a pair value from component bounds `ca` and `cb`. -/
theorem prod_io_le_c {S : Sig} {a b : Ty S} {x : (a.prod b).denote} {ca cb : ℕ}
    (ha : a.io x.1 ≤ ca) (hb : b.io x.2 ≤ cb) : (a.prod b).io x ≤ 1 + ca + cb :=
  Nat.add_le_add (Nat.add_le_add_left ha 1) hb

/-- I/O size bound for a list of length `≤ m` whose elements each have I/O size `≤ c`. -/
theorem list_io_le_c {S : Sig} {a : Ty S} (c m : ℕ) (xs : List a.denote)
    (hm : xs.length ≤ m) (h : ∀ x ∈ xs, a.io x ≤ c) : a.list.io xs ≤ 1 + c * m := by
  have hsum : (xs.map a.io).sum ≤ c * xs.length := by
    clear hm
    induction xs with
    | nil => simp
    | cons x l ih =>
        have hx := h x List.mem_cons_self
        have hl := ih fun y hy => h y (List.mem_cons_of_mem x hy)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
        omega
  exact Nat.add_le_add_left (hsum.trans (Nat.mul_le_mul_left c hm)) 1

/-- Word-width fit for `opFitsK * w * (io + 1)` under `64 ≤ w ≤ 192` and `16 * 192 * (B + 1) < 2 ^ 64`. -/
theorem fitsW_opFitsK {w io B : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hio : io ≤ B) (hB : 16 * 192 * (B + 1) < 2 ^ 64) :
    Fits w (opFitsK * w * (io + 1)) := by
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (Nat.add_le_add_right hio 1)
  exact lt_of_lt_of_le (by dsimp only [opFitsK]; omega) (Nat.pow_le_pow_right (by decide) hw64)

/-- Constant I/O bound (`≤ 2 ^ 17`) for optional SPQR state parts satisfying `spqrStatePartsConstShp`. -/
theorem spqrStateParts_io_of_constShp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (y : (Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).denote)
    (hy : Sat (aEnc ℓ Pt) (.opt spqrStatePartsT) spqrStatePartsConstShp y) :
    (Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).io y ≤ 2 ^ 17 := by
  refine (opt_io_le_c (c := 60000) y fun ⟨v1?, vn?, ch?⟩ hp => ?_).trans (by decide)
  subst hp
  have hv1 : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? ≤ 2002 :=
    opt_io_le_c (c := 2001) v1? fun bs hbs => by
      subst hbs; have : (bs.length + 31) / 32 ≤ 2000 := hy.1.1; show (bs.length + 31) / 32 + 1 ≤ 2001; omega
  have hvn : (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? ≤ 20 :=
    opt_io_le_c (c := 19) vn? fun vn hvn0 => by
      subst hvn0; have : (vn.1.length + 31) / 32 ≤ 2 := hy.2.1.1.1
      have hcp := opt_io_le_c (t := spqrParamsT (ℓ := ℓ) (Pt := Pt)) (c := 3) vn.2.2.2 fun _ _ => le_rfl
      exact (prod_io_le_c (ca := 3) (by show (vn.1.length + 31) / 32 + 1 ≤ 3; omega)
        (prod_io_le_c (ca := 1) le_rfl (prod_io_le_c (ca := 1) le_rfl hcp))).trans (by decide)
  have hdir : ∀ (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote),
      Sat (aEnc ℓ Pt) spqrDirT ((1, 32), ((2, 577), ((2201, ((1, 32), (1, 256))), (1, 316)))) d →
      (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d ≤ 6620 := fun d hd => by
    have : (d.2.1.length + 31) / 32 ≤ 2 := hd.2.1.1
    have htl := hd.2.2.2.2; change (aEnc ℓ Pt (.bytes 35) d.2.2.2).length ≤ 316 at htl; rw [aEnc_bytes_length] at htl
    have hes := list_io_le_c (a := spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) 3 2201 d.2.2.1 hd.2.2.1.1 fun _ _ => le_rfl
    exact (prod_io_le_c (ca := 1) le_rfl (prod_io_le_c (ca := 3) (by show (d.2.1.length + 31) / 32 + 1 ≤ 3; omega)
      (prod_io_le_c hes (cb := 3) (by show (d.2.2.2.length + 31) / 32 + 1 ≤ 3; omega)))).trans (by decide)
  have hch : (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch? ≤ 54000 :=
    opt_io_le_c (c := 53999) ch? fun ch hch0 => by
      subst hch0; have : (ch.2.2.2.1.length + 31) / 32 ≤ 2 := hy.2.2.2.2.2.1.1
      have hcp := opt_io_le_c (t := spqrParamsT (ℓ := ℓ) (Pt := Pt)) (c := 3) ch.2.2.2.2.2 fun _ _ => le_rfl
      have hlks := list_io_le_c (a := spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) 13245 4 ch.2.2.1 hy.2.2.2.2.1.1 fun lk hlk => by
        have hs := hy.2.2.2.2.1.2 lk hlk
        exact (prod_io_le_c (opt_io_le_c (c := 6620) lk.1 fun d hd => hdir d (by have h := hs.1; rw [hd] at h; exact h))
          (opt_io_le_c (c := 6620) lk.2 fun d hd => hdir d (by have h := hs.2; rw [hd] at h; exact h))).trans (by decide)
      exact (prod_io_le_c (ca := 1) le_rfl (prod_io_le_c (ca := 1) le_rfl
        (prod_io_le_c hlks (prod_io_le_c (ca := 3) (by show (ch.2.2.2.1.length + 31) / 32 + 1 ≤ 3; omega)
          (prod_io_le_c (ca := 1) le_rfl hcp))))).trans (by decide)
  exact (prod_io_le_c hv1 (prod_io_le_c hvn hch)).trans (by decide)

section SpkPureOps

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)

/-- Tight `SessOK` for `sessPureOp .spqrStateSplit eraw` (`Ba + 2 ^ 30`). -/
theorem ok_spqrStateSplit_core {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (eraw : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32))
    {Qr : Env Γ → Bytes → Prop} {Ba : ℕ}
    (hraw : ctx.OK P (.ret eraw) (fun ρ raw => (aEnc ℓ Pt (.bytes 32) raw).length ≤ 2 ^ 25 ∧ Qr ρ raw) Ba) :
    ctx.OK P (.ret (sessPureOp .spqrStateSplit eraw))
      (fun ρ out =>
        Sat (aEnc ℓ Pt) (.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))) spqrStatePartsConstShp out ∧
        (((Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).bitCodec spqrStateParts_noTbl).encode out).length ≤ 6000001 ∧
        ∃ raw, out = spqrSplitEval raw ∧ Qr ρ raw) (Ba + 2 ^ 30) := by
  have hCore : ∀ raw : Bytes, (aEnc ℓ Pt (.bytes 32) raw).length ≤ 2 ^ 25 →
      Sat (aEnc ℓ Pt) (.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))) spqrStatePartsConstShp (spqrSplitEval raw) ∧
      (((Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).bitCodec spqrStateParts_noTbl).encode (spqrSplitEval raw)).length ≤ 6000001 ∧
      (atomicPureOps ℓ Pt).ioW .spqrStateSplit raw ≤ 2 ^ 18 := fun raw hlen => by
    have h9 := aEnc_bytes_length ℓ Pt 32 raw
    have hsat_out : Sat (aEnc ℓ Pt) (.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))) spqrStatePartsConstShp (spqrSplitEval raw) :=
      (outerPureHooks_sound ℓ Pt ctx.hPt768 .spqrStateSplit (2 ^ 21, 2 ^ 25) raw
        ⟨by show (raw.length + 32 - 1) / 32 ≤ 2 ^ 21; omega, hlen⟩).1
    have henc_out : (((Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).bitCodec spqrStateParts_noTbl).encode (spqrSplitEval raw)).length ≤
        1 + shpEncCap (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)) spqrStatePartsConstShp :=
      bitCodec_encode_len_le_shpEncCap (.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)))
        spqrStateParts_noTbl spqrStatePartsConstShp (spqrSplitEval raw) hsat_out
    have hcap := spqrStatePartsConstShp_enc_le (ℓ := ℓ) (Pt := Pt)
    have hyio := spqrStateParts_io_of_constShp (spqrSplitEval raw) hsat_out
    refine ⟨hsat_out, by omega, ?_⟩
    change ((raw.length + 31) / 32 + 1) + (Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).io (spqrSplitEval raw) ≤ _
    omega
  exact SpkLiftCtxExt.ok_pureOpE (Bp := 2 ^ 30) ctx .spqrStateSplit eraw hraw
    (fun _ raw _ ⟨hlen, _⟩ => valFitsW_of_sat (aEnc ℓ Pt) w _ _ _ (caps_spqrStatePartsConstShp ctx.hw64) (hCore raw hlen).1)
    (fun _ raw _ ⟨hlen, _⟩ => fitsW_opFitsK ctx.hw64 ctx.hw192 (hCore raw hlen).2.2 (by decide))
    (fun _ raw _ ⟨hlen, _⟩ => by
      have hioW := (hCore raw hlen).2.2; have hc : AtomicPureOp.cost ℓ .spqrStateSplit = 11200 := rfl; rw [hc]; omega)
    (fun _ raw _ ⟨hlen, hqr⟩ => ⟨(hCore raw hlen).1, (hCore raw hlen).2.1, raw, rfl, hqr⟩)

/-- Direct `SessOK` for `sessPureOp .spqrStateSplit eraw` (`Ba + 2 ^ 35`). -/
theorem ok_spqrStateSplit {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (eraw : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32))
    {Qr : Env Γ → Bytes → Prop} {Ba : ℕ}
    (hraw : ctx.OK P (.ret eraw) (fun ρ raw => (aEnc ℓ Pt (.bytes 32) raw).length ≤ 2 ^ 25 ∧ Qr ρ raw) Ba) :
    ctx.OK P (.ret (sessPureOp .spqrStateSplit eraw))
      (fun ρ out =>
        Sat (aEnc ℓ Pt) (.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))) spqrStatePartsConstShp out ∧
        (((Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).bitCodec spqrStateParts_noTbl).encode out).length ≤ 6000001 ∧
        ∃ raw, out = spqrSplitEval raw ∧ Qr ρ raw) (Ba + 2 ^ 35) :=
  (ok_spqrStateSplit_core ctx eraw hraw).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Parametric `SessOK` for `sessPureOp .spqrStateJoin eparts` from an input `Ty.io` ceiling `ioMax`. -/
theorem ok_spqrStateJoin_of_io {ioMax Bjoin : ℕ}
    (hioMax : 16 * 192 * (ioMax + 11002) < 2 ^ 64)
    (hBjoin : 1600 * (11200 + (ioMax + 11001)) ≤ Bjoin)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (eparts : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ spqrStatePartsT)
    {Qp : Env Γ → (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote → Prop} {Ba : ℕ}
    (hp : ctx.OK P (.ret eparts)
      (fun ρ parts => (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io parts ≤ ioMax ∧ Qp ρ parts) Ba) :
    ctx.OK P (.ret (sessPureOp .spqrStateJoin eparts))
      (fun ρ raw =>
        Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) raw ∧
        (aEnc ℓ Pt (.bytes 32) raw).length ≤ 9 * 352000 + 1 ∧
        ∃ parts, raw = spqrJoinEval parts ∧ Qp ρ parts) (Ba + Bjoin) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) ctx.hw64
  have hout : ∀ parts : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote,
      (spqrJoinEval parts).length ≤ 352000 ∧ Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) (spqrJoinEval parts) := fun parts => by
    have hlen : (spqrJoinEval parts).length ≤ 352000 := List.length_take_le (32 * 11000) _
    refine ⟨hlen, by show ((spqrJoinEval parts).length + 32 - 1) / 32 ≤ 11000; omega, ?_⟩
    show (aEnc ℓ Pt (.bytes 32) (spqrJoinEval parts)).length ≤ 9 * 352000 + 1; rw [aEnc_bytes_length]; omega
  have hioW : ∀ parts : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote,
      (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io parts ≤ ioMax →
      (atomicPureOps ℓ Pt).ioW .spqrStateJoin parts ≤ ioMax + 11001 := fun parts hio_in => by
    have hlen_out := (hout parts).1
    have hio_out : (B (ℓ := ℓ) (Pt := Pt) 32).io (spqrJoinEval parts) ≤ 11001 := by
      show ((spqrJoinEval parts).length + 31) / 32 + 1 ≤ 11001; omega
    change (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io parts + (B (ℓ := ℓ) (Pt := Pt) 32).io (spqrJoinEval parts) ≤ _; omega
  exact SpkLiftCtxExt.ok_pureOpE ctx .spqrStateJoin eparts hp
    (fun _ parts _ _ => valFitsW_of_sat (aEnc ℓ Pt) w (B 32) _ _
      (lt_of_lt_of_le (by decide : 9 * 352000 + 1 < 2 ^ 64) h2pow) (hout parts).2)
    (fun _ parts _ ⟨hio_in, _⟩ => fitsW_opFitsK ctx.hw64 ctx.hw192 (hioW parts hio_in) hioMax)
    (fun _ parts _ ⟨hio_in, _⟩ => by
      have hi := hioW parts hio_in; have hc : AtomicPureOp.cost ℓ .spqrStateJoin = 11200 := rfl; rw [hc]; omega)
    (fun _ parts _ ⟨_, hqp⟩ => ⟨(hout parts).2, (hout parts).2.2, parts, rfl, hqp⟩)

/-- Direct `SessOK` for `sessPureOp .spqrStateJoin eparts` (`Ba + 2 ^ 36`). -/
theorem ok_spqrStateJoin {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (eparts : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ spqrStatePartsT)
    {Qp : Env Γ → (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote → Prop} {Ba : ℕ}
    (hp : ctx.OK P (.ret eparts)
      (fun ρ parts =>
        (((spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).bitCodec spqrStateParts_noTbl).encode parts).length ≤ 2 ^ 24 ∧ Qp ρ parts) Ba) :
    ctx.OK P (.ret (sessPureOp .spqrStateJoin eparts))
      (fun ρ raw =>
        Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) raw ∧
        (aEnc ℓ Pt (.bytes 32) raw).length ≤ 9 * 352000 + 1 ∧
        ∃ parts, raw = spqrJoinEval parts ∧ Qp ρ parts) (Ba + 2 ^ 36) :=
  ok_spqrStateJoin_of_io ctx (ioMax := 2 ^ 25) (Bjoin := 2 ^ 36) (by decide) (by decide) eparts
    (hp.conseq (fun _ h => h) (fun _ parts _ ⟨henc, hqp⟩ =>
      ⟨(noPtUnit_io_le_two_mul_encode (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)) rfl spqrStateParts_noTbl parts).2.trans
        (by omega), hqp⟩) le_rfl)

/-- Tight `SessOK` for `sessPureOp .signalMsgParse ec` (`Ba + 24 * B_wire + 64 * ℓ + 2 ^ 17`). -/
theorem ok_signalMsgParse_core (B_wire : ℕ) (hWireSmall : Fits w B_wire)
    (hIoFit : Fits w (opFitsK * w * (4 * (B_wire / 288 + 1) + 25)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ec : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32))
    {Qc : Env Γ → Bytes → Prop} {Ba : ℕ}
    (hc : ctx.OK P (.ret ec) (fun ρ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire ∧ Qc ρ c) Ba) :
    ctx.OK P (.ret (sessPureOp .signalMsgParse ec))
      (fun ρ out =>
        Sat (aEnc ℓ Pt) (.opt (signalParsedT (ℓ := ℓ) (Pt := Pt)))
          (((1, 8), ((2, 256), ((1, 32), (1, 32)))),
            ((B_wire / 288 + 1, B_wire), ((B_wire / 288 + 1, B_wire), (B_wire / 288 + 1, B_wire)))) out ∧
        ∃ c, out = AtomicPureOp.eval ℓ Pt .signalMsgParse c ∧ Qc ρ c)
      (Ba + 24 * B_wire + 64 * ℓ + 2 ^ 17) := by
  let bs : ℕ × ℕ := (B_wire / 288 + 1, B_wire)
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) ctx.hw64
  have hCaps : Caps w (.opt (signalParsedT (ℓ := ℓ) (Pt := Pt)))
      (((1, 8), ((2, 256), ((1, 32), (1, 32)))), (bs, (bs, bs))) := by
    have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun k hk => lt_of_lt_of_le hk h2pow
    dsimp only [signalParsedT, signalHdrT, U8, PK, U32, B, Caps]
    exact ⟨⟨hf _ (by decide), ⟨hf _ (by decide), ⟨hf _ (by decide), hf _ (by decide)⟩⟩⟩, ⟨hWireSmall, ⟨hWireSmall, hWireSmall⟩⟩⟩
  have hSat : ∀ c : Bytes, (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire →
      Sat (aEnc ℓ Pt) (.opt (signalParsedT (ℓ := ℓ) (Pt := Pt)))
        (((1, 8), ((2, 256), ((1, 32), (1, 32)))), (bs, (bs, bs))) (AtomicPureOp.eval ℓ Pt .signalMsgParse c) := fun c hlen => by
    have h9 := aEnc_bytes_length ℓ Pt 32 c
    exact (outerPureHooks_sound ℓ Pt ctx.hPt768 .signalMsgParse bs c
      ⟨by show (c.length + 32 - 1) / 32 ≤ B_wire / 288 + 1; omega, hlen⟩).1
  have hioW : ∀ c : Bytes, (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire →
      (atomicPureOps ℓ Pt).ioW .signalMsgParse c ≤ 4 * (B_wire / 288 + 1) + 24 := fun c hlen => by
    have h9 := aEnc_bytes_length ℓ Pt 32 c; have hsat_out := hSat c hlen
    have hio_in : (B (ℓ := ℓ) (Pt := Pt) 32).io c ≤ B_wire / 288 + 2 := by show (c.length + 31) / 32 + 1 ≤ B_wire / 288 + 2; omega
    change (B (ℓ := ℓ) (Pt := Pt) 32).io c + (Ty.opt (signalParsedT (ℓ := ℓ) (Pt := Pt))).io (AtomicPureOp.eval ℓ Pt .signalMsgParse c) ≤ _
    rcases hout : AtomicPureOp.eval ℓ Pt .signalMsgParse c with _ | ⟨⟨mv, rk, ctr, pctr⟩, b1, b2, b3⟩
    · dsimp only [Ty.io, B, atomicSig, AtomicSort.io]; omega
    · rw [hout] at hsat_out
      have hb1 : (b1.length + 31) / 32 ≤ B_wire / 288 + 1 := hsat_out.2.1.1
      have hb2 : (b2.length + 31) / 32 ≤ B_wire / 288 + 1 := hsat_out.2.2.1.1
      cases hb3 : b3 with
      | none => dsimp only [Ty.io, signalParsedT, signalHdrT, PK, U8, U32, B, atomicSig, AtomicSort.io]; omega
      | some ad =>
          rw [hb3] at hsat_out; have had : (ad.length + 31) / 32 ≤ B_wire / 288 + 1 := hsat_out.2.2.2.1
          dsimp only [Ty.io, signalParsedT, signalHdrT, PK, U8, U32, B, atomicSig, AtomicSort.io]; omega
  exact (SpkLiftCtxExt.ok_pureOpE (Bp := 24 * B_wire + 64 * ℓ + 2 ^ 17) ctx .signalMsgParse ec hc
    (fun _ c _ ⟨hlen, _⟩ => valFitsW_of_sat (aEnc ℓ Pt) w _ _ _ hCaps (hSat c hlen))
    (fun _ c _ ⟨hlen, _⟩ => Computational.Proofs.WordRAM.Compile.Phase.fits_mono
      (Nat.mul_le_mul_left (opFitsK * w) (by have := hioW c hlen; omega)) hIoFit)
    (fun _ c _ ⟨hlen, _⟩ => by
      have hi := hioW c hlen; have hc_op : AtomicPureOp.cost ℓ .signalMsgParse = ℓ / 32 + 18 := rfl; rw [hc_op]; omega)
    (fun _ c _ ⟨hlen, hqc⟩ => ⟨hSat c hlen, c, rfl, hqc⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by simp only [Nat.add_assoc]; exact le_rfl)

/-- Direct `SessOK` for `sessPureOp .signalMsgParse ec` with `24 * B_wire + 256 * ℓ + 2 ^ 20` step cost! -/
theorem ok_signalMsgParse (B_wire : ℕ) (hWireFit : Fits w (256 * B_wire + 512 * ℓ + 2 ^ 24))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ec : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32))
    {Qc : Env Γ → Bytes → Prop} {Ba : ℕ}
    (hc : ctx.OK P (.ret ec) (fun ρ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire ∧ Qc ρ c) Ba) :
    ctx.OK P (.ret (sessPureOp .signalMsgParse ec))
      (fun ρ out =>
        Sat (aEnc ℓ Pt) (.opt (signalParsedT (ℓ := ℓ) (Pt := Pt)))
          (((1, 8), ((2, 256), ((1, 32), (1, 32)))),
            ((B_wire / 288 + 1, B_wire), ((B_wire / 288 + 1, B_wire), (B_wire / 288 + 1, B_wire)))) out ∧
        ∃ c, out = AtomicPureOp.eval ℓ Pt .signalMsgParse c ∧ Qc ρ c)
      (Ba + 24 * B_wire + 256 * ℓ + 2 ^ 20) :=
  (ok_signalMsgParse_core ctx B_wire
    (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hWireFit)
    (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by
      have hm := Nat.mul_le_mul_right (4 * (B_wire / 288 + 1) + 25) (Nat.mul_le_mul_left 16 ctx.hw192)
      dsimp only [opFitsK]; omega) hWireFit)
    ec hc).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Tight `SessOK` for `sessPureOp .spqrParsePreamble ec` (`Ba + 13 * B_wire + 2 ^ 17`). -/
theorem ok_spqrParsePreamble_core (B_wire : ℕ) (hWireSmall : Fits w B_wire)
    (hIoFit : Fits w (opFitsK * w * (2 * (B_wire / 288 + 1) + 17)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ec : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32))
    {Qc : Env Γ → Bytes → Prop} {Ba : ℕ}
    (hc : ctx.OK P (.ret ec) (fun ρ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire ∧ Qc ρ c) Ba) :
    ctx.OK P (.ret (sessPureOp .spqrParsePreamble ec))
      (fun ρ out =>
        Sat (aEnc ℓ Pt) (.opt (.prod U8 (.prod U64 (.prod U32 (B 32)))))
          ((1, 8), ((1, 64), ((1, 32), (B_wire / 288 + 1, B_wire)))) out ∧
        ∃ c, out = AtomicPureOp.eval ℓ Pt .spqrParsePreamble c ∧ Qc ρ c)
      (Ba + 13 * B_wire + 2 ^ 17) := by
  let bs : ℕ × ℕ := (B_wire / 288 + 1, B_wire)
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) ctx.hw64
  have hCaps : Caps w (.opt (.prod (U8 (ℓ := ℓ) (Pt := Pt)) (.prod U64 (.prod U32 (B 32)))))
      ((1, 8), ((1, 64), ((1, 32), bs))) := by
    have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun k hk => lt_of_lt_of_le hk h2pow
    dsimp only [U8, U64, U32, B, Caps]; exact ⟨hf _ (by decide), ⟨hf _ (by decide), ⟨hf _ (by decide), hWireSmall⟩⟩⟩
  have hSat : ∀ c : Bytes, (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire →
      Sat (aEnc ℓ Pt) (.opt (.prod (U8 (ℓ := ℓ) (Pt := Pt)) (.prod U64 (.prod U32 (B 32)))))
        ((1, 8), ((1, 64), ((1, 32), bs))) (AtomicPureOp.eval ℓ Pt .spqrParsePreamble c) := fun c hlen => by
    have h9 := aEnc_bytes_length ℓ Pt 32 c
    exact (outerPureHooks_sound ℓ Pt ctx.hPt768 .spqrParsePreamble bs c
      ⟨by show (c.length + 32 - 1) / 32 ≤ B_wire / 288 + 1; omega, hlen⟩).1
  have hioW : ∀ c : Bytes, (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire →
      (atomicPureOps ℓ Pt).ioW .spqrParsePreamble c ≤ 2 * (B_wire / 288 + 1) + 16 := fun c hlen => by
    have h9 := aEnc_bytes_length ℓ Pt 32 c; have hsat_out := hSat c hlen
    have hio_in : (B (ℓ := ℓ) (Pt := Pt) 32).io c ≤ B_wire / 288 + 2 := by show (c.length + 31) / 32 + 1 ≤ B_wire / 288 + 2; omega
    change (B (ℓ := ℓ) (Pt := Pt) 32).io c +
      (Ty.opt (.prod (U8 (ℓ := ℓ) (Pt := Pt)) (.prod U64 (.prod U32 (B 32))))).io (AtomicPureOp.eval ℓ Pt .spqrParsePreamble c) ≤ _
    rcases hout : AtomicPureOp.eval ℓ Pt .spqrParsePreamble c with _ | ⟨u1, u2, u3, body⟩
    · dsimp only [Ty.io, B, atomicSig, AtomicSort.io]; omega
    · rw [hout] at hsat_out; have hbody : (body.length + 31) / 32 ≤ B_wire / 288 + 1 := hsat_out.2.2.2.1
      dsimp only [Ty.io, U8, U64, U32, B, atomicSig, AtomicSort.io]; omega
  exact (SpkLiftCtxExt.ok_pureOpE (Bp := 13 * B_wire + 2 ^ 17) ctx .spqrParsePreamble ec hc
    (fun _ c _ ⟨hlen, _⟩ => valFitsW_of_sat (aEnc ℓ Pt) w _ _ _ hCaps (hSat c hlen))
    (fun _ c _ ⟨hlen, _⟩ => Computational.Proofs.WordRAM.Compile.Phase.fits_mono
      (Nat.mul_le_mul_left (opFitsK * w) (by have := hioW c hlen; omega)) hIoFit)
    (fun _ c _ ⟨hlen, _⟩ => by
      have hi := hioW c hlen; have hc_op : AtomicPureOp.cost ℓ .spqrParsePreamble = 4 := rfl; rw [hc_op]; omega)
    (fun _ c _ ⟨hlen, hqc⟩ => ⟨hSat c hlen, c, rfl, hqc⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by simp only [Nat.add_assoc]; exact le_rfl)

/-- Direct `SessOK` for `sessPureOp .spqrParsePreamble ec` with `13 * B_wire + 2 ^ 20` step cost! -/
theorem ok_spqrParsePreamble (B_wire : ℕ) (hWireFit : Fits w (256 * B_wire + 2 ^ 24))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ec : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32))
    {Qc : Env Γ → Bytes → Prop} {Ba : ℕ}
    (hc : ctx.OK P (.ret ec) (fun ρ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire ∧ Qc ρ c) Ba) :
    ctx.OK P (.ret (sessPureOp .spqrParsePreamble ec))
      (fun ρ out =>
        Sat (aEnc ℓ Pt) (.opt (.prod U8 (.prod U64 (.prod U32 (B 32)))))
          ((1, 8), ((1, 64), ((1, 32), (B_wire / 288 + 1, B_wire)))) out ∧
        ∃ c, out = AtomicPureOp.eval ℓ Pt .spqrParsePreamble c ∧ Qc ρ c)
      (Ba + 13 * B_wire + 2 ^ 20) :=
  (ok_spqrParsePreamble_core ctx B_wire
    (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by omega) hWireFit)
    (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (by
      have hm := Nat.mul_le_mul_right (2 * (B_wire / 288 + 1) + 17) (Nat.mul_le_mul_left 16 ctx.hw192)
      dsimp only [opFitsK]; omega) hWireFit)
    ec hc).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

end SpkPureOps

end EncIoAndPureOps

/-! ## §4. Pre-Packaged `SessOK` Wrappers for Tabled `SessOp`s on `SpkLiftCtx` -/

section TabledSessOpWrappers

/-- Every `atomicSessionOps` operator routed through `spkSessOpOf` has a table-free domain type. -/
theorem spkDom_noTbl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) (so : SessOp)
    (hso : spkSessOpOf o = some so) :
    ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).NoTbl := by
  rcases o with (((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
  · exact nomatch hso
  · trivial
  · cases o <;> trivial
  · cases o <;> trivial
  · trivial
  · trivial
  · trivial
  · cases o <;> trivial

/-- Bit-length bound (`≤ 20`) on `sessOpTagBits so` for every non-`hmacSha256Op` session operator. -/
theorem sessOpTagBits_length_le_20 (so : SessOp) (hno : ∀ m, so ≠ .sym (.hmacSha256Op m)) :
    (sessOpTagBits so).length ≤ 20 := by
  have h15 : ∀ {k : ℕ}, k ≤ 15 → (BitCodec.encode k).length ≤ 10 := fun {k} hk => by
    have h1 := encode_nat_length_le k; have h2 := bits_mono hk; have h3 : bits 15 = 4 := rfl; omega
  have hpair : ∀ a b : ℕ, a ≤ 15 → b ≤ 15 → (BitCodec.encode a ++ BitCodec.encode b).length ≤ 20 := fun a b ha hb => by
    rw [List.length_append]; have := h15 ha; have := h15 hb; omega
  dsimp only [sessOpTagBits]
  rcases so with o | o | o | _ | _ | o | _
  · have hidx : symOpList.idxOf o + 1 ≤ 15 := by
      cases o with | hmacSha256Op m => exact absurd rfl (hno m) | _ => decide
    have heq : BitCodec.encode o = BitCodec.encode (symOpList.idxOf o + 1) := by
      cases o with | hmacSha256Op m => exact absurd rfl (hno m) | _ => rfl
    change (BitCodec.encode (0 : Nat) ++ BitCodec.encode o).length ≤ 20; rw [heq]; exact hpair 0 _ (by decide) hidx
  · exact hpair 1 (grpOpList.idxOf o) (by decide) (by cases o <;> decide)
  · exact hpair 2 (spqrOpList.idxOf o) (by decide) (by cases o <;> decide)
  · exact le_trans (h15 (k := 3) (by decide)) (by decide)
  · exact le_trans (h15 (k := 4) (by decide)) (by decide)
  · exact hpair 5 (curveOpList.idxOf o) (by decide) (by cases o <;> decide)
  · exact le_trans (h15 (k := 6) (by decide)) (by decide)

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)

/-- Generic `ctx.OK` wrapper for any tabled non-`.ptEq` operator with bounded encoded input length
`(((dom o).bitCodec _).encode x).length ≤ B_dom`. -/
theorem ok_sessOp_of_domLen
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) (so : SessOp)
    (hne : o ≠ oPtEq) (hso : spkSessOpOf o = some so)
    (hNoTblDom : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).NoTbl)
    (hNoTblCod : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o).NoTbl)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o))
    {Qa : Env Γ → ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).denote → Prop}
    {Q : Env Γ → ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o).denote → Prop}
    {Ba B_dom Bq : ℕ}
    (ha : ctx.OK P (.ret ea) Qa Ba)
    (hDom : ∀ ρ x, P ρ → Qa ρ x →
      ((((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).bitCodec hNoTblDom).encode x).length ≤ B_dom)
    (hBq : spkOpDomSlope so * (33 + B_dom) + spkOpQConst ℓ so ≤ Bq)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      ((((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o).bitCodec hNoTblCod).encode y).length ≤ spkOpCapTight ℓ so →
      Q ρ y)
    (hNoHmac : ∀ m, so ≠ .sym (.hmacSha256Op m) := by rintro _ ⟨⟩) :
    ctx.OK P (.ret (.op o ea)) Q (Ba + Bq) := by
  refine ctx.ok_op o so hne hso ea ha (fun ρ x hp hqa => ?_) (fun ρ x y hp hqa hly => ?_)
  · have htag := sessOpTagBits_length_le_20 so hNoHmac
    have hd := hDom ρ x hp hqa
    have hbc :
        (((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).bitCodec
          (spkDom_noTbl o so hso)).encode x =
        (((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).bitCodec hNoTblDom).encode x :=
      congrArg (fun h => (((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).bitCodec h).encode x)
        (Subsingleton.elim _ _)
    rw [hbc]
    have hsum : 1 + (sessOpTagBits so).length +
        ((((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).bitCodec hNoTblDom).encode x).length ≤ 33 + B_dom := by omega
    have hm := Nat.mul_le_mul_left (spkOpDomSlope so) hsum
    omega
  · rw [sLayPt_layEnc_eq_bitCodec] at hly
    have hbc :
        (((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o).bitCodec (adm_noTbl _ (spkCod_adm o so hso))).encode y =
        (((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o).bitCodec hNoTblCod).encode y :=
      congrArg (fun h => (((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cod o).bitCodec h).encode y)
        (Subsingleton.elim _ _)
    rw [hbc] at hly; exact hQ ρ x y hp hqa hly

theorem ok_spqrV1InitOp {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod .bool BV256))
    {Ba : ℕ} (ha : ctx.OK P (.ret ea) (fun _ _ => True) Ba) :
    ctx.OK P (.ret (sessSpqrKemOp .spqrV1InitOp ea))
      (fun _ raw => (aEnc ℓ Pt (.bytes 32) raw).length ≤ 2 ^ 17) (Ba + 2 ^ 31) :=
  ok_sessOp_of_domLen ctx (.inr .spqrV1InitOp) (.spqr .spqrV1InitOp) (by rintro ⟨⟩) rfl
    (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha
    (fun _ x _ _ => by change (BitCodec.encode x.1 ++ BitCodec.encode x.2).length ≤ 257; rw [List.length_append, encode_bool_length, encode_bv_length])
    (by dsimp only [spkOpDomSlope, spkOpQConst]; decide) (fun _ _ _ _ _ hy => hy)

theorem ok_spqrNegotiateInit {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod U8 (.prod U32 (B 32))))
    {Ba : ℕ} (ha : ctx.OK P (.ret ea) (fun _ x => (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ 1024) Ba) :
    ctx.OK P (.ret (sessSpqrKemOp .spqrNegotiateInit ea))
      (fun _ y => (((Ty.prod .bool (.opt (.opt (B (ℓ := ℓ) (Pt := Pt) 32)))).bitCodec (adm_noTbl _ rfl)).encode y).length ≤ 2 ^ 20)
      (Ba + 2 ^ 34) :=
  ok_sessOp_of_domLen ctx (.inr .spqrNegotiateInit) (.spqr .spqrNegotiateInit) (by rintro ⟨⟩) rfl
    (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha
    (fun _ x _ hx => by
      change (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ aEnc ℓ Pt (.bytes 32) x.2.2)).length ≤ 1064
      rw [List.length_append, List.length_append, encode_bv_length, encode_bv_length]; omega)
    (by dsimp only [spkOpDomSlope, spkOpQConst]; decide) (fun _ _ _ _ _ hy => hy)

theorem ok_sessionKeyPairGen {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ BV256)
    {Ba : ℕ} (ha : ctx.OK P (.ret ea) (fun _ _ => True) Ba) :
    ctx.OK P (.ret (sessSymOp .sessionKeyPairGen ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  ok_sessOp_of_domLen (B_dom := 256) ctx (.inl (.inl (.inl (.inr (.inr .sessionKeyPairGen)))))
    (.sym .sessionKeyPairGen) (by rintro ⟨⟩) rfl (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha
    (fun _ x _ _ => by let x0 : BitVec 256 := x; change (BitCodec.encode x0).length ≤ 256; rw [encode_bv_length])
    (by dsimp only [spkOpDomSlope, spkOpQConst]; decide) (fun _ _ _ _ _ _ => trivial)

theorem ok_sessionRootCreateChain {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod BV256 (.prod PK BV256)))
    {Ba : ℕ} (ha : ctx.OK P (.ret ea) (fun _ _ => True) Ba) :
    ctx.OK P (.ret (sessSymOp .sessionRootCreateChain ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  ok_sessOp_of_domLen ctx (.inl (.inl (.inl (.inr (.inr .sessionRootCreateChain)))))
    (.sym .sessionRootCreateChain) (by rintro ⟨⟩) rfl (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha
    (fun _ x _ _ => by
      change (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2)).length ≤ 768
      rw [List.length_append, List.length_append, encode_bv_length, pk_len, encode_bv_length])
    (by dsimp only [spkOpDomSlope, spkOpQConst]; decide) (fun _ _ _ _ _ _ => trivial)

theorem ok_chainStep {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod BV256 U32))
    {Ba : ℕ} (ha : ctx.OK P (.ret ea) (fun _ _ => True) Ba) :
    ctx.OK P (.ret (sessSymOp .chainStep ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  ok_sessOp_of_domLen ctx (.inl (.inl (.inl (.inr (.inr .chainStep)))))
    (.sym .chainStep) (by rintro ⟨⟩) rfl (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha
    (fun _ x _ _ => by change (BitCodec.encode x.1 ++ BitCodec.encode x.2).length ≤ 288; rw [List.length_append, encode_bv_length, encode_bv_length])
    (by dsimp only [spkOpDomSlope, spkOpQConst]; decide) (fun _ _ _ _ _ _ => trivial)

theorem ok_deriveMsgKeys {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod BV256 (.prod U32 (.opt BV256))))
    {Ba : ℕ} (ha : ctx.OK P (.ret ea) (fun _ _ => True) Ba) :
    ctx.OK P (.ret (sessSymOp .deriveMsgKeys ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  ok_sessOp_of_domLen ctx (.inl (.inl (.inl (.inr (.inr .deriveMsgKeys)))))
    (.sym .deriveMsgKeys) (by rintro ⟨⟩) rfl (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha
    (fun _ x _ _ => by
      change (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ ((Ty.opt BV256).bitCodec trivial).encode x.2.2)).length ≤ 545
      rw [List.length_append, List.length_append, encode_bv_length, encode_bv_length]
      cases x.2.2 with
      | none => change 256 + (32 + [false].length) ≤ 545; decide
      | some s => let s0 : BitVec 256 := s; change 256 + (32 + (true :: BitCodec.encode s0).length) ≤ 545; rw [List.length_cons, encode_bv_length])
    (by dsimp only [spkOpDomSlope, spkOpQConst]; decide) (fun _ _ _ _ _ _ => trivial)

theorem ok_aes256CbcEnc {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod BV256 (.prod BV128 PlainT)))
    {Ba : ℕ} (ha : ctx.OK P (.ret ea) (fun _ _ => True) Ba) :
    ctx.OK P (.ret (sessSymOp .aes256CbcEnc ea))
      (fun _ ct => (aEnc ℓ Pt (.bytes 32) ct).length ≤ 18 * ℓ + 2 ^ 20) (Ba + 5120 * ℓ + 2 ^ 29) :=
  (ok_sessOp_of_domLen (Ba := Ba) (B_dom := 384 + 8 * ℓ) (Bq := 5120 * ℓ + 2 ^ 29)
    ctx (.inl (.inl (.inl (.inr (.inr .aes256CbcEnc))))) (.sym .aes256CbcEnc) (by rintro ⟨⟩) rfl
    (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha
    (fun _ x _ _ => by
      change (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2)).length ≤ 384 + 8 * ℓ
      rw [List.length_append, List.length_append, encode_bv_length, encode_bv_length, encode_plain_len]; omega)
    (by dsimp only [spkOpDomSlope, spkOpQConst]; omega)
    (fun _ _ _ _ _ hy => by dsimp only [spkOpCapTight] at hy; exact hy)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_aes256CbcDec (B_ct : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod BV256 (.prod BV128 (B 32))))
    {Ba : ℕ} (ha : ctx.OK P (.ret ea) (fun _ x => (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ B_ct) Ba) :
    ctx.OK P (.ret (sessSymOp .aes256CbcDec ea)) (fun _ _ => True) (Ba + 97 * B_ct + 4096 * ℓ + 2 ^ 29) :=
  (ok_sessOp_of_domLen (Ba := Ba) (B_dom := 384 + B_ct) (Bq := 97 * B_ct + 4096 * ℓ + 2 ^ 29)
    ctx (.inl (.inl (.inl (.inr (.inr .aes256CbcDec))))) (.sym .aes256CbcDec) (by rintro ⟨⟩) rfl
    (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha
    (fun _ x _ hx => by
      change (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ aEnc ℓ Pt (.bytes 32) x.2.2)).length ≤ 384 + B_ct
      rw [List.length_append, List.length_append, encode_bv_length, encode_bv_length]; omega)
    (by dsimp only [spkOpDomSlope, spkOpQConst]; omega) (fun _ _ _ _ _ _ => trivial)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_signalMsgEncode (B_ct B_pq B_addr : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (AtomicSymOp.dom ℓ Pt .signalMsgEncode))
    {Ba : ℕ}
    (ha : ctx.OK P (.ret ea)
      (fun _ x =>
        (aEnc ℓ Pt (.bytes 32) x.2.1).length ≤ B_ct ∧
        (aEnc ℓ Pt (.bytes 32) x.2.2.1).length ≤ B_pq ∧
        (((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec trivial).encode x.2.2.2.1).length ≤ B_addr) Ba) :
    ctx.OK P (.ret (sessSymOp .signalMsgEncode ea))
      (fun _ wire => (aEnc ℓ Pt (.bytes 32) wire).length ≤ 18 * ℓ + 2 ^ 20 ∧ wire.length ≤ 2 * ℓ + 2 ^ 17)
      (Ba + 97 * (B_ct + B_pq + B_addr) + 4096 * ℓ + 2 ^ 29) :=
  (ok_sessOp_of_domLen (Ba := Ba) (B_dom := B_ct + B_pq + B_addr + 1200)
    (Bq := 97 * (B_ct + B_pq + B_addr) + 4096 * ℓ + 2 ^ 29)
    ctx (.inl (.inl (.inl (.inr (.inr .signalMsgEncode))))) (.sym .signalMsgEncode) (by rintro ⟨⟩) rfl
    (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha
    (fun _ ⟨⟨mv, rk, ctr, pctr⟩, ct, pq, ad?, idS, idR, mk⟩ _ ⟨hct, hpq, had⟩ => by
      let mv0 : BitVec 8 := mv; let rk0 : PublicKey := rk; let ctr0 : BitVec 32 := ctr
      let pctr0 : BitVec 32 := pctr; let ct0 : Bytes := ct; let pq0 : Bytes := pq
      let ad0? : Option Bytes := ad?; let idS0 : IdentityKey := idS; let idR0 : IdentityKey := idR; let mk0 : BitVec 256 := mk
      have hct0 : (aEnc ℓ Pt (.bytes 32) ct0).length ≤ B_ct := hct
      have hpq0 : (aEnc ℓ Pt (.bytes 32) pq0).length ≤ B_pq := hpq
      have had0 : (((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec trivial).encode ad0?).length ≤ B_addr := had
      change ((BitCodec.encode mv0 ++ (BitCodec.encode rk0 ++ (BitCodec.encode ctr0 ++ BitCodec.encode pctr0))) ++
        (aEnc ℓ Pt (.bytes 32) ct0 ++ (aEnc ℓ Pt (.bytes 32) pq0 ++
          (((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec trivial).encode ad0? ++
            (BitCodec.encode idS0 ++ (BitCodec.encode idR0 ++ BitCodec.encode mk0)))))).length ≤ _
      simp only [List.length_append, encode_bv_length, pk_len, encode_identityKey_len]; omega)
    (by dsimp only [spkOpDomSlope, spkOpQConst]; omega)
    (fun _ _ wire _ _ hy => by
      have hy' : (aEnc ℓ Pt (.bytes 32) wire).length ≤ 18 * ℓ + 2 ^ 20 := hy
      have h9 := aEnc_bytes_length ℓ Pt 32 wire; exact ⟨hy', by omega⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_signalMsgVerifyMac (B_wire B_addr : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (AtomicSymOp.dom ℓ Pt .signalMsgVerifyMac))
    {Ba : ℕ}
    (ha : ctx.OK P (.ret ea)
      (fun _ x =>
        (aEnc ℓ Pt (.bytes 32) x.1).length ≤ B_wire ∧
        (((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec trivial).encode x.2.1).length ≤ B_addr) Ba) :
    ctx.OK P (.ret (sessSymOp .signalMsgVerifyMac ea))
      (fun _ _ => True) (Ba + 97 * (B_wire + B_addr) + 2 ^ 21) :=
  (ok_sessOp_of_domLen (Ba := Ba) (B_dom := B_wire + B_addr + 768) (Bq := 97 * (B_wire + B_addr) + 2 ^ 21)
    ctx (.inl (.inl (.inl (.inr (.inr .signalMsgVerifyMac))))) (.sym .signalMsgVerifyMac) (by rintro ⟨⟩) rfl
    (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha
    (fun _ ⟨body, ad?, idS, idR, mk⟩ _ ⟨hw, had⟩ => by
      let body0 : Bytes := body; let ad0? : Option Bytes := ad?
      let idS0 : IdentityKey := idS; let idR0 : IdentityKey := idR; let mk0 : BitVec 256 := mk
      have hw0 : (aEnc ℓ Pt (.bytes 32) body0).length ≤ B_wire := hw
      have had0 : (((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec trivial).encode ad0?).length ≤ B_addr := had
      change (aEnc ℓ Pt (.bytes 32) body0 ++
        (((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec trivial).encode ad0? ++
          (BitCodec.encode idS0 ++ (BitCodec.encode idR0 ++ BitCodec.encode mk0)))).length ≤ _
      simp only [List.length_append, encode_bv_length, encode_identityKey_len]; omega)
    (by dsimp only [spkOpDomSlope, spkOpQConst]; omega) (fun _ _ _ _ _ _ => trivial)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_ptBase {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    ctx.OK P (.ret (sessGroupOp .ptBase .unit)) (fun _ _ => True) (2 ^ 21) :=
  (ok_sessOp_of_domLen (P := P) (B_dom := 0) (Bq := 2 ^ 21) ctx (.inl (.inl (.inr .ptBase))) (.grp .ptBase)
    (by rintro ⟨⟩) rfl (adm_noTbl _ rfl) (adm_noTbl _ rfl) (.unit (Γ := Γ)) (SpkLiftCtxExt.ok_unit ctx)
    (fun _ _ _ _ => le_rfl) (by dsimp only [spkOpDomSlope, spkOpQConst]; decide) (fun _ _ _ _ _ _ => trivial)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_ptLam {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    ctx.OK P (.ret (sessGroupOp .ptLam .unit)) (fun _ _ => True) (2 ^ 21) :=
  (ok_sessOp_of_domLen (P := P) (B_dom := 0) (Bq := 2 ^ 21) ctx (.inl (.inl (.inr .ptLam))) (.grp .ptLam)
    (by rintro ⟨⟩) rfl (adm_noTbl _ rfl) (adm_noTbl _ rfl) (.unit (Γ := Γ)) (SpkLiftCtxExt.ok_unit ctx)
    (fun _ _ _ _ => le_rfl) (by dsimp only [spkOpDomSlope, spkOpQConst]; decide) (fun _ _ _ _ _ _ => trivial)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_ptDh {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod BV256 PtT))
    {Ba : ℕ} (ha : ctx.OK P (.ret ea) (fun _ _ => True) Ba) :
    ctx.OK P (.ret (sessGroupOp .ptDh ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  ok_sessOp_of_domLen ctx (.inl (.inl (.inr .ptDh))) (.grp .ptDh) (by rintro ⟨⟩) rfl
    (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha
    (fun _ x _ _ => by change (BitCodec.encode x.1 ++ BitCodec.encode x.2).length ≤ 1024; rw [List.length_append, encode_bv_length]; have := ctx.hPt768 x.2; omega)
    (by dsimp only [spkOpDomSlope, spkOpQConst]; decide) (fun _ _ _ _ _ _ => trivial)

theorem ok_ptIsZero {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ PtT)
    {Ba : ℕ} (ha : ctx.OK P (.ret ea) (fun _ _ => True) Ba) :
    ctx.OK P (.ret (sessGroupOp .ptIsZero ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  ok_sessOp_of_domLen ctx (.inl (.inl (.inr .ptIsZero))) (.grp .ptIsZero) (by rintro ⟨⟩) rfl
    (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha (fun _ x _ _ => ctx.hPt768 x)
    (by dsimp only [spkOpDomSlope, spkOpQConst]; decide) (fun _ _ _ _ _ _ => trivial)

theorem ok_extractPrfTag {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod BV256 PtT))
    {Ba : ℕ} (ha : ctx.OK P (.ret ea) (fun _ _ => True) Ba) :
    ctx.OK P (.ret (sessGroupOp .extractPrfTag ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  ok_sessOp_of_domLen ctx (.inl (.inl (.inr .extractPrfTag))) (.grp .extractPrfTag) (by rintro ⟨⟩) rfl
    (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha
    (fun _ x _ _ => by change (BitCodec.encode x.1 ++ BitCodec.encode x.2).length ≤ 1024; rw [List.length_append, encode_bv_length]; have := ctx.hPt768 x.2; omega)
    (by dsimp only [spkOpDomSlope, spkOpQConst]; decide) (fun _ _ _ _ _ _ => trivial)

theorem ok_rootExpandPrg {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ BV256)
    {Ba : ℕ} (ha : ctx.OK P (.ret ea) (fun _ _ => True) Ba) :
    ctx.OK P (.ret (sessGroupOp .rootExpandPrg ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  ok_sessOp_of_domLen (B_dom := 256) ctx (.inl (.inl (.inr .rootExpandPrg))) (.grp .rootExpandPrg)
    (by rintro ⟨⟩) rfl (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha
    (fun _ x _ _ => by let x0 : BitVec 256 := x; change (BitCodec.encode x0).length ≤ 256; rw [encode_bv_length])
    (by dsimp only [spkOpDomSlope, spkOpQConst]; decide) (fun _ _ _ _ _ _ => trivial)

theorem ok_ptDecPk {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ PK)
    {Ba : ℕ} (ha : ctx.OK P (.ret ea) (fun _ _ => True) Ba) :
    ctx.OK P (.ret (sessPtDecOp .ptDecPk ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  ok_sessOp_of_domLen (B_dom := 256) ctx (.inl (.inr (.inl .ptDecPk))) .ptDec
    (by rintro ⟨⟩) rfl (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha
    (fun _ x _ _ => by let x0 : PublicKey := x; change (BitCodec.encode x0).length ≤ 256; rw [pk_len])
    (by dsimp only [spkOpDomSlope, spkOpQConst]; decide) (fun _ _ _ _ _ _ => trivial)

theorem ok_decEncCheck {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ PK)
    {Ba : ℕ} (ha : ctx.OK P (.ret ea) (fun _ _ => True) Ba) :
    ctx.OK P (.ret (sessCurveOp .decEncCheck ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  ok_sessOp_of_domLen (B_dom := 256) ctx (.inl (.inr (.inr .decEncCheck))) (.curve .decEncCheck)
    (by rintro ⟨⟩) rfl (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha
    (fun _ x _ _ => by let x0 : PublicKey := x; change (BitCodec.encode x0).length ≤ 256; rw [pk_len])
    (by dsimp only [spkOpDomSlope, spkOpQConst]; decide) (fun _ _ _ _ _ _ => trivial)

theorem ok_checkRatchetKeyOnCurve (B_wire : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32))
    {Ba : ℕ} (ha : ctx.OK P (.ret ea) (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire) Ba) :
    ctx.OK P (.ret (sessCurveOp .checkRatchetKeyOnCurve ea)) (fun _ _ => True) (Ba + 97 * B_wire + 2 ^ 21) :=
  (ok_sessOp_of_domLen (Ba := Ba) (B_dom := B_wire) (Bq := 97 * B_wire + 2 ^ 21)
    ctx (.inl (.inr (.inr .checkRatchetKeyOnCurve))) (.curve .checkRatchetKeyOnCurve)
    (by rintro ⟨⟩) rfl (adm_noTbl _ rfl) (adm_noTbl _ rfl) ea ha (fun _ _ _ hc => hc)
    (by dsimp only [spkOpDomSlope, spkOpQConst]; omega) (fun _ _ _ _ _ _ => trivial)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

end TabledSessOpWrappers

end Computational.Proofs.WordRAM.Session.SpkHop2LiftKit
