/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsSimSlotBase  -- proof-setup: allow-public-import slotPadI, slotSiteD, slotLiftE, slotLiftC, SlotAdBound, and WireSaltCtBound appear in public signatures
public import Computational.Proofs.ReductionDsl.FsAtomicOps  -- proof-setup: allow-public-import atomic macro expressions appear in public theorem signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.LinkSlices

/-!
# Shared `SessOK` Lemmas for Lifted `SlotG` Expression Macros (`FsSimSlotOps`)

**Not trusted.** Reusable `SessOK` (`compFitsW` + guarded-support postcondition + `dynX ≤ B`)
lemmas for the pure and lifted expression macros shared by both `slotSaltRed` (**SESS-FS-2**) and
`slotWireRed` (**SESS-FS-4**):

1. Renaming invariance for `qFree`, `liftE`, `reSampC`, `liftC`, `slotLiftE`, `slotLiftC`.
2. Pure-op `exprFitsW` + `exprWork (slotE ...).opX` bounds (`pkLitExpr`, `idKeyLitExpr`,
   `saltOfSlotAdExpr`, `eqSaltExpr`, `optBytesEqExpr`, `eqLpubExpr`, `eqWireSaltCtExpr`,
   `eqWireSignalHdrExpr`).
3. Lifted `slotLiftE` combinators (`slotLiftE_pair`, `slotLiftE_and`, `slotLiftE_caseOpt`,
   `slotLiftE_opPtEncPk`) and pure-to-lifted equality macros (`optPtEqExpr`, `eqSlotAdExpr`).
   (AEAD/header lifted macros live in `FsSimSlotAeadOps` to keep builds fast and modular.)
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoVerification.E2E (Bytes vecU8)
open CryptoVerification.E2E.RAM (SlotG sessionRAMTimeMax)
open MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp AtomicSort AtomicSymOp B BV128 BV256 Comp Env Expr Iface Ops PK
  PlainT PtT Sig Ty U32 U64 U8 Var atomicFsOps atomicPureOps atomicSig derivedMsgKeysT
  fig8PubAdT liftRen lpubT signalParsedT slotAdT wireSaltCtT wireSignalHdrT)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr eqFig8PubAdExpr eqLpubExpr eqSaltExpr eqSlotAdExpr eqWireSaltCtExpr
  eqWireSignalHdrExpr exprWkTop1 idKeyLitExpr lHeaderExpr opPtEncPk opPure opSym optBytesEqExpr
  optPtEqExpr pkLitExpr saltOfSlotAdExpr)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl SampQTbl TEmbed guardQ liftC liftE
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (encode_idKey_length encode_pk_length)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length encode_pbytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl exprFitsW_renameM
  exprWork_renameM)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn slotOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsSlotPadA)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (SlotAdBound WireSaltCtBound
  fits_bytes_of_len fits_of_lt_2p64 fits_opFitsK_of_headroom fsCovPrimAns_aes256CbcEnc_len
  fsCovPrimAns_signalMsgEncode_len fsCovPrimCode_XQ_ptEnc_le inlR_renameM
  sessOK_caseOpt_max sessOK_ite_max slotE slotEC slotEC_sym_XQ_aes256CbcDec
  slotEC_sym_XQ_aes256CbcEnc slotEC_sym_XQ_deriveMsgKeys slotEC_sym_XQ_signalMsgEncode
  slotEC_sym_XQ_signalMsgVerifyMac slotE_opX_le slotLiftC slotLiftE slotPadI slotSiteD
  valFitsW_bv128 valFitsW_bv256 valFitsW_derivedMsgKeys valFitsW_idKey valFitsW_pk valFitsW_plain
  valFitsW_u32 valFitsW_u64 valFitsW_u8)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot sessSendMaxSlot)

namespace Computational.Proofs.WordRAM.Session.FsSimSlotOps

/-! ## 1. Renaming & Lifting Invariance -/

theorem qFree_renameM {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      qFree tbl (e.renameM ξ) = qFree tbl e :=
  Computational.Proofs.WordRAM.Session.FsSim2Ops.qFree_renameM tbl

theorem comp_renameM_comp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Δ Ξ : List (Ty S)} {t : Ty S}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (η : ∀ ⦃u⦄, Var Δ u → Var Ξ u) (c : Comp O I Γ t),
      (c.renameM ξ).renameM η = c.renameM (fun ⦃_u⦄ v => η (ξ v)) :=
  fun ξ η c => Computational.Proofs.WordRAM.Session.FsSim2Ops.comp_renameM_comp η ξ c

private theorem wk1_renameM_comm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {a t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    c.wk1.renameM (liftRen (a := a) ξ) = (c.renameM ξ).wk1 := by
  dsimp only [Comp.wk1]
  rw [comp_renameM_comp, comp_renameM_comp]
  rfl

private theorem renameM_liftRen_succ_comm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {a b t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I (a :: Γ) t) :
    (c.renameM (liftRen (a := a) ξ)).renameM (liftRen (a := a) (fun ⦃_⦄ v => (Var.succ v : Var (b :: Δ) _))) =
      (c.renameM (liftRen (a := a) (fun ⦃_⦄ v => (Var.succ v : Var (b :: Γ) _)))).renameM
        (liftRen (a := a) (liftRen (a := b) ξ)) := by
  rw [comp_renameM_comp, comp_renameM_comp]
  congr 1; funext _u v; cases v <;> rfl

theorem liftE_renameM {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hpost : ∀ (o : O.Op) (h : (tbl o).isSome = true) {Γ Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (((tbl o).get h).postE Γ).renameM (liftRen (liftRen ξ)) = ((tbl o).get h).postE Δ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      liftE I Emb tbl stbl (e.renameM ξ) = (liftE I Emb tbl stbl e).renameM ξ :=
  Computational.Proofs.WordRAM.Session.FsSim2Ops.liftE_renameM I Emb tbl stbl hpost

theorem reSampC_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ :=
  fun ξ c => Computational.Proofs.WordRAM.Session.FsSim2Base.reSampC_renameM f c ξ

theorem liftC_renameM {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hpost : ∀ (o : O.Op) (h : (tbl o).isSome = true) {Γ Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (((tbl o).get h).postE Γ).renameM (liftRen (liftRen ξ)) = ((tbl o).get h).postE Δ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      liftC I Emb tbl stbl (c.renameM ξ) = (liftC I Emb tbl stbl c).renameM ξ
  | _, _, _, ξ, .ret e => liftE_renameM I Emb tbl stbl hpost ξ e
  | _, _, _, ξ, .bind c k => by
    simp only [Comp.renameM, liftC, liftC_renameM I Emb tbl stbl hpost ξ c,
      liftC_renameM I Emb tbl stbl hpost (liftRen ξ) k]
  | _, _, _, ξ, .ite b c d => by
    dsimp only [Comp.renameM, liftC]
    rw [qFree_renameM tbl ξ b]
    split_ifs
    · simp only [Comp.renameM, liftC_renameM I Emb tbl stbl hpost ξ c,
        liftC_renameM I Emb tbl stbl hpost ξ d]
    · simp only [Comp.renameM, Expr.renameM, liftE_renameM I Emb tbl stbl hpost ξ b,
        liftC_renameM I Emb tbl stbl hpost ξ c, liftC_renameM I Emb tbl stbl hpost ξ d,
        wk1_renameM_comm, liftRen]
  | _, _, _, ξ, .caseOpt e n s => by
    dsimp only [Comp.renameM, liftC]
    rw [qFree_renameM tbl ξ e]
    split_ifs
    · simp only [Comp.renameM, liftC_renameM I Emb tbl stbl hpost ξ n,
        liftC_renameM I Emb tbl stbl hpost (liftRen ξ) s]
    · simp only [Comp.renameM, Expr.renameM, liftE_renameM I Emb tbl stbl hpost ξ e,
        liftC_renameM I Emb tbl stbl hpost ξ n, liftC_renameM I Emb tbl stbl hpost (liftRen ξ) s,
        wk1_renameM_comm, renameM_liftRen_succ_comm, liftRen]
  | _, _, _, ξ, .caseSum e l r => by
    dsimp only [Comp.renameM, liftC]
    rw [qFree_renameM tbl ξ e]
    split_ifs
    · simp only [Comp.renameM, liftC_renameM I Emb tbl stbl hpost (liftRen ξ) l,
        liftC_renameM I Emb tbl stbl hpost (liftRen ξ) r]
    · simp only [Comp.renameM, Expr.renameM, liftE_renameM I Emb tbl stbl hpost ξ e,
        liftC_renameM I Emb tbl stbl hpost (liftRen ξ) l,
        liftC_renameM I Emb tbl stbl hpost (liftRen ξ) r,
        renameM_liftRen_succ_comm, liftRen]
  | _, _, _, ξ, .sample s e => by
    dsimp only [Comp.renameM, liftC]
    have hqr := qFree_renameM tbl ξ e
    by_cases hs : (stbl s).isSome = true
    · change (if _ : (stbl s).isSome = true then _ else _) =
        Comp.renameM ξ (if _ : (stbl s).isSome = true then _ else _)
      simp only [dite_true, hs]
      cases hq : qFree tbl e
      · have h1 : (if qFree tbl (e.renameM ξ) = true then
            Comp.query (I := withOpQ I Emb tbl stbl) (Sum.inr (Sum.inl ⟨s, hs⟩)) (e.renameM ξ)
            else (liftE I Emb tbl stbl (e.renameM ξ)).bind
              (Comp.query (I := withOpQ I Emb tbl stbl) (Sum.inr (Sum.inl ⟨s, hs⟩)) (.var .zero))) =
            (liftE I Emb tbl stbl (e.renameM ξ)).bind
              (Comp.query (I := withOpQ I Emb tbl stbl) (Sum.inr (Sum.inl ⟨s, hs⟩)) (.var .zero)) :=
          ite_eq_right_iff.mpr (fun h => by rw [hqr, hq] at h; exact Bool.noConfusion h)
        refine h1.trans ?_
        simp only [Bool.false_eq_true, ↓reduceIte, Comp.renameM]
        exact congrArg (fun c => c.bind
          (Comp.query (I := withOpQ I Emb tbl stbl) (Sum.inr (Sum.inl ⟨s, hs⟩)) (.var .zero)))
          (liftE_renameM I Emb tbl stbl hpost ξ e)
      · have h1 : (if qFree tbl (e.renameM ξ) = true then
            Comp.query (I := withOpQ I Emb tbl stbl) (Sum.inr (Sum.inl ⟨s, hs⟩)) (e.renameM ξ)
            else (liftE I Emb tbl stbl (e.renameM ξ)).bind
              (Comp.query (I := withOpQ I Emb tbl stbl) (Sum.inr (Sum.inl ⟨s, hs⟩)) (.var .zero))) =
            Comp.query (I := withOpQ I Emb tbl stbl) (Sum.inr (Sum.inl ⟨s, hs⟩)) (e.renameM ξ) :=
          ite_eq_left_iff.mpr (fun h => absurd (hqr.trans hq) h)
        exact h1
    · refine (dite_eq_right_iff.mpr (fun h => absurd h hs)).trans
        (Eq.trans ?_ (congrArg (Comp.renameM ξ)
          (dite_eq_right_iff.mpr (fun h => absurd h hs))).symm)
      cases hq : qFree tbl e
      · have h1 : (if qFree tbl (e.renameM ξ) = true then
            Comp.sample (I := withOpQ I Emb tbl stbl) s (e.renameM ξ)
            else (liftE I Emb tbl stbl (e.renameM ξ)).bind
              (Comp.sample (I := withOpQ I Emb tbl stbl) s (.var .zero))) =
            (liftE I Emb tbl stbl (e.renameM ξ)).bind
              (Comp.sample (I := withOpQ I Emb tbl stbl) s (.var .zero)) :=
          ite_eq_right_iff.mpr (fun h => by rw [hqr, hq] at h; exact Bool.noConfusion h)
        refine h1.trans ?_
        simp only [Bool.false_eq_true, ↓reduceIte, Comp.renameM]
        exact congrArg (fun c => c.bind
          (Comp.sample (I := withOpQ I Emb tbl stbl) s (.var .zero)))
          (liftE_renameM I Emb tbl stbl hpost ξ e)
      · have h1 : (if qFree tbl (e.renameM ξ) = true then
            Comp.sample (I := withOpQ I Emb tbl stbl) s (e.renameM ξ)
            else (liftE I Emb tbl stbl (e.renameM ξ)).bind
              (Comp.sample (I := withOpQ I Emb tbl stbl) s (.var .zero))) =
            Comp.sample (I := withOpQ I Emb tbl stbl) s (e.renameM ξ) :=
          ite_eq_left_iff.mpr (fun h => absurd (hqr.trans hq) h)
        exact h1
  | _, _, _, ξ, .query g e => by
    dsimp only [Comp.renameM, liftC]
    have hqr := qFree_renameM tbl ξ e
    cases hq : qFree tbl e
    · have h1 : (if qFree tbl (e.renameM ξ) = true then
          Comp.query (I := withOpQ I Emb tbl stbl) (Sum.inr (Sum.inr g)) (e.renameM ξ)
          else (liftE I Emb tbl stbl (e.renameM ξ)).bind
            (Comp.query (I := withOpQ I Emb tbl stbl) (Sum.inr (Sum.inr g)) (.var .zero))) =
          (liftE I Emb tbl stbl (e.renameM ξ)).bind
            (Comp.query (I := withOpQ I Emb tbl stbl) (Sum.inr (Sum.inr g)) (.var .zero)) :=
        ite_eq_right_iff.mpr (fun h => by rw [hqr, hq] at h; exact Bool.noConfusion h)
      refine h1.trans ?_
      simp only [Bool.false_eq_true, ↓reduceIte, Comp.renameM]
      exact congrArg (fun c => c.bind
        (Comp.query (I := withOpQ I Emb tbl stbl) (Sum.inr (Sum.inr g)) (.var .zero)))
        (liftE_renameM I Emb tbl stbl hpost ξ e)
    · have h1 : (if qFree tbl (e.renameM ξ) = true then
          Comp.query (I := withOpQ I Emb tbl stbl) (Sum.inr (Sum.inr g)) (e.renameM ξ)
          else (liftE I Emb tbl stbl (e.renameM ξ)).bind
            (Comp.query (I := withOpQ I Emb tbl stbl) (Sum.inr (Sum.inr g)) (.var .zero))) =
          Comp.query (I := withOpQ I Emb tbl stbl) (Sum.inr (Sum.inr g)) (e.renameM ξ) :=
        ite_eq_left_iff.mpr (fun h => absurd (hqr.trans hq) h)
      exact h1
  | _, _, _, ξ, .iter n e body => by
    dsimp only [Comp.renameM, liftC]
    rw [qFree_renameM tbl ξ e]
    split_ifs
    · simp only [Comp.renameM, liftC_renameM I Emb tbl stbl hpost (liftRen ξ) body]
    · simp only [Comp.renameM, Expr.renameM, liftE_renameM I Emb tbl stbl hpost ξ e,
        liftC_renameM I Emb tbl stbl hpost (liftRen ξ) body, renameM_liftRen_succ_comm, liftRen]
  | _, _, _, ξ, .findM K l p | _, _, _, ξ, .anyM K l p | _, _, _, ξ, .mapM K l p => by
    dsimp only [Comp.renameM, liftC]
    rw [qFree_renameM tbl ξ l]
    split_ifs
    · simp only [Comp.renameM, liftC_renameM I Emb tbl stbl hpost (liftRen ξ) p]
    · simp only [Comp.renameM, Expr.renameM, liftE_renameM I Emb tbl stbl hpost ξ l,
        liftC_renameM I Emb tbl stbl hpost (liftRen ξ) p, renameM_liftRen_succ_comm, liftRen]
  | _, _, _, ξ, .consumeFirstM K l p mk => by
    dsimp only [Comp.renameM, liftC]
    rw [qFree_renameM tbl ξ l, qFree_renameM tbl (liftRen ξ) mk]
    split_ifs
    · simp only [Comp.renameM, liftC_renameM I Emb tbl stbl hpost (liftRen ξ) p]
    · dsimp only [Comp.renameM, Expr.renameM]
      rw [liftE_renameM I Emb tbl stbl hpost ξ l,
        liftE_renameM I Emb tbl stbl hpost (liftRen ξ) mk,
        liftC_renameM I Emb tbl stbl hpost (liftRen ξ) p]
      congr 1; congr 1
      · congr 1; simp only [comp_renameM_comp]
        refine congrArg (fun c => Comp.bind c _)
          (congrArg (fun f => Comp.renameM f (liftE I Emb tbl stbl mk)) (by
            funext _u v; cases v <;> rfl))
      · congr 1; congr 1; simp only [comp_renameM_comp]
        refine congrArg (fun c => Comp.bind _ c)
          (congrArg (fun f => Comp.renameM f (liftC I Emb tbl stbl p)) (by
            funext _u v; cases v <;> rfl))
  | _, _, _, ξ, .foldM K l z f => by
    dsimp only [Comp.renameM, liftC]
    rw [qFree_renameM tbl ξ l, qFree_renameM tbl ξ z]
    split_ifs
    · simp only [Comp.renameM, liftC_renameM I Emb tbl stbl hpost (liftRen (liftRen ξ)) f]
    · dsimp only [Comp.renameM, Expr.renameM]
      rw [liftE_renameM I Emb tbl stbl hpost ξ l, liftE_renameM I Emb tbl stbl hpost ξ z,
        liftC_renameM I Emb tbl stbl hpost (liftRen (liftRen ξ)) f, wk1_renameM_comm]
      congr 1; congr 1; congr 1
      simp only [comp_renameM_comp]
      congr 1; funext _u v
      cases v with | zero => rfl | succ v' => cases v' <;> rfl

theorem fsTbl_postE_renameM {Pt : Type} {ℓ : ℕ} {C : Crypto} {encT : Pt → PublicKey}
    (o : (atomicFsOps ℓ Pt C encT).Op)
    (h : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).isSome = true)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (((fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).get h).postE Γ).renameM (liftRen (liftRen ξ)) =
      ((fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).get h).postE Δ := by
  rcases o with _ | ptOp | _
  · exact nomatch h
  · cases ptOp; rfl
  · rfl

theorem slotLiftE_renameM {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w : ℕ} (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    slotLiftE hw0 C encT (e.renameM ξ) = (slotLiftE hw0 C encT e).renameM ξ := by
  dsimp only [slotLiftE]
  rw [liftE_renameM _ _ _ _ (fsTbl_postE_renameM) ξ e, inlR_renameM]

theorem slotLiftC_renameM {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w : ℕ} (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicFsOps ℓ Pt C encT) (ReductionDsl.slotOtccaTargetIface ℓ Pt) Γ t) :
    slotLiftC hw0 C encT (c.renameM ξ) = (slotLiftC hw0 C encT c).renameM ξ := by
  dsimp only [slotLiftC]
  rw [reSampC_renameM, liftC_renameM _ _ _ _ (fsTbl_postE_renameM) ξ _, inlR_renameM]

theorem sessOK_wk1 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W P cm Q B) :
    SessOK w enc A W (fun ρ' : Env (a :: Γ) => P (envTl ρ')) (cm.wk1 (a := a))
      (fun ρ' y => Q (envTl ρ') y) B :=
  h.renameM (fun ⦃_⦄ v => Var.succ v) fun ρ' hp' hρ' => by
    cases ρ' with
    | cons _ ρ => exact ⟨ρ, hp', hρ'.2, fun _ _ => rfl, fun _ hy => hy⟩

@[expose] def wkTop1Ren {S : Sig} {Γ : List (Ty S)} {a : Ty S} :
    ∀ ⦃u : Ty S⦄, Var [a] u → Var (a :: Γ) u
  | _, .zero => .zero
  | _, .succ u => nomatch u

theorem sessOK_wkTop1 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a t : Ty S} {P : a.denote → Prop} {cm : Comp O I [a] t}
    {Q : a.denote → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W (fun ρ => P (envHd ρ)) cm (fun ρ y => Q (envHd ρ) y) B) :
    SessOK w enc A W (fun ρ' : Env (a :: Γ) => P (envHd ρ'))
      (cm.renameM (wkTop1Ren (Γ := Γ) (a := a)))
      (fun ρ' y => Q (envHd ρ') y) B :=
  h.renameM (wkTop1Ren (Γ := Γ) (a := a)) fun ρ' hp' hρ' => by
    cases ρ' with
    | cons x _ =>
      refine ⟨.cons x .nil, hp', ⟨hρ'.1, trivial⟩, ?_, fun _ hy => hy⟩
      intro _ v
      cases v with
      | zero => rfl
      | succ u => exact nomatch u

theorem sessOK_drop2_top {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a b t : Ty S} {P : Env (a :: Γ) → Prop} {cm : Comp O I (a :: Γ) t}
    {Q : Env (a :: Γ) → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W P cm Q B) :
    SessOK w enc A W
      (fun ρ' : Env (a :: b :: Γ) => P (.cons (envHd ρ') (envTl (envTl ρ'))))
      (cm.renameM (liftRen (fun ⦃_⦄ (v : Var Γ _) => (Var.succ v : Var (b :: Γ) _))))
      (fun ρ' y => Q (.cons (envHd ρ') (envTl (envTl ρ'))) y) B :=
  h.renameM _ fun ρ' hp' hρ' => by
    cases ρ' with
    | cons x ρ1 =>
      cases ρ1 with
      | cons _ ρ =>
        refine ⟨.cons x ρ, hp', ⟨hρ'.1, hρ'.2.2⟩, ?_, fun _ hy => hy⟩
        intro _ v; cases v <;> rfl

/-! ## 2. Pure Atomic Op `exprFitsW` / `exprWork` Helpers -/

section PureHelpers

variable {Pt : Type} [BitCodec Pt] {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (encT : Pt → PublicKey)

/-- Pointwise domination of `slotE.opX` by `FsSim2Ops.fsSiteOpX`. -/
private theorem slotE_opX_le_fsSiteOpX (hw64 : 64 ≤ w)
    (o : (atomicFsOps ℓ Pt C encT).Op) (x : ((atomicFsOps ℓ Pt C encT).dom o).denote) :
    (slotE ℓ Pt C encT w).opX o x ≤
      Computational.Proofs.WordRAM.Session.FsSim2Ops.fsSiteOpX ℓ Pt C encT w o x := by
  rw [show slotE ℓ Pt C encT w =
      Computational.Proofs.WordRAM.Session.FsExtCode.fsEMF0 ℓ Pt C encT w from
      Computational.Proofs.WordRAM.Session.FsSim2Base.fsEMF_sigParse_eq_fsEMF0 ℓ Pt C encT w]
  rcases o with o₁ | _
  · cases hio : Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl ℓ Pt w o₁ with
    | none =>
      have h0 : (Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE
          (Computational.Proofs.WordRAM.Compile.LoopBaseExt.loopBase (atomicPureOps ℓ Pt))
          (Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl ℓ Pt w)).opX o₁ x = 0 :=
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE_opX_none _ _ hio x
      exact h0.le.trans (Nat.zero_le _)
    | some io =>
      exact Computational.Proofs.WordRAM.Session.FsExtCode.fsEMF0_opTableOKSize ℓ Pt C encT w hw64
        (.inl o₁)
        (by
          show Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl ℓ Pt w o₁ ≠ none
          rw [hio]; exact Option.some_ne_none io) x
  · exact Nat.zero_le _

include hWin hℓ hW in
theorem pkLitExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt) (pkLitExpr ℓ Pt C encT pk) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX (pkLitExpr ℓ Pt C encT pk) ρ ≤ 2 ^ 19 :=
  let h := Computational.Proofs.WordRAM.Session.FsSim2Ops.pkLitExpr_ok hWin hℓ hW C encT pk ρ
  ⟨h.1, (Computational.Proofs.WordRAM.Session.FsSim2Ops.exprWork_le_of_le
    (slotE_opX_le_fsSiteOpX C encT hWin.1) _ ρ).trans h.2⟩

include hWin hℓ hW in
theorem idKeyLitExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt) (idKeyLitExpr ℓ Pt C encT ik) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX (idKeyLitExpr ℓ Pt C encT ik) ρ ≤ 2 ^ 19 :=
  let h := Computational.Proofs.WordRAM.Session.FsSim2Ops.idKeyLitExpr_ok hWin hℓ hW C encT ik ρ
  ⟨h.1, (Computational.Proofs.WordRAM.Session.FsSim2Ops.exprWork_le_of_le
    (slotE_opX_le_fsSiteOpX C encT hWin.1) _ ρ).trans h.2⟩

include hWin hℓ hW in
theorem bytesEq_op_ok (a b : Bytes) (cap : ℕ)
    (ha : 9 * a.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hb : 9 * b.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hmin : min a.length b.length ≤ cap) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (a, b) + 1)) ∧
      (slotE ℓ Pt C encT w).opX (.inl (.bytesEq 32 32)) (a, b) ≤
        22 * cap + 2 ^ 17 :=
  let h := Computational.Proofs.WordRAM.Session.FsSim2Ops.bytesEq_op_ok (Pt := Pt) hWin hℓ hW C encT a b cap ha hb hmin
  ⟨h.1, (slotE_opX_le_fsSiteOpX C encT hWin.1 (.inl (.bytesEq 32 32)) (a, b)).trans h.2⟩

include hWin hℓ hW in
theorem bv256Eq_op_ok (x y : BitVec 256) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .bv256Eq (x, y) + 1)) ∧
      (slotE ℓ Pt C encT w).opX (.inl .bv256Eq) (x, y) ≤ 2 ^ 16 :=
  let h := Computational.Proofs.WordRAM.Session.FsSim2Ops.bv256Eq_op_ok (Pt := Pt) hWin hℓ hW C encT x y
  ⟨h.1, (slotE_opX_le_fsSiteOpX C encT hWin.1 (.inl .bv256Eq) (x, y)).trans h.2⟩

include hWin hℓ hW in
theorem u64Eq_op_ok (x y : BitVec 64) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .u64Eq (x, y) + 1)) ∧
      (slotE ℓ Pt C encT w).opX (.inl .u64Eq) (x, y) ≤ 2 ^ 16 :=
  let h := Computational.Proofs.WordRAM.Session.FsSim2Ops.u64Eq_op_ok (Pt := Pt) hWin hℓ hW C encT x y
  ⟨h.1, (slotE_opX_le_fsSiteOpX C encT hWin.1 (.inl .u64Eq) (x, y)).trans h.2⟩

include hWin hℓ hW in
theorem u32Eq_op_ok (x y : BitVec 32) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .u32Eq (x, y) + 1)) ∧
      (slotE ℓ Pt C encT w).opX (.inl .u32Eq) (x, y) ≤ 2 ^ 16 :=
  let h := Computational.Proofs.WordRAM.Session.FsSim2Ops.u32Eq_op_ok (Pt := Pt) hWin hℓ hW C encT x y
  ⟨h.1, (slotE_opX_le_fsSiteOpX C encT hWin.1 (.inl .u32Eq) (x, y)).trans h.2⟩

include hWin hℓ hW in
theorem u8Eq_op_ok (x y : BitVec 8) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .u8Eq (x, y) + 1)) ∧
      (slotE ℓ Pt C encT w).opX (.inl .u8Eq) (x, y) ≤ 2 ^ 16 :=
  let h := Computational.Proofs.WordRAM.Session.FsSim2Ops.u8Eq_op_ok (Pt := Pt) hWin hℓ hW C encT x y
  ⟨h.1, (slotE_opX_le_fsSiteOpX C encT hWin.1 (.inl .u8Eq) (x, y)).trans h.2⟩

include hWin hℓ hW in
theorem pkEq_op_ok (x y : PublicKey) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .pkEq (x, y) + 1)) ∧
      (slotE ℓ Pt C encT w).opX (.inl .pkEq) (x, y) ≤ 2 ^ 17 :=
  let h := Computational.Proofs.WordRAM.Session.FsSim2Ops.pkEq_op_ok (Pt := Pt) hWin hℓ hW C encT x y
  ⟨h.1, (slotE_opX_le_fsSiteOpX C encT hWin.1 (.inl .pkEq) (x, y)).trans h.2⟩

include hWin hℓ hW in
theorem eqSaltExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ BV256) (ρ : Env Γ)
    (hx : exprFitsW w (aEnc ℓ Pt) x ρ) (hy : exprFitsW w (aEnc ℓ Pt) y ρ) :
    exprFitsW w (aEnc ℓ Pt) (eqSaltExpr ℓ Pt C encT x y) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX (eqSaltExpr ℓ Pt C encT x y) ρ ≤
        exprWork (slotE ℓ Pt C encT w).opX x ρ +
          exprWork (slotE ℓ Pt C encT w).opX y ρ + 2 ^ 16 := by
  have hop := bv256Eq_op_ok hWin hℓ hW C encT (x.eval ρ) (y.eval ρ)
  refine ⟨⟨⟨hx, hy⟩, trivial, hop.1⟩, ?_⟩
  dsimp only [eqSaltExpr, opPure, exprWork, Expr.eval]
  omega

include hWin hℓ hW in
theorem optBytesEqExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (B 32))) (ρ : Env Γ) (cap : ℕ)
    (hxf : exprFitsW w (aEnc ℓ Pt) x ρ) (hyf : exprFitsW w (aEnc ℓ Pt) y ρ)
    (hxB : ∀ a ∈ x.eval ρ, 9 * a.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hyB : ∀ b ∈ y.eval ρ, 9 * b.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hmin : ∀ a ∈ x.eval ρ, ∀ b ∈ y.eval ρ, min a.length b.length ≤ cap) :
    exprFitsW w (aEnc ℓ Pt) (optBytesEqExpr ℓ Pt C encT x y) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX (optBytesEqExpr ℓ Pt C encT x y) ρ ≤
        exprWork (slotE ℓ Pt C encT w).opX x ρ +
          exprWork (slotE ℓ Pt C encT w).opX y ρ + (22 * cap + 2 ^ 17) := by
  dsimp only [optBytesEqExpr]
  cases hx : x.eval ρ with
  | none =>
    cases hy : y.eval ρ with
    | none =>
      refine ⟨⟨hxf, ?_⟩, ?_⟩
      · rw [hx]; exact ⟨hyf, by rw [hy]; trivial⟩
      · simp only [exprWork, hx, hy, Option.elim]; omega
    | some b =>
      refine ⟨⟨hxf, ?_⟩, ?_⟩
      · rw [hx]; exact ⟨hyf, by rw [hy]; trivial⟩
      · simp only [exprWork, hx, hy, Option.elim]; omega
  | some a =>
    have hyr_eval : (y.renameM (fun ⦃_⦄ v => Var.succ v)).eval (.cons a ρ) = y.eval ρ :=
      Expr.renameM_eval y (fun _ _ => rfl)
    have hyr_fit : exprFitsW w (aEnc ℓ Pt) (y.renameM (fun ⦃_⦄ v => Var.succ v)) (.cons a ρ) :=
      (exprFitsW_renameM w (aEnc ℓ Pt) y _ ρ (.cons a ρ) (fun _ _ => rfl)).mpr hyf
    have hyr_wk : exprWork (slotE ℓ Pt C encT w).opX
        (y.renameM (fun ⦃_⦄ v => Var.succ v)) (.cons a ρ) =
        exprWork (slotE ℓ Pt C encT w).opX y ρ :=
      exprWork_renameM (slotE ℓ Pt C encT w).opX y _ ρ (.cons a ρ) (fun _ _ => rfl)
    cases hy : y.eval ρ with
    | none =>
      refine ⟨⟨hxf, ?_⟩, ?_⟩
      · rw [hx]; refine ⟨hyr_fit, ?_⟩; rw [hyr_eval, hy]; trivial
      · dsimp only [exprWork]; rw [hx]; dsimp only [Option.elim, exprWork]
        rw [hyr_eval, hy, hyr_wk]; dsimp only [Option.elim]; omega
    | some b =>
      have hop := bytesEq_op_ok hWin hℓ hW C encT a b cap
        (hxB a (hx ▸ rfl)) (hyB b (hy ▸ rfl)) (hmin a (hx ▸ rfl) b (hy ▸ rfl))
      refine ⟨⟨hxf, ?_⟩, ?_⟩
      · rw [hx]; refine ⟨hyr_fit, ?_⟩; rw [hyr_eval, hy]
        exact ⟨⟨trivial, trivial⟩, trivial, hop.1⟩
      · dsimp only [exprWork]; rw [hx]; dsimp only [Option.elim, exprWork]
        rw [hyr_eval, hy, hyr_wk]
        dsimp only [Option.elim, exprWork, opPure, Expr.eval, Env.get]
        change exprWork (slotE ℓ Pt C encT w).opX x ρ +
          (exprWork (slotE ℓ Pt C encT w).opX y ρ +
            ((0 + 0) + (slotE ℓ Pt C encT w).opX (.inl (.bytesEq 32 32)) (a, b))) ≤ _
        have := hop.2; omega

include hWin hℓ hW in
theorem eqLpubExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ lpubT) (ρ : Env Γ) (cap : ℕ)
    (hxf : exprFitsW w (aEnc ℓ Pt) x ρ) (hyf : exprFitsW w (aEnc ℓ Pt) y ρ)
    (hxPQ : 9 * (x.eval ρ).2.1.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hyPQ : 9 * (y.eval ρ).2.1.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hxAd : ∀ a ∈ (x.eval ρ).2.2.2,
      9 * a.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hyAd : ∀ b ∈ (y.eval ρ).2.2.2,
      9 * b.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hminPQ : min (x.eval ρ).2.1.length (y.eval ρ).2.1.length ≤ cap)
    (hminAd : ∀ a ∈ (x.eval ρ).2.2.2, ∀ b ∈ (y.eval ρ).2.2.2, min a.length b.length ≤ cap) :
    exprFitsW w (aEnc ℓ Pt) (eqLpubExpr ℓ Pt C encT x y) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX (eqLpubExpr ℓ Pt C encT x y) ρ ≤
        exprWork (slotE ℓ Pt C encT w).opX x ρ +
          exprWork (slotE ℓ Pt C encT w).opX y ρ + (44 * cap + 2 ^ 20) := by
  have hu := u32Eq_op_ok hWin hℓ hW C encT (x.eval ρ).1 (y.eval ρ).1
  have hpq := bytesEq_op_ok hWin hℓ hW C encT (x.eval ρ).2.1 (y.eval ρ).2.1 cap hxPQ hyPQ hminPQ
  have hs := bv256Eq_op_ok hWin hℓ hW C encT (x.eval ρ).2.2.1 (y.eval ρ).2.2.1
  have had := optBytesEqExpr_ok hWin hℓ hW C encT
    (Γ := .prod lpubT lpubT :: Γ)
    (.snd (.snd (.snd (.fst (.var .zero)))))
    (.snd (.snd (.snd (.snd (.var .zero)))))
    (.cons (x.eval ρ, y.eval ρ) ρ) cap trivial trivial hxAd hyAd hminAd
  refine ⟨⟨⟨hxf, hyf⟩, ⟨⟨⟨trivial, trivial⟩, trivial, hu.1⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial, hpq.1⟩,
      ⟨⟨⟨trivial, trivial⟩, trivial, hs.1⟩, had.1⟩⟩⟩⟩, ?_⟩
  have h1 := hu.2; have h2 := hpq.2; have h3 := hs.2; have h4 := had.2
  dsimp only [eqLpubExpr, exprWork, opPure, Expr.eval, Env.get] at h4 ⊢
  refine Nat.add_le_add_left ?_ _
  simp only [Nat.zero_add, Nat.add_zero] at h4 ⊢
  change (slotE ℓ Pt C encT w).opX (.inl .u32Eq) ((x.eval ρ).1, (y.eval ρ).1) +
    ((slotE ℓ Pt C encT w).opX (.inl (.bytesEq 32 32)) ((x.eval ρ).2.1, (y.eval ρ).2.1) +
      ((slotE ℓ Pt C encT w).opX (.inl .bv256Eq) ((x.eval ρ).2.2.1, (y.eval ρ).2.2.1) +
        exprWork (slotE ℓ Pt C encT w).opX
          (optBytesEqExpr ℓ Pt C encT (Γ := .prod lpubT lpubT :: Γ)
            (.snd (.snd (.snd (.fst (.var .zero)))))
            (.snd (.snd (.snd (.snd (.var .zero))))))
          (.cons (x.eval ρ, y.eval ρ) ρ))) ≤ 44 * cap + 2 ^ 20
  omega

include hWin hℓ hW in
theorem eqWireSaltCtExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) (ρ : Env Γ) (cap : ℕ)
    (hxf : exprFitsW w (aEnc ℓ Pt) x ρ) (hyf : exprFitsW w (aEnc ℓ Pt) y ρ)
    (hxS : 9 * (x.eval ρ).1.1.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hyS : 9 * (y.eval ρ).1.1.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hminS : min (x.eval ρ).1.1.length (y.eval ρ).1.1.length ≤ cap) :
    exprFitsW w (aEnc ℓ Pt) (eqWireSaltCtExpr ℓ Pt C encT x y) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX (eqWireSaltCtExpr ℓ Pt C encT x y) ρ ≤
        exprWork (slotE ℓ Pt C encT w).opX x ρ +
          exprWork (slotE ℓ Pt C encT w).opX y ρ + (22 * cap + 2 ^ 19) := by
  have hser := bytesEq_op_ok hWin hℓ hW C encT (x.eval ρ).1.1 (y.eval ρ).1.1 cap hxS hyS hminS
  have htag := u64Eq_op_ok hWin hℓ hW C encT (x.eval ρ).1.2 (y.eval ρ).1.2
  have hs := bv256Eq_op_ok hWin hℓ hW C encT (x.eval ρ).2 (y.eval ρ).2
  refine ⟨⟨⟨hxf, hyf⟩, ⟨⟨⟨trivial, trivial⟩, trivial, hser.1⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial, htag.1⟩, ⟨⟨trivial, trivial⟩, trivial, hs.1⟩⟩⟩⟩, ?_⟩
  have h1 := hser.2; have h2 := htag.2; have h3 := hs.2
  dsimp only [eqWireSaltCtExpr, exprWork, opPure, Expr.eval, Env.get]
  refine Nat.add_le_add_left ?_ _
  change (0 + (slotE ℓ Pt C encT w).opX (.inl (.bytesEq 32 32)) ((x.eval ρ).1.1, (y.eval ρ).1.1)) +
    ((0 + (slotE ℓ Pt C encT w).opX (.inl .u64Eq) ((x.eval ρ).1.2, (y.eval ρ).1.2)) +
      (0 + (slotE ℓ Pt C encT w).opX (.inl .bv256Eq) ((x.eval ρ).2, (y.eval ρ).2))) ≤ 22 * cap + 2 ^ 19
  omega

include hWin hℓ hW in
theorem eqWireSignalHdrExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSignalHdrT) (ρ : Env Γ) (cap : ℕ)
    (hxf : exprFitsW w (aEnc ℓ Pt) x ρ) (hyf : exprFitsW w (aEnc ℓ Pt) y ρ)
    (hxPQ : 9 * (x.eval ρ).2.1.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hyPQ : 9 * (y.eval ρ).2.1.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hxAd : ∀ a ∈ (x.eval ρ).2.2,
      9 * a.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hyAd : ∀ b ∈ (y.eval ρ).2.2,
      9 * b.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hminPQ : min (x.eval ρ).2.1.length (y.eval ρ).2.1.length ≤ cap)
    (hminAd : ∀ a ∈ (x.eval ρ).2.2, ∀ b ∈ (y.eval ρ).2.2, min a.length b.length ≤ cap) :
    exprFitsW w (aEnc ℓ Pt) (eqWireSignalHdrExpr ℓ Pt C encT x y) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX (eqWireSignalHdrExpr ℓ Pt C encT x y) ρ ≤
        exprWork (slotE ℓ Pt C encT w).opX x ρ +
          exprWork (slotE ℓ Pt C encT w).opX y ρ + (44 * cap + 2 ^ 20) := by
  have hv := u8Eq_op_ok hWin hℓ hW C encT (x.eval ρ).1.1 (y.eval ρ).1.1
  have hrk := pkEq_op_ok hWin hℓ hW C encT (x.eval ρ).1.2.1 (y.eval ρ).1.2.1
  have hctr := u32Eq_op_ok hWin hℓ hW C encT (x.eval ρ).1.2.2.1 (y.eval ρ).1.2.2.1
  have hpctr := u32Eq_op_ok hWin hℓ hW C encT (x.eval ρ).1.2.2.2 (y.eval ρ).1.2.2.2
  have hpq := bytesEq_op_ok hWin hℓ hW C encT (x.eval ρ).2.1 (y.eval ρ).2.1 cap hxPQ hyPQ hminPQ
  have had := optBytesEqExpr_ok hWin hℓ hW C encT
    (Γ := .prod wireSignalHdrT wireSignalHdrT :: Γ)
    (.snd (.snd (.fst (.var .zero))))
    (.snd (.snd (.snd (.var .zero))))
    (.cons (x.eval ρ, y.eval ρ) ρ) cap trivial trivial hxAd hyAd hminAd
  refine ⟨⟨⟨hxf, hyf⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial, hv.1⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial, hrk.1⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial, hctr.1⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial, hpctr.1⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial, hpq.1⟩, had.1⟩⟩⟩⟩⟩⟩, ?_⟩
  have h1 := hv.2; have h2 := hrk.2; have h3 := hctr.2; have h4 := hpctr.2
  have h5 := hpq.2; have h6 := had.2
  dsimp only [eqWireSignalHdrExpr, exprWork, opPure, Expr.eval, Env.get] at h6 ⊢
  refine Nat.add_le_add_left ?_ _
  simp only [Nat.zero_add, Nat.add_zero] at h6 ⊢
  change (slotE ℓ Pt C encT w).opX (.inl .u8Eq) ((x.eval ρ).1.1, (y.eval ρ).1.1) +
    ((slotE ℓ Pt C encT w).opX (.inl .pkEq) ((x.eval ρ).1.2.1, (y.eval ρ).1.2.1) +
      ((slotE ℓ Pt C encT w).opX (.inl .u32Eq) ((x.eval ρ).1.2.2.1, (y.eval ρ).1.2.2.1) +
        ((slotE ℓ Pt C encT w).opX (.inl .u32Eq) ((x.eval ρ).1.2.2.2, (y.eval ρ).1.2.2.2) +
          ((slotE ℓ Pt C encT w).opX (.inl (.bytesEq 32 32)) ((x.eval ρ).2.1, (y.eval ρ).2.1) +
            exprWork (slotE ℓ Pt C encT w).opX
              (optBytesEqExpr ℓ Pt C encT (Γ := .prod wireSignalHdrT wireSignalHdrT :: Γ)
                (.snd (.snd (.fst (.var .zero))))
                (.snd (.snd (.snd (.var .zero)))))
              (.cons (x.eval ρ, y.eval ρ) ρ))))) ≤
    44 * cap + 2 ^ 20
  omega

omit [BitCodec Pt] in
theorem qFree_pkLitExpr {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) = true := rfl

omit [BitCodec Pt] in
theorem qFree_idKeyLitExpr {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) = true := rfl

omit [BitCodec Pt] in
theorem qFree_optBytesEqExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (B 32)))
    (hx : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) x = true)
    (hy : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) y = true) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (optBytesEqExpr ℓ Pt C encT x y) = true := by
  dsimp only [optBytesEqExpr, qFree, opPure]
  rw [qFree_renameM, hx, hy]; rfl

omit [BitCodec Pt] in
theorem qFree_eqLpubExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ lpubT)
    (hx : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) x = true)
    (hy : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) y = true) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (eqLpubExpr ℓ Pt C encT x y) = true := by
  dsimp only [eqLpubExpr, qFree, opPure]
  rw [hx, hy]; rfl

omit [BitCodec Pt] in
theorem qFree_eqWireSaltCtExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT)
    (hx : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) x = true)
    (hy : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) y = true) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (eqWireSaltCtExpr ℓ Pt C encT x y) = true := by
  dsimp only [eqWireSaltCtExpr, qFree, opPure]
  rw [hx, hy]; rfl

omit [BitCodec Pt] in
theorem qFree_eqWireSignalHdrExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSignalHdrT)
    (hx : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) x = true)
    (hy : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) y = true) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (eqWireSignalHdrExpr ℓ Pt C encT x y) = true := by
  dsimp only [eqWireSignalHdrExpr, qFree, opPure]
  rw [hx, hy]; rfl

omit [BitCodec Pt] in
theorem qFree_eqSaltExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ BV256)
    (hx : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) x = true)
    (hy : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) y = true) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (eqSaltExpr ℓ Pt C encT x y) = true := by
  dsimp only [eqSaltExpr, qFree, opPure]
  rw [hx, hy]; rfl

omit [BitCodec Pt] in
theorem qFree_saltOfSlotAdExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT)
    (ha : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) a = true) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (saltOfSlotAdExpr ℓ Pt C encT a) = true := by
  dsimp only [saltOfSlotAdExpr, qFree]; exact ha

end PureHelpers

/-! ## 3. Structural `SessOK` Combinators for `slotLiftE` -/

section SlotLiftEComb

variable {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ} (hw0 : 0 < w)
  (C : Crypto) (encT : Pt → PublicKey)

/-- Any `qFree` expression lifts via `slotLiftE` to `.ret e` — discharge directly via `exprFitsW` + `exprWork`. -/
theorem slotLiftE_ret_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ t}
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) e = true)
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ))
    (hwork : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprWork (slotE ℓ Pt C encT w).opX e ρ ≤ B) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT e) Q B := by
  have heq : slotLiftE hw0 C encT e = .ret e := by
    dsimp only [slotLiftE]
    rw [Computational.Proofs.WordRAM.Session.FsSim1Inst.liftE_of_qFree
      (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (TEmbed.mid (SessionPrim.sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0)) e hq]
    rfl
  rw [heq]
  exact SessOK.ret _ _ hfits hpost hwork


theorem slotLiftE_letE_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ a)
    (body : Expr (atomicFsOps ℓ Pt C encT) (a :: Γ) b)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.letE e body) = false) :
    slotLiftE hw0 C encT (.letE e body) =
      .bind (slotLiftE hw0 C encT e) (slotLiftE hw0 C encT body) := by
  dsimp only [slotLiftE, liftE, guardQ]
  change Comp.inlR _ _ (if qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.letE e body) = true then _ else _) = _
  rw [hq]; rfl

theorem slotLiftE_pair_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (x : Expr (atomicFsOps ℓ Pt C encT) Γ a) (y : Expr (atomicFsOps ℓ Pt C encT) Γ b)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.pair x y) = false) :
    slotLiftE hw0 C encT (.pair x y) =
      .bind (slotLiftE hw0 C encT x)
        (.bind (slotLiftE hw0 C encT y).wk1 (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
  dsimp only [slotLiftE, liftE, guardQ]
  change Comp.inlR _ _ (if qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.pair x y) = true then _ else _) = _
  rw [hq]
  simp only [Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM]

theorem slotLiftE_and_eq {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ .bool)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.and x y) = false) :
    slotLiftE hw0 C encT (.and x y) =
      .bind (slotLiftE hw0 C encT x)
        (.bind (slotLiftE hw0 C encT y).wk1 (.ret (.and (.var (.succ .zero)) (.var .zero)))) := by
  dsimp only [slotLiftE, liftE, guardQ]
  change Comp.inlR _ _ (if qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.and x y) = true then _ else _) = _
  rw [hq]
  simp only [Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM]

theorem slotLiftE_ite_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Expr (atomicFsOps ℓ Pt C encT) Γ .bool)
    (a b : Expr (atomicFsOps ℓ Pt C encT) Γ t)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.ite c a b) = false) :
    slotLiftE hw0 C encT (.ite c a b) =
      .bind (slotLiftE hw0 C encT c)
        (.ite (.var .zero) (slotLiftE hw0 C encT a).wk1 (slotLiftE hw0 C encT b).wk1) := by
  dsimp only [slotLiftE, liftE, guardQ]
  change Comp.inlR _ _ (if qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.ite c a b) = true then _ else _) = _
  rw [hq]
  simp only [Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM]

theorem slotLiftE_caseOpt_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt a))
    (nBr : Expr (atomicFsOps ℓ Pt C encT) Γ t)
    (sBr : Expr (atomicFsOps ℓ Pt C encT) (a :: Γ) t)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.caseOpt e nBr sBr) = false) :
    slotLiftE hw0 C encT (.caseOpt e nBr sBr) =
      .bind (slotLiftE hw0 C encT e)
        (.caseOpt (.var .zero) (slotLiftE hw0 C encT nBr).wk1
          ((slotLiftE hw0 C encT sBr).renameM
            (liftRen (fun ⦃_⦄ v => (Var.succ v : Var (.opt a :: Γ) _))))) := by
  dsimp only [slotLiftE, liftE, guardQ]
  change Comp.inlR _ _ (if qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.caseOpt e nBr sBr) = true
    then _ else _) = _
  rw [hq]
  simp only [Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM]

theorem slotLiftE_opPure_eq {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : AtomicPureOp) (a : Expr (atomicFsOps ℓ Pt C encT) Γ (o.dom ℓ Pt))
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (opPure ℓ Pt C encT o a) = false) :
    slotLiftE hw0 C encT (opPure ℓ Pt C encT o a) =
      .bind (slotLiftE hw0 C encT a) (.ret (opPure ℓ Pt C encT o (.var .zero))) := by
  dsimp only [slotLiftE, opPure, liftE, guardQ]
  change Comp.inlR _ _ (dite ((fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) (Sum.inl o)).isSome = true) _ _) = _
  have hnone : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) (Sum.inl o)).isSome = false := rfl
  simp only [hnone, Bool.false_eq_true, ↓reduceDIte]
  change Comp.inlR _ _ (if qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.op (Sum.inl o) a) = true
    then _ else _) = _
  rw [show qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.op (Sum.inl o) a) = false from hq]
  rfl

theorem slotLiftE_pair {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {x : Expr (atomicFsOps ℓ Pt C encT) Γ a} {y : Expr (atomicFsOps ℓ Pt C encT) Γ b}
    {P : Env Γ → Prop} {Qx : Env Γ → a.denote → Prop} {Qy : Env Γ → b.denote → Prop}
    {Bx By : ℕ}
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.pair x y) = false)
    (hx : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT x) Qx Bx)
    (hy : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT y) Qy By) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT (.pair x y)) (fun ρ p => Qx ρ p.1 ∧ Qy ρ p.2) (Bx + By) := by
  rw [slotLiftE_pair_eq hw0 C encT x y hq]
  refine (SessOK.bind hx
    (SessOK.bind ((sessOK_wk1 hy).conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      (SessOK.ret (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
        (e := Expr.pair (.var (.succ .zero)) (.var .zero))
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ' ⟨⟨_, hqx⟩, hqy⟩ _ => by
          cases ρ' with | cons y' ρ1 => cases ρ1 with | cons x' ρ0 => exact ⟨hqx, hqy⟩)
        (fun _ _ _ => le_refl 0)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem slotLiftE_and {Γ : List (Ty (atomicSig ℓ Pt))}
    {x y : Expr (atomicFsOps ℓ Pt C encT) Γ .bool} {P : Env Γ → Prop} {Bx By : ℕ}
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.and x y) = false)
    (hx : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT x) (fun _ _ => True) Bx)
    (hy : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT y) (fun _ _ => True) By) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT (.and x y)) (fun _ _ => True) (Bx + By) := by
  rw [slotLiftE_and_eq hw0 C encT x y hq]
  have hret : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (.bool :: .bool :: Γ) => (P (envTl (envTl ρ')) ∧ True) ∧ True)
      (.ret (Expr.and (.var (.succ .zero)) (.var .zero))) (fun _ _ => True) 0 :=
    SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      (fun _ _ _ => le_refl 0)
  have hwy : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (.bool :: Γ) => P (envTl ρ') ∧ True)
      (slotLiftE hw0 C encT y).wk1 (fun _ _ => True) By :=
    (sessOK_wk1 hy).conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl
  have hbind := SessOK.bind (Qb := fun _ _ => True) hx
    (SessOK.bind (Qb := fun _ _ => True) hwy hret)
  exact hbind.conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

theorem slotLiftE_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt a)}
    {nBr : Expr (atomicFsOps ℓ Pt C encT) Γ t}
    {sBr : Expr (atomicFsOps ℓ Pt C encT) (a :: Γ) t}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop}
    {Be Bn Bs : ℕ}
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.caseOpt e nBr sBr) = false)
    (he : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT e) (fun ρ o => ∀ x, o = some x → Qa ρ x) Be)
    (hn : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT nBr) Q Bn)
    (hs : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (slotLiftE hw0 C encT sBr) (fun ρ' y => Q (envTl ρ') y) Bs) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT (.caseOpt e nBr sBr)) Q (Be + max Bn Bs) := by
  rw [slotLiftE_caseOpt_eq hw0 C encT e nBr sBr hq]
  refine (SessOK.bind he
    (sessOK_caseOpt_max
      (e := (Expr.var .zero : Expr _ (.opt a :: Γ) (.opt a)))
      (Qa := fun ρ' x => Qa (envTl ρ') x)
      (fun ρ' hp' _ => ⟨trivial, le_refl 0, fun x hx => by
        cases ρ' with | cons o _ => exact hp'.2 x hx⟩)
      ((sessOK_wk1 hn).conseq (fun _ h => h.1.1) (fun _ _ _ hy => hy) le_rfl)
      ((sessOK_drop2_top hs).conseq
        (fun _ ⟨⟨hP, _⟩, hqa⟩ => ⟨hP, hqa⟩)
        (fun _ _ _ hy => hy) le_rfl))).conseq
    (fun _ h => h) (fun _ _ _ hy => hy) (by omega)

theorem slotLiftE_opPtEncPk {Γ : List (Ty (atomicSig ℓ Pt))}
    (hWin : RAMWordWindow w)
    (hPtLe : Computational.Proofs.WordRAM.Native.SessLayPt.ptBitsOf Pt ≤ 512)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length =
      Computational.Proofs.WordRAM.Native.SessLayPt.ptBitsOf Pt)
    {P : Env Γ → Prop} {a : Expr (atomicFsOps ℓ Pt C encT) Γ PtT} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT a) (fun _ _ => True) Ba) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT (opPtEncPk ℓ Pt C encT a)) (fun _ _ => True)
      (Ba + (2 ^ 20 + 6)) := by
  have hIs : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) (Sum.inr (Sum.inl .ptEncPk))).isSome = true := rfl
  change SessOK _ _ _ _ _ (.bind (slotLiftE hw0 C encT a)
    (.bind (.query (I := slotPadI ℓ Pt C encT w hw0)
        (Sum.inl (Sum.inl ⟨Sum.inr (Sum.inl .ptEncPk), hIs⟩)) (.var .zero))
      (.ret (.var .zero)))) _ _
  refine ⟨fun ρ hp hρ => ?_, fun _ _ _ _ _ => trivial, fun ρ hp hρ => ?_⟩
  · refine ⟨ha.fits ρ hp hρ, fun x hx => ⟨ha.valFitsW hp hρ hx, ⟨trivial, fun pk _ =>
      valFitsW_pk hWin.1 pk⟩, fun pk _ => ⟨valFitsW_pk hWin.1 pk, trivial⟩⟩⟩
  · refine (Computational.Proofs.WordRAM.Session.SessLiftSOK.dynX_bind_le _ _ _ _ ρ
      (ha.dyn ρ hp hρ) fun x _ =>
      Computational.Proofs.WordRAM.Session.SessLiftSOK.dynX_bind_le _ _ _ _ (.cons x ρ) (by
        dsimp only [dynX, exprWork, slotSiteD]
        have hq := fsCovPrimCode_XQ_ptEnc_le (n := n) hw0 C encT hPtLe hPtEq hIs x
        change 0 + ((Computational.Proofs.WordRAM.Session.FsCodeDefs.slotOtccaQC
          ℓ Pt C encT w hw0 n).XQ (.inl (.inl ⟨.inr (.inl .ptEncPk), hIs⟩)) x + 6) ≤ 2 ^ 20 + 6
        omega)
      (fun _ _ => by dsimp only [dynX, exprWork]; exact le_refl 0)).trans (by omega)

end SlotLiftEComb

/-! ## 4. Concrete Lifted Expression Macros (`eqSlotAdExpr`, `lHeaderExpr`) -/

section LiftedMacros

variable {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hw0 : 0 < w)
  (hPtLe : Computational.Proofs.WordRAM.Native.SessLayPt.ptBitsOf Pt ≤ 512)
  (hPtEq : ∀ p : Pt, (BitCodec.encode p).length =
    Computational.Proofs.WordRAM.Native.SessLayPt.ptBitsOf Pt)
  (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (encT : Pt → PublicKey)

include hWin hPtLe hPtEq hℓ hW in
theorem slotLiftE_optPtEqExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt PtT))
    (hxq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) x = true)
    (hyq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) y = true)
    {P : Env Γ → Prop} {Bx By : ℕ}
    (hx : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) x ρ ∧ exprWork (slotE ℓ Pt C encT w).opX x ρ ≤ Bx)
    (hy : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) y ρ ∧ exprWork (slotE ℓ Pt C encT w).opX y ρ ≤ By) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT (optPtEqExpr ℓ Pt C encT x y))
      (fun _ _ => True) (Bx + By + 2 ^ 22) := by
  have hqOuter : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (optPtEqExpr ℓ Pt C encT x y) = false := by
    dsimp only [optPtEqExpr, qFree, opPure, opPtEncPk]
    rw [qFree_renameM, hxq, hyq]; rfl
  have hqNone : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (Expr.caseOpt y (.bool true) (.bool false)) = true := by
    dsimp only [qFree]; rw [hyq]; rfl
  have hqInner : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (Expr.caseOpt (y.renameM (fun ⦃_⦄ v => Var.succ v)) (.bool false)
        (opPure ℓ Pt C encT .pkEq
          (.pair (opPtEncPk ℓ Pt C encT (.var (.succ .zero)))
            (opPtEncPk ℓ Pt C encT (.var .zero))))) = false := by
    dsimp only [qFree, opPure, opPtEncPk]
    rw [qFree_renameM, hyq]; rfl
  have hqPkEq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (opPure ℓ Pt C encT .pkEq
        (.pair (opPtEncPk ℓ Pt C encT (.var (.succ .zero)))
          (opPtEncPk ℓ Pt C encT (.var .zero))) :
        Expr _ (PtT :: PtT :: Γ) .bool) = false := rfl
  have hqPair : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (Expr.pair (opPtEncPk ℓ Pt C encT (.var (.succ .zero)))
        (opPtEncPk ℓ Pt C encT (.var .zero)) :
        Expr _ (PtT :: PtT :: Γ) (.prod PK PK)) = false := rfl
  have hpkRet : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun _ : Env (.prod PK PK :: PtT :: PtT :: Γ) => True)
      (.ret (opPure ℓ Pt C encT .pkEq (.var .zero))) (fun _ _ => True) (2 ^ 17) :=
    SessOK.ret _ _
      (fun ρ' _ _ => ⟨trivial, trivial,
        (pkEq_op_ok hWin hℓ hW C encT (envHd ρ').1 (envHd ρ').2).1⟩)
      (fun _ _ _ => trivial)
      (fun ρ' _ _ => by
        cases ρ' with
        | cons p _ =>
          have hk := (pkEq_op_ok hWin hℓ hW C encT p.1 p.2).2
          dsimp only [exprWork, slotSiteD, opPure, Expr.eval]
          exact (Nat.zero_add _).trans_le hk)
  have hpair : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (PtT :: PtT :: Γ) => (P (envTl (envTl ρ')) ∧ True) ∧ True)
      (slotLiftE hw0 C encT (opPure ℓ Pt C encT .pkEq
        (.pair (opPtEncPk ℓ Pt C encT (.var (.succ .zero)))
          (opPtEncPk ℓ Pt C encT (.var .zero)))))
      (fun _ _ => True) ((0 + (2 ^ 20 + 6)) + (0 + (2 ^ 20 + 6)) + 2 ^ 17) := by
    rw [slotLiftE_opPure_eq hw0 C encT .pkEq _ hqPkEq]
    exact SessOK.bind
      (slotLiftE_pair hw0 C encT hqPair
        (slotLiftE_opPtEncPk hw0 C encT hWin hPtLe hPtEq
          (slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
            (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)))
        (slotLiftE_opPtEncPk hw0 C encT hWin hPtLe hPtEq
          (slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
            (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))))
      (hpkRet.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
  have hInner : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (PtT :: Γ) => P (envTl ρ') ∧ True)
      (slotLiftE hw0 C encT
        (Expr.caseOpt (y.renameM (fun ⦃_⦄ v => Var.succ v)) (.bool false)
          (opPure ℓ Pt C encT .pkEq
            (.pair (opPtEncPk ℓ Pt C encT (.var (.succ .zero)))
              (opPtEncPk ℓ Pt C encT (.var .zero))))))
      (fun _ _ => True)
      (By + max 0 ((0 + (2 ^ 20 + 6)) + (0 + (2 ^ 20 + 6)) + 2 ^ 17)) :=
    slotLiftE_caseOpt hw0 C encT (Qa := fun _ _ => True) (Q := fun _ _ => True) hqInner
      (slotLiftE_ret_of_qFree hw0 C encT (by rw [qFree_renameM, hyq])
        (fun ρ' hp' hρ' => by
          cases ρ' with
          | cons _ ρ0 =>
            exact (exprFitsW_renameM w (aEnc ℓ Pt) y _ ρ0 (.cons _ ρ0) (fun _ _ => rfl)).mpr
              (hy ρ0 hp'.1 hρ'.2).1)
        (fun _ _ _ _ _ => trivial)
        (fun ρ' hp' hρ' => by
          cases ρ' with
          | cons _ ρ0 =>
            rw [exprWork_renameM (slotE ℓ Pt C encT w).opX y _ ρ0 (.cons _ ρ0) (fun _ _ => rfl)]
            exact (hy ρ0 hp'.1 hρ'.2).2))
      (slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
        (fun _ _ _ => le_refl 0))
      hpair
  exact (slotLiftE_caseOpt hw0 C encT (Qa := fun _ _ => True) (Q := fun _ _ => True) hqOuter
    (slotLiftE_ret_of_qFree hw0 C encT hxq
      (fun ρ hp hρ => (hx ρ hp hρ).1) (fun _ _ _ _ _ => trivial)
      (fun ρ hp hρ => (hx ρ hp hρ).2))
    (slotLiftE_ret_of_qFree hw0 C encT hqNone
      (fun ρ hp hρ => ⟨(hy ρ hp hρ).1, by cases y.eval ρ <;> trivial⟩)
      (fun _ _ _ => trivial)
      (fun ρ hp hρ => by
        dsimp only [exprWork]; cases y.eval ρ <;> exact (hy ρ hp hρ).2))
    hInner).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

include hWin hPtLe hPtEq hℓ hW in
theorem slotLiftE_eqSlotAdExpr_ok (cap : ℕ) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.prod (slotAdT (ℓ := ℓ) (Pt := Pt)) (slotAdT (ℓ := ℓ) (Pt := Pt))] =>
        let p : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote × (slotAdT (ℓ := ℓ) (Pt := Pt)).denote :=
          envHd ρ
        SlotAdBound (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) p.1 ∧
        SlotAdBound (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) p.2 ∧
        min p.1.2.2.2.1.length p.2.2.2.2.1.length ≤ cap ∧
        (∀ a ∈ p.1.2.2.2.2.2, ∀ b ∈ p.2.2.2.2.2.2, min a.length b.length ≤ cap))
      (slotLiftE hw0 C encT
        (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
      (fun _ _ => True) (44 * cap + 2 ^ 23) := by
  let SMax := sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
  let P0 : Env [.prod (slotAdT (ℓ := ℓ) (Pt := Pt)) (slotAdT (ℓ := ℓ) (Pt := Pt))] → Prop :=
    fun ρ =>
      let p := envHd ρ
      SlotAdBound SMax p.1 ∧ SlotAdBound SMax p.2 ∧
      min p.1.2.2.2.1.length p.2.2.2.2.1.length ≤ cap ∧
      (∀ a ∈ p.1.2.2.2.2.2, ∀ b ∈ p.2.2.2.2.2.2, min a.length b.length ≤ cap)
  let Pfig : (fig8PubAdT (ℓ := ℓ) (Pt := Pt)).denote ×
      (fig8PubAdT (ℓ := ℓ) (Pt := Pt)).denote → Prop := fun p =>
    9 * p.1.2.2.1.length + 1 ≤ SMax ∧
    9 * p.2.2.2.1.length + 1 ≤ SMax ∧
    (∀ a ∈ p.1.2.2.2.2, 9 * a.length + 1 ≤ SMax) ∧
    (∀ b ∈ p.2.2.2.2.2, 9 * b.length + 1 ≤ SMax) ∧
    min p.1.2.2.1.length p.2.2.2.1.length ≤ cap ∧
    (∀ a ∈ p.1.2.2.2.2, ∀ b ∈ p.2.2.2.2.2, min a.length b.length ≤ cap)
  let TSlot : Ty (atomicSig ℓ Pt) := slotAdT
  let TFig : Ty (atomicSig ℓ Pt) := fig8PubAdT
  have hPair1 : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P0 (slotLiftE hw0 C encT (Expr.pair (.fst (.var .zero)) (.snd (.var .zero)) :
        Expr _ [.prod TSlot TSlot] (.prod TSlot TSlot)))
      (fun _ y => Pfig (y.1.2, y.2.2)) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ hp _ => by
        cases ρ with
        | cons x _ => exact ⟨hp.1.1, hp.2.1.1, hp.1.2, hp.2.1.2, hp.2.2.1, hp.2.2.2⟩)
      (fun _ _ _ => le_refl 0)
  have hPair2 : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (.prod TSlot TSlot :: [.prod TSlot TSlot]) =>
        P0 (envTl ρ) ∧ Pfig ((envHd ρ).1.2, (envHd ρ).2.2))
      (slotLiftE hw0 C encT (Expr.pair (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero))) :
        Expr _ (.prod TSlot TSlot :: [.prod TSlot TSlot]) (.prod TFig TFig)))
      (fun _ y => Pfig y) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ hp _ => by cases ρ with | cons x _ => exact hp.2)
      (fun _ _ _ => le_refl 0)
  have hEqNat : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (.prod TFig TFig :: .prod TSlot TSlot :: [.prod TSlot TSlot]) =>
        (P0 (envTl (envTl ρ)) ∧ Pfig ((envHd (envTl ρ)).1.2, (envHd (envTl ρ)).2.2)) ∧
        Pfig (envHd ρ))
      (slotLiftE hw0 C encT (Expr.eqN (.fst (.fst (.fst (.var .zero)))) (.fst (.fst (.snd (.var .zero)))) :
        Expr _ (.prod TFig TFig :: .prod TSlot TSlot :: [.prod TSlot TSlot]) .bool))
      (fun _ _ => True) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl
      (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  have hEqPt : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (.prod TFig TFig :: .prod TSlot TSlot :: [.prod TSlot TSlot]) =>
        (P0 (envTl (envTl ρ)) ∧ Pfig ((envHd (envTl ρ)).1.2, (envHd (envTl ρ)).2.2)) ∧
        Pfig (envHd ρ))
      (slotLiftE hw0 C encT (optPtEqExpr ℓ Pt C encT
        (.snd (.fst (.fst (.var .zero)))) (.snd (.fst (.snd (.var .zero))))))
      (fun _ _ => True) (0 + 0 + 2 ^ 22) :=
    slotLiftE_optPtEqExpr_ok hWin hw0 hPtLe hPtEq hℓ hW C encT _ _ rfl rfl
      (fun _ _ _ => ⟨trivial, le_refl 0⟩) (fun _ _ _ => ⟨trivial, le_refl 0⟩)
  let lx : Expr (atomicFsOps ℓ Pt C encT) (.prod TFig TFig :: .prod TSlot TSlot :: [.prod TSlot TSlot]) lpubT :=
    .snd (.fst (.var .zero))
  let ly : Expr (atomicFsOps ℓ Pt C encT) (.prod TFig TFig :: .prod TSlot TSlot :: [.prod TSlot TSlot]) lpubT :=
    .snd (.snd (.var .zero))
  have hEqLpub : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (.prod TFig TFig :: .prod TSlot TSlot :: [.prod TSlot TSlot]) =>
        (P0 (envTl (envTl ρ)) ∧ Pfig ((envHd (envTl ρ)).1.2, (envHd (envTl ρ)).2.2)) ∧
        Pfig (envHd ρ))
      (slotLiftE hw0 C encT (eqLpubExpr ℓ Pt C encT lx ly))
      (fun _ _ => True) (44 * cap + 2 ^ 20) :=
    slotLiftE_ret_of_qFree hw0 C encT (qFree_eqLpubExpr C encT lx ly rfl rfl)
      (fun ρ hp _ => by
        cases ρ with
        | cons x ρ' =>
          exact (eqLpubExpr_ok hWin hℓ hW C encT lx ly (.cons x ρ') cap trivial trivial
            hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2).1)
      (fun _ _ _ => trivial)
      (fun ρ hp _ => by
        cases ρ with
        | cons x ρ' =>
          have h : exprWork (slotE ℓ Pt C encT w).opX (eqLpubExpr ℓ Pt C encT lx ly) (.cons x ρ') ≤
              0 + 0 + (44 * cap + 2 ^ 20) :=
            (eqLpubExpr_ok hWin hℓ hW C encT lx ly (.cons x ρ') cap trivial trivial
              hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2).2
          exact h.trans_eq (Nat.zero_add _))
  have hFig : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (.prod TSlot TSlot :: [.prod TSlot TSlot]) =>
        P0 (envTl ρ) ∧ Pfig ((envHd ρ).1.2, (envHd ρ).2.2))
      (slotLiftE hw0 C encT (eqFig8PubAdExpr ℓ Pt C encT
        (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero)))))
      (fun _ _ => True) (0 + (0 + ((0 + 0 + 2 ^ 22) + (44 * cap + 2 ^ 20)))) := by
    dsimp only [eqFig8PubAdExpr]
    rw [slotLiftE_letE_eq hw0 C encT _ _ rfl]
    exact SessOK.bind (Qb := fun _ _ => True) hPair2
      (slotLiftE_and hw0 C encT rfl hEqNat (slotLiftE_and hw0 C encT rfl hEqPt hEqLpub))
  have hSlotN : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (.prod TSlot TSlot :: [.prod TSlot TSlot]) =>
        P0 (envTl ρ) ∧ Pfig ((envHd ρ).1.2, (envHd ρ).2.2))
      (slotLiftE hw0 C encT (Expr.eqN (.fst (.fst (.var .zero))) (.fst (.snd (.var .zero))) :
        Expr _ (.prod TSlot TSlot :: [.prod TSlot TSlot]) .bool))
      (fun _ _ => True) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl
      (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  dsimp only [eqSlotAdExpr]
  rw [slotLiftE_letE_eq hw0 C encT _ _ rfl]
  have hAll := SessOK.bind (Qb := fun _ _ => True) hPair1
    (slotLiftE_and hw0 C encT rfl hSlotN hFig)
  exact hAll.conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

end LiftedMacros

end Computational.Proofs.WordRAM.Session.FsSimSlotOps
